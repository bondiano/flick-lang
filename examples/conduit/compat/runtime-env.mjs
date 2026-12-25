// Isolated PostgreSQL container, ephemeral port allocation, and process
// lifecycle helpers shared by RealWorld and the compatibility matrix.
import { spawn, spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import net from "node:net";
import { dirname } from "node:path";
import process from "node:process";

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

export function allocateEphemeralPort() {
  return new Promise((resolvePort, reject) => {
    const server = net.createServer();
    server.unref();
    server.on("error", reject);
    server.listen(0, "127.0.0.1", () => {
      const addr = server.address();
      if (!addr || typeof addr === "string") {
        server.close(() => reject(new Error("Failed to allocate ephemeral TCP port")));
        return;
      }
      const { port } = addr;
      server.close((err) => (err ? reject(err) : resolvePort(port)));
    });
  });
}

function runDocker(args, label) {
  const res = spawnSync("docker", args, { encoding: "utf8", maxBuffer: 8 << 20 });
  if (res.error) throw new Error(`${label}: failed to spawn docker: ${res.error.message}`);
  if (res.status !== 0) {
    throw new Error(`${label} failed (exit ${res.status}):\n${res.stderr || ""}\n${res.stdout || ""}`);
  }
  return res.stdout.trim();
}

function probeTcp(host, port, timeoutMs = 1_500) {
  return new Promise((resolveProbe) => {
    const socket = net.connect({ host, port });
    let settled = false;
    const finish = (ok) => {
      if (settled) return;
      settled = true;
      socket.destroy();
      resolveProbe(ok);
    };
    socket.setTimeout(timeoutMs, () => finish(false));
    socket.once("connect", () => finish(true));
    socket.once("error", () => finish(false));
  });
}

async function resolveReachablePostgresEndpoint(containerId, publishedPort) {
  const candidates = [];
  const bridgeIp = runDocker(
    ["inspect", "--format", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}", containerId],
    "inspect postgres bridge ip",
  );
  if (bridgeIp) candidates.push({ host: bridgeIp, port: 5432 });
  if (publishedPort) candidates.push({ host: "127.0.0.1", port: publishedPort });

  const checks = await Promise.all(
    candidates.map(async (c) => ({ ...c, ok: await probeTcp(c.host, c.port) })),
  );
  const reachable = checks.find((c) => c.ok);
  if (!reachable) {
    const tried = candidates.map((c) => `${c.host}:${c.port}`).join(", ");
    throw new Error(`PostgreSQL container ${containerId} is not reachable over TCP (tried ${tried})`);
  }
  return { host: reachable.host, port: reachable.port };
}

export async function startIsolatedPostgres() {
  const name = `conduit-compat-db-${process.pid}-${randomBytes(4).toString("hex")}`;
  const containerId = runDocker(
    [
      "run",
      "--detach",
      "--rm",
      "--name",
      name,
      "--env",
      "POSTGRES_PASSWORD=conduit",
      "--publish",
      "127.0.0.1::5432",
      "postgres:17-alpine",
    ],
    "start postgres container",
  );

  try {
    const portMapping = runDocker(["port", containerId, "5432/tcp"], "inspect postgres port");
    const hostPortMatch = /:(\d+)\s*$/m.exec(portMapping);
    const publishedPort = hostPortMatch ? Number(hostPortMatch[1]) : null;

    const deadline = Date.now() + 30_000;
    let ready = false;
    while (Date.now() < deadline) {
      const probe = spawnSync(
        "docker",
        ["exec", containerId, "psql", "-h", "127.0.0.1", "-U", "postgres", "-c", "select 1"],
        { encoding: "utf8" },
      );
      if (probe.status === 0) {
        ready = true;
        break;
      }
      await sleep(300);
    }
    if (!ready) {
      throw new Error(`PostgreSQL container ${name} (${containerId}) did not become ready within 30s`);
    }

    const endpoint = await resolveReachablePostgresEndpoint(containerId, publishedPort);
    return { containerId, name, host: endpoint.host, port: endpoint.port };
  } catch (error) {
    spawnSync("docker", ["stop", containerId], { stdio: "ignore" });
    throw error;
  }
}

export function stopIsolatedPostgres(containerId) {
  if (!containerId) return;
  spawnSync("docker", ["stop", containerId], { stdio: "ignore" });
}

export function createPairDatabase(containerId, dbName) {
  runDocker(
    ["exec", containerId, "psql", "-h", "127.0.0.1", "-U", "postgres", "-c", `CREATE DATABASE "${dbName}";`],
    `create database ${dbName}`,
  );
}

export async function startServer({
  binaryPath, staticDir, databaseUrl, jwtSecret, port, node = false, apiOnly = false,
}) {
  const logs = [];
  const child = spawn(node ? process.execPath : binaryPath, node ? [binaryPath] : [], {
    cwd: dirname(binaryPath),
    env: {
      ...process.env,
      DATABASE_URL: databaseUrl,
      JWT_SECRET: jwtSecret,
      PORT: String(port),
      STATIC_DIR: staticDir,
    },
    stdio: ["ignore", "pipe", "pipe"],
  });

  child.stdout.on("data", (chunk) => logs.push(chunk.toString("utf8")));
  child.stderr.on("data", (chunk) => logs.push(chunk.toString("utf8")));

  let exited = null;
  child.once("error", (error) => {
    logs.push(error.message);
    exited = { code: error.code, signal: null };
  });
  child.once("exit", (code, signal) => {
    exited = { code, signal };
  });

  const baseUrl = `http://127.0.0.1:${port}`;
  const deadline = Date.now() + 20_000;
  let ready = false;
  while (Date.now() < deadline) {
    if (exited) {
      throw new Error(
        `Server binary ${binaryPath} exited early (code=${exited.code}, signal=${exited.signal}):\n${logs.join("")}`,
      );
    }
    try {
      const paths = apiOnly ? ["/api/tags"] : ["/api/tags", "/"];
      const responses = await Promise.all(paths.map(async (path) => {
        const response = await fetch(baseUrl + path, { signal: AbortSignal.timeout(2_000) });
        await response.body?.cancel();
        return response.status;
      }));
      if (responses.every(status => status === 200)) {
        ready = true;
        break;
      }
    } catch {
      // Server still starting or applying migrations.
    }
    await sleep(200);
  }

  if (!ready) {
    await stopServer(child);
    throw new Error(`Server binary ${binaryPath} did not answer on ${baseUrl} within 20s:\n${logs.join("")}`);
  }

  return { child, baseUrl, logs };
}

export async function stopServer(child) {
  if (!child || child.exitCode !== null || child.signalCode !== null) return;
  await new Promise((resolveStop) => {
    const timer = setTimeout(() => {
      try {
        child.kill("SIGKILL");
      } catch {}
    }, 5_000);
    child.once("exit", () => {
      clearTimeout(timer);
      resolveStop();
    });
    try {
      child.kill("SIGTERM");
    } catch {
      clearTimeout(timer);
      resolveStop();
    }
  });
}
