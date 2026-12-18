// The existing Reference bridge uses the checkout's Node worker. A request
// must leave the VM even when the incoming HTTP server is compiled out.
import assert from "node:assert/strict";
import { spawn, execFileSync, spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdirSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

export async function probeOutbound(stage, flick, runtime, env) {
  const requests = [];
  const server = createServer((request, response) => {
    requests.push(request.method + " " + request.url);
    response.writeHead(200, { "Content-Type": "text/plain" });
    response.end("outbound-ok");
  });
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  try {
    const cwd = join(stage, "outbound");
    mkdirSync(join(cwd, "src"), { recursive: true });
    writeFileSync(join(cwd, "flick.toml"), `schema-version = 1
[project]
kind = "app"
entry = "Main"
[dependencies]
std = "0.4.0"
http = "0.4.0"
[target.vm]
runtime = "client"
tier = "reference"
`);
    writeFileSync(join(cwd, "src/Main.fl"), `module Main exposing (main)

import Host
import Platform
import Http.FetchClient
import Http.Client
import Http.ClientResponse
import Http.ClientError

main : Unit ->{Host.Console, Async; AppError} Unit
let main () = provide Http.FetchClient.layer {
  try Platform.stdout_line (Http.ClientResponse.text (Http.Client.get "http://127.0.0.1:${server.address().port}/probe")) with
  | Http.ClientError.HttpClientError _ -> Platform.stdout_line "client failed"
}
`);
    const opts = { cwd, env, encoding: "utf8", timeout: 180_000 };
    execFileSync(flick, ["build", "--offline", "--target", "vm", "--out-dir", "out"], opts);
    const image = join(cwd, "out/main.fvm");
    const denied = spawnSync(runtime, ["run", "--tier", "reference", "--deny-capability", "net", image], opts);
    assert.equal(denied.status, 1, denied.stderr);
    assert.match(denied.stderr, /denied/);
    assert.equal(denied.stdout, "");
    for (const [command, args] of [
      [flick, ["run", "--offline", "--target", "vm"]],
      [runtime, ["run", "--tier", "reference", image]],
    ]) {
      const child = spawn(command, args, { cwd, env, timeout: 180_000 });
      let out = "", err = "";
      child.stdout.on("data", bytes => out += bytes);
      child.stderr.on("data", bytes => err += bytes);
      const [code] = await once(child, "close");
      assert.equal(code, 0, err);
      assert.equal(out, "outbound-ok\n");
    }
    assert.deepEqual(requests, ["GET /probe", "GET /probe"]);
  } finally {
    server.close();
  }
}
