import { constants, realpathSync, statSync } from 'node:fs';
import { open, realpath } from 'node:fs/promises';
import { networkInterfaces } from 'node:os';
import { extname, join } from 'node:path';
import { pipeline } from 'node:stream/promises';

const legacyMount = '/flick-lang';
const types = {
  '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8', '.json': 'application/json', '.wasm': 'application/wasm',
  '.svg': 'image/svg+xml', '.png': 'image/png', '.ico': 'image/x-icon', '.woff2': 'font/woff2',
  '.txt': 'text/plain; charset=utf-8', '.xml': 'application/xml',
};

export function staticSite(directory) {
  const root = realpathSync(directory);
  if (!statSync(root).isDirectory()) throw new Error('SITE_DIR must be a site build directory');
  return async function serve(req, res, url) {
    if (req.method !== 'GET' && req.method !== 'HEAD') return res.writeHead(405, { Allow: 'GET, HEAD' }).end();
    const pathname = url.pathname.replace(/^\/+/, '/');
    if (pathname === legacyMount || pathname.startsWith(legacyMount + '/')) {
      const target = '/' + pathname.slice(legacyMount.length).replace(/^\/+/, '');
      return res.writeHead(308, { Location: target + url.search }).end();
    }
    let file;
    try {
      const path = decodeURIComponent(pathname);
      const segments = path.split('/').filter(Boolean);
      if (segments.some(s => s.startsWith('.') || /[\\:\0]/.test(s))) return res.writeHead(404).end();
      if (pathname.endsWith('/')) segments.push('index.html');
      const target = join(root, ...segments);
      if (await realpath(target) !== target) return res.writeHead(404).end();
      file = await open(target, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
      const info = await file.stat();
      if (info.isDirectory() && !pathname.endsWith('/')) {
        return res.writeHead(308, { Location: pathname + '/' + url.search }).end();
      }
      if (!info.isFile()) return res.writeHead(404).end();
      res.writeHead(200, {
        'Content-Type': types[extname(target)] || 'application/octet-stream',
        'Content-Length': info.size,
      });
      if (req.method === 'HEAD') return res.end();
      await pipeline(file.createReadStream({ autoClose: false }), res);
    } catch {
      if (!res.headersSent && !res.destroyed) res.writeHead(404).end();
      else if (!res.writableEnded) res.destroy();
    } finally {
      await file?.close();
    }
  };
}

export function classroomUrls(address, port) {
  const addresses = new Set([address]);
  if (address === '0.0.0.0' || address === '::') {
    addresses.delete(address);
    addresses.add('127.0.0.1');
    for (const list of Object.values(networkInterfaces())) {
      for (const iface of list ?? []) {
        if (!iface.internal && (iface.family === 'IPv4' || (address === '::' && !iface.scopeid))) {
          addresses.add(iface.address);
        }
      }
    }
  }
  return Array.from(addresses, ip => 'http://' + (ip.includes(':') ? '[' + ip + ']' : ip)
    + ':' + port + '/ru/repl/');
}
