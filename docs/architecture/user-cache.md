# The user cache

Flick keeps its work in one directory for each user: `$XDG_CACHE_HOME/flick`,
or the place the system has for caches. All projects and worktrees share it.
Everything in it can be deleted at any time: a missing or damaged entry only
means that the work is done again.

## The store and its records

Large results are objects of one content store, `cas/v1`. An object is a file
named by the BLAKE3 digest of its bytes, and the bytes are checked against the
name at every read. Equal results of different projects, worktrees, compilers
and backends are one file.

A record names objects. It says for which inputs they are the result, so it is
small, and is found by a name made of those inputs.

| Records | One for each | Names in the store |
| --- | --- | --- |
| `graphs/` | project, compiler, backend and kind of check | the interface, the declarations and the lowered code of each module, and the answers of the checker |
| `package-graphs/` | package in a directory, compiler, backend and kind of check | the same for the modules of the package |
| `packages/` | fetched package with its dependencies, compiler and checked settings | the checked modules of the package, as one object of at most 15 MiB, or several |
| `steps/` | tool step: the tool, its arguments, the variables and the `go env -w` settings it takes from the user, and the digests of its inputs; not the headers and libraries of the system | the files that the tool made |
| `pkg/actions/` | project, compiler, target and profile | what a backend emitted for each unit in the last build, or the definitions of its VM image, in 16 packs; one over 15 MiB is not kept |
| `.flick/cache/` of a project | build of the project | the files of the build, in packs |

The first bytes of a saved module or package are what every command asks of it:
names, imports, digests and facts. Interfaces and lowered code follow, and are
decoded only when something looks into them.

## Limits

| Directory | Keeps |
| --- | --- |
| `cas/v1` | 2 GiB, the objects written last |
| `graphs/`, `package-graphs/` | 64 and 256 files, those used last |
| `packages/` | 1024 files of this compiler |
| `steps/` | 64 files in each of 256 parts |
| `plugins/`, `go-specialization-page-v1/`, `runtime-archives/` | 4096, 1024 and 64 files |

Limits are applied once a day, by the first command that saves what it checked.
Nothing is removed from the store while another process holds a lease on it, and
a command that misses an object that was just removed makes it again.

These stay outside the store:

- `builtins-*`: the checked built-in modules of one compiler. They have an index
  and a digest for each section, so a command reads the few modules it needs. As
  objects they would be read and hashed whole, 30 MB for each start.
- `pkg/`: the sources of fetched packages, which are inputs and not results.
- `wasmtime/`: machine code of components, which Wasmtime keeps and cleans.
- `publish/`: locks of output directories.

## What replaced what

| Earlier | Now |
| --- | --- |
| `modules/`, `module-inputs/` | `graphs/` and the store |
| `package-objects/` | `packages/` and the store |
| `toolchain-step-v1/`, `toolchain-step-v2/`, which had no limit | `steps/` and the store |
| files of a build in `.flick/cache/` | a record there, and the store |

No entry of an earlier format is read or converted. The daily clean-up removes
a directory of this list once nothing was written to it for a week, unless it has
other files than Flick wrote, so an older
Flick beside this one keeps its cache while it is in use.

## Counters

`--timings` prints them, and `--timings --diagnostics json` has them under
`counters`. They do not take part in any key. Bytes are those of the results,
without the frame of a file.

| Counter | Unit | Counts |
| --- | --- | --- |
| `store: records found`, `store: records missing` | records | looks for a graph or a checked package |
| `store: objects read`, `store: bytes read` | objects, bytes | reads that gave a whole object |
| `store: objects missing` | objects | reads of an object that is not there: a record outlived it |
| `store: objects damaged` | objects | reads of bytes that are not the object; they are moved to `cas/v1/quarantine` |
| `store: objects written`, `store: bytes written` | objects, bytes | new files: what the disk takes |
| `store: objects shared`, `store: bytes shared` | objects, bytes | results the store had already: with the line above, what the command made |
| `store: objects removed`, `store: bytes removed`, `store: bytes kept` | objects, bytes of files | the daily clean-up, in the run that did it |

A record that is refused is listed with the reason, as is a damaged object.
