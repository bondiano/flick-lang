---
title: "Devices"
---

The package `device` lets a program read a sensor, drive a pin, write to a
serial line and wait for a timer without naming a board. Each device is a
[service](../services/): a board gives the real one, a test gives a scripted
one, and the program stays the same.

`device` is a source package. Declare it by its release tag or by a path:

```toml
[dependencies]
std = "0.5.0"
device = { git = "https://github.com/bondiano/flick-lang", tag = "device-v0.5.0", subdir = "packages/device" }
```

## Services

| Module and service | Operations | Rules |
| - | - | - |
| `Device.Serial`, `Serial` | `write`, `flush`, `read` | `write` queues all bytes or none and does not wait. The queue holds at least 64 bytes, and bytes leave in the order of the calls. Input that nobody read in time is lost, and the next `read` says so once. |
| `Device.Timer`, `Timer` | `now`, `wait_until` | Microseconds since the board started, as an `Int64`. The time never goes back, also when the date is set. A wait never ends early. |
| `Device.Pin`, `Pins` | `output`, `input`, `set`, `read`, `changed` | A scope owns each pin it takes, and nobody else can take it. When the scope ends, fails or is cancelled, the pin becomes an input again. |
| `Device.Sensor`, `Sensor` | `read_block`, `fill` | One block at a time. `read_block` copies it to the program as `Bytes`; `fill` lets the sensor write into a block of `Device.Memory`. |
| `Device.Memory`, `Blocks` | `take`, `write`, `read`, `size` | A block of a named region, for as long as the scope runs. It never moves to another region. While a device works with it, `read` and `write` are `Busy`. |

A fiber that is cancelled while it waits gives its request up. The device is
free for the next request, and an answer that comes late is lost. A block that
the sensor still writes to stays taken until the sensor has stopped, also when
its scope has ended.

`Device.Host` holds the layers for the board that runs the program: `serial`,
`timer`, `pins`, `sensor` and `memory`. It exists only on the VM.

```flick ignore `device` is a source package
module App.Board exposing (run)

import App.Threshold exposing (Setup)
import Device exposing (DeviceError)
import Device.Host

run : Setup -> Int ->{IO, Async; DeviceError} List Int
let run setup blocks =
  provide Device.Host.pins, Device.Host.sensor, Device.Host.serial {
    App.Threshold.watch setup blocks
  }
```

[`examples/threshold`](https://github.com/bondiano/flick-lang/tree/main/examples/threshold)
turns a pin on while at least 28 of 64 readings are at 128 or above. For the
readings `(73 * i + 19) mod 256`, with `i` from 0, it writes

```text
28 High
27 Low
36 High
```

## When an operation does not happen

Every operation fails with `DeviceError`, which holds a `Problem`, and then
changes nothing.

| `Problem` | When |
| - | - |
| `Unsupported what` | The board has the service, but not this pin, region, device or operation |
| `Invalid what` | An argument the device never accepts: a wrong size, an offset outside of a block, more bytes than the queue holds |
| `Busy` | Another scope holds the device, or its queue has no room now |
| `Timeout` | The device did not answer in time |
| `Disconnected` | The device went away |
| `Misplaced region` | The device cannot use memory of this region, and can use another one |
| `Misaligned bytes` | The device needs a block that starts at a multiple of `bytes` |
| `Exhausted what` | The region has no room left, or serial input was lost |

## A board in Rust

A host application registers the functions of each service and names the
services it has in a manifest:

```rust
use flick_vm::embed::EmbeddedVm;
use flick_vm::embed::device::{Manifest, Memory, PINS, Problem, Region, SERIAL};
use flick_vm::sandbox::SandboxConfig;

let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
for service in [PINS, SERIAL] {
    for &(name, signature) in service.functions {
        vm.register_host_fn(service.namespace, name, signature, move |_, args| {
            Ok(board::answer(name, args).into()) // Result<EmbedValue, Problem>
        })?;
    }
}
vm.set_manifest(Manifest {
    services: vec![PINS, SERIAL],
    memory: Some(Memory::new(vec![Region {
        name: "sram".into(),
        bytes: 32 * 1024,
        align: 4,
        read_only: false,
        transfers: Vec::new(),
    }])?),
})?;
```

What does not fit is refused before the program runs, so no device is touched:

| Error | When |
| - | - |
| `IncompleteService` | `set_manifest`: a function of a named service is not registered |
| `SignatureMismatch` | `set_manifest`, `load_image`: a function has another type |
| `MissingService` | `call`, `start_call`: the program can reach a service that the manifest does not name |

With a manifest a program may call the named services and no others. Without
one it may call every registered function.

An operation that waits returns `HostCallOutcome::Suspend`. When the program
gives the request up, the listener of `on_host_task_cancelled` gets its number:
stop the device then. `wake_host_task` refuses an answer to such a request.
`abandon_call` and `shutdown` run the cleanup of the program first, so its pins
and blocks come back.

### Memory

The VM answers for `Device.Memory` itself, by the regions of the manifest. A
`Region` has a size, an alignment, `read_only` and the devices that work with
it by themselves. Each `Transfer` says which device, whether it reads the
block (`Send`) or fills it (`Receive`), the alignment it needs and the most it
moves at once. Programs see names and sizes, never addresses.
`Memory::usage(name)` gives the live bytes, their peak and the padding, and
`Memory::on_event` tells what happens to each block.

A device that fills a block starts with `Memory::begin_transfer`, which checks
the region and the alignment and gives the bytes, and ends with
`Memory::end_transfer`. Call it also after a cancelled request, when the device
has really stopped: only then can the block go to somebody else.

### A device that fills leased slots

A service of your own may let a device write into a slot of a
[buffer pool](../regions/#buffer-pools). Its function takes the `Lease`:

```rust
const SLOTS: Service = Service {
    namespace: "host:board/slots",
    functions: &[(
        "fill_slot",
        "forall t m n. Lease t m n UInt8 ->{Async, IO} Unit",
    )],
};
```

The program is for the VM alone, so put `target = "vm"` under `[build]` in its
`flick.toml`: JavaScript refuses a `Lease` of `UInt8` in a host function
(`FLICK-F013`).

Keep the `HostLease` of the request, start the device and answer `Suspend`.
When the device has stopped, call `complete_lease` with what it wrote, then
`wake_host_task`. After a cancelled request call `complete_lease` alone: the
bytes are dropped, and the slot is free again. The board of the next section
has such a sensor, and
[`Cases.Sampling`](https://github.com/bondiano/flick-lang/blob/main/vm/embedded-test/programs/src/Cases/Sampling.fl)
is a program for it: it samples into two slots and counts the readings in a
loop marked [`@no_alloc`](../syntax/#functions-that-do-not-allocate). An error
that holds the count is made outside that loop, since it takes memory.

### Who checks what

| Guarantee | Checked by | When it does not hold |
| - | - | - |
| A slot goes back once, is not used afterwards, and nothing keeps it after its loan | the checker | `FLICK-T106`, `FLICK-T107`, `FLICK-T134`, `FLICK-T135` |
| A marked loop takes no memory | the target that runs it: the Engine or direct WebAssembly | `FLICK-T145`; Reference, and so an embedding host, refuses to call the function |
| The board has every service the program can reach | the VM, by the manifest, before the run | `MissingService` |
| The device can use this region, alignment, direction and size | the VM, when the program takes a block for the device | `Misplaced`, `Misaligned`, `Unsupported` or `Invalid` |
| A block is lent only to the device it was taken for, and once | `begin_transfer` | `Invalid` or `Busy` |
| The device takes no second request before it is done with the first | the driver | it should answer `Busy` |
| Nobody gets a block or a slot that a device still works with | the VM, until `end_transfer` or `complete_lease` | the block stays taken, `acquire` returns `Exhausted` |
| A late answer does not reach the program | the VM | `wake_host_task` returns an error |
| A lease is completed once, and not after a reset | the VM | `StaleLease` |
| The device has stopped when the driver says so, and wrote nowhere else | nobody | memory of another holder may change |

The last row is the driver's promise: neither the compiler nor the VM sees what
the hardware does. The VM hands out copies of its slots and blocks, so a driver
that gives a device real memory keeps that memory itself until the device has
stopped.

## Tests without a board

The crate `flick-embedded-test` (`vm/embedded-test`) is a board made of
software. A scenario in JSON says what happens to the devices, and the trace
the run has to leave:

```json
{
  "name": "the next request succeeds after a timeout",
  "steps": [
    { "start": "Cases.Devices.attempts" },
    { "advance": 100 },
    { "fail": { "device": "sensor", "problem": "Timeout" } },
    { "block": 0 },
    { "end": "returned timeout, 28" }
  ],
  "trace": [
    "0 sensor asked",
    "100 sensor fails: Timeout",
    "100 sensor asked",
    "100 sensor gives from 0"
  ]
}
```

Its clock moves only by `advance`, so a run never sleeps. A run fails when the
program does something that is not in the trace, when nobody takes an event, and
when a pin, a block or a request is left at the end. The times are simulated,
and the report says so: they tell nothing about the speed of a board.
`just embedded-test` runs every scenario without a network or board tools.

## Other devices

The package has no services for these yet. A board can offer one as a
`Service` with a namespace of its own, such as `host:acme/adc`, and should
fail with the same `Problem`s:

| Device | What its service has to say |
| - | - |
| SPI, I²C | Who owns the bus, the order of transfers, the speed, what a missing answer is |
| ADC | The range and the unit of a reading, the time one takes |
| PWM | The unit of the period and the duty, what happens to the output at the end of the scope |
| Storage | The size of a write that is complete or did not happen, the number of erases |
| Power | What stays in memory during sleep, what wakes the board |
| Watchdog | The time between two feeds, and that a cancelled program stops feeding |
