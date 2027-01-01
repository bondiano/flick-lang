export async function instantiate(source, imports = {}) {
    const bytes = source instanceof URL
        ? await (await fetch(source)).arrayBuffer()
        : source;
    if (bytes instanceof WebAssembly.Module) {
        return (await WebAssembly.instantiate(bytes, imports)).exports;
    }
    const { instance } = await WebAssembly.instantiate(bytes, imports);
    return instance.exports;
}

// What a host may read, by its view. A view that is not here has ended.
const held = new WeakMap();

const right = (view) => {
    const found = held.get(view);
    if (found) return found;
    throw new TypeError("these bytes were released or given, or the call that lent them is over");
};

const inside = (view, guest) => {
    const found = right(view);
    if (found.guest !== guest) throw new TypeError("another module has these bytes: `copy` them");
    return found;
};

/** The address of a view that ends here, with the reference of the host. */
const taken = (view, guest) => {
    const { address, borrowed } = inside(view, guest);
    if (borrowed) throw new TypeError("these bytes end with the call that lent them: `copy` them");
    held.delete(view);
    return address;
};

/** `Bytes` in the memory of a module, for as long as the host may read them. */
class BytesView {
    get memory() { return right(this).guest.memory; }
    get offset() { return right(this).offset; }
    get length() { return right(this).length; }

    /**
     * The bytes where they are. They are for reading: other values of the module
     * can have the same ones. Memory that grows leaves this array empty and the
     * next read of `bytes` gives another, so keep the view and not the array.
     */
    get bytes() {
        const found = right(this);
        const { buffer } = found.guest.memory;
        if (found.bytes?.buffer !== buffer) {
            found.bytes = new Uint8Array(buffer, found.offset, found.length);
        }
        return found.bytes;
    }

    /** Ends the ownership of the host. */
    release() {
        const { guest } = right(this);
        guest.flick_release(taken(this, guest));
    }
}

/**
 * Access of a host to the `Bytes` of `guest`, the exports of `instantiate`.
 * A call moves each value: an argument of an import and a result of an export
 * are the host's from then on, the other two are the module's.
 *
 * - `own(address)` is a view of a value that the host got, until `release`.
 * - `borrow(address, use)` calls `use` with such a view and releases it after.
 * - `copy(source)` puts a `Uint8Array` or a view in new memory of the module,
 *   which the host owns. This is the only copy that is made here.
 * - `lend(view)` is the address for one argument, and the view stays valid.
 * - `give(view)` is the address for one argument or result, and the view ends.
 */
export function bytesOf(guest) {
    if (!guest.flick_cabi_bytes_data) {
        throw new TypeError("this module has no `Bytes` for its host: build it with `--wasm-cabi`");
    }
    const view = (address, borrowed) => {
        // an address above 2 GiB comes from the module as a negative number
        const whole = address >>> 0 === address || (address | 0) === address;
        const offset = whole ? guest.flick_cabi_bytes_data(address) >>> 0 : 0;
        if (offset === 0) throw new RangeError(`${address} is no address of \`Bytes\``);
        const made = new BytesView();
        held.set(made, { guest, address, offset, length: guest.flick_bytes_len(address), borrowed });
        return made;
    };
    return {
        own: (address) => view(address, false),
        borrow(address, use) {
            const made = view(address, true);
            try {
                return use(made);
            } finally {
                held.delete(made);
                guest.flick_release(address);
            }
        },
        copy(source) {
            // `set` takes nothing from an `ArrayBuffer`, and cuts other numbers
            if (!(source instanceof BytesView) && source?.[Symbol.toStringTag] !== "Uint8Array") {
                throw new TypeError("`copy` takes a `Uint8Array` or a view");
            }
            const { length } = source;
            const made = view(guest.flick_cabi_bytes_new(length), false);
            // read only now: the allocation can move a source in this memory
            const from = source instanceof BytesView ? source.bytes : source;
            if (from.length !== length) {
                made.release();
                throw new TypeError("the memory of the source grew: `copy` its view");
            }
            made.bytes.set(from);
            return made;
        },
        lend: (made) => guest.flick_retain(inside(made, guest).address),
        give: (made) => taken(made, guest),
    };
}
