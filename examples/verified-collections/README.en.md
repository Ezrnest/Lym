# Separately published collections and clients

[简体中文](README.md) · [Verification script](../../tools/check_collections.py)

Run these commands from the repository root. The script publishes a library in a temporary directory, verifies the interface and JVM digests, and removes the provider sources and cache. It then builds, links and runs a separate client. A second version of the same client must fail with the expected visibility diagnostic. The script leaves the installed standard library untouched.

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tools/check_collections.py array-list
```

## ArrayList

[Implementation](array-list/stdlib/lym/collections/arraylist/ArrayList.lym) · [Client](array-list-client/src/app/Main.lym) · [Expected results](../../tests/installed-toolchain/collections/array-list/Expected.json)

Create a list with `empty<A>()` or `withCapacity<A>(n)`. A record packages the capacity with a mutable array indexed by that capacity. Growth copies the live prefix before replacing the record. A live slot holds `some`, so a valid `none` element is distinct from an empty slot. Deletion and clearing release unused references. Self-append reads only the original prefix.

`snapshot()` copies slots and preserves element identity. The half-open window `view(xs,start,end)` validates the whole interval at every access. It follows the current allocation across growth. Shrinking can invalidate a view and insertion can change the element at a position.

The client exercises basic updates, four in-place transformations, cross-type mapping and folding, filtering and short circuits, overlapping windows, reference elements and reentrancy. A failed transformation preserves committed replacements, callback writes and exception identity. Stable insertion sort compares adjacent elements before swapping them. A failing comparison leaves no half-finished swap. The worst-case numbers of comparisons and swaps are quadratic.

These checks cover specific runs. Live traversal guards against reentrant writes at runtime and releases the guard during cleanup. General content and exceptional prefix theorems and static rejection of alias conflicts remain open.
