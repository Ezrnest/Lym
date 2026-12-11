# v0.1.0 JVM quicksort

`arraysort.sortWindow` sorts a half-open window of a `MutableArray<Nat,n>` in place. Its length and the window bounds may be supplied at run time. The client observes the changes through an alias of the original array.

Run the independently published example from this directory. Use the interface and implementation SHA-256 values printed by `publish-jvm` for `logicSha` and `jvmSha`.

```sh
lymc publish-jvm --source-root provider --interface Arraysort.lymlib --jar arraysort.jar provider/arraysort/Sort.lym
lymc client/sortclient/Main.lym --source-root client --library Arraysort.lymlib "$logicSha" --jvm-library arraysort.jar "$jvmSha" --jar sortclient.jar
lym sortclient.jar
```

The zero-argument entry returns `[9, 0, 2, 3, 3, 8]`. This small executable example checks indexed accesses and `#nothrow`.

The [verified implementation](../src/sortengine/Sort.lym) also proves termination, sortedness, multiplicity preservation, and the frame outside the requested window. Run `python3 ../check.py /path/to/lymc --lym /path/to/lym` to publish the three libraries, compile the independent client, execute it and check the rejected nonshrinking recursive call.
