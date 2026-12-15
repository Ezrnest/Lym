# Separately published collections and clients

[简体中文](README.md) · [Verification script](../../tools/check_collections.py)

Run these commands from the repository root. The script publishes a library in a temporary directory, verifies the interface and JVM digests, and removes the provider sources and cache. It then builds, links and runs a separate client. Each invalid client must fail with the expected diagnostic. The script leaves the installed standard library untouched.

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tools/check_collections.py array-list
```

## Reusing a compiled client

The script publishes the original and two variants concurrently, each in its own directory with a separate toolchain home and cache. The compatible list copies slots in forward order during growth. The compatible tree delegates `TreeMap.contains` to `get` and swaps both the comparisons in linked lookup and the two independent stores in its right rotation. The probe checks for the new call in the primary implementation’s bytecode. The client tests a hit and a miss after removal. The public interface must remain byte-identical while the JVM implementation digest changes. In a fresh directory, `link-jvm` relinks the original client with the new implementation. The script compares all client class files byte for byte, checks the embedded library, and runs the same cases. A stale library digest or an incorrect client digest must fail.

A second variant weakens the result guarantee of `capacity` for the list and `size` for the tree while preserving every public JVM method descriptor. The variant must publish successfully and fail to link to the original client. The cache test uses its own copy of the publications and client so that replacing a library cannot affect the concurrent JVM build. With this project, version, cache, and client sources unchanged, a source check must also reject the client's postcondition. Restoring the compatible version must pass the interface selection and trust checks.

## Execution costs

The script uses the JDK 28 Class-File API to [instrument a temporary copy](../../tests/installed-toolchain/collections/Meter.java). The separate client runs and relinks the original publication. Counts cover executed JVM instructions in the library and its local workers. They exclude the test harness and do not measure physical allocation bytes after JIT optimization. Probe time includes counters and assertions.

- The [list probe](../../tests/installed-toolchain/collections/array-list/Costs.java) starts at capacity zero, excluding the initial empty allocation. It checks slot identities, reads, writes, initializations, backing replacements and `some` allocations at each append. It also checks overlapping views, in-place mapping, edits at three positions, self-append, snapshots, and clearing unused slots. Appending 65,537 items took 18 expansions, moved 131,071 items and initialized 262,143 slots without a second bulk copy.
- The [tree probe](../../tests/installed-toolchain/collections/tree-map/Costs.java) uses ascending and seeded shuffled keys for insertions, lookups, replacements and deletions. The main [`TreeMap` implementation](#mutable-tree-with-checked-black-heights-and-entries) rebuilds the search path on updates. The probe counts page accesses and allocations.
- In the [linked alternative](#linked-nodes-with-in-place-updates), `LinkedTreeMap`, each insertion of a new key allocates one tree node. Replacements, lookups, deletions and walks allocate none. The probe counts distinct nodes read by identity, field loads and stores, comparisons, rotations and `some` allocations separately. With 16,384 keys, the largest lookup touched 26 and 17 distinct nodes, respectively. Both `forEach` walks loaded 98,303 node fields and built no list. Each explicit snapshot allocated 16,384 list cells.

The measurements cover finite inputs. The host probes use JVM entry points with valid arguments. Independent Lym clients still undergo source and contract checking.

## ArrayList

The [growth proof](array-list/stdlib/lym/collections/arraylist/Growth.lymx) and `reserve` share the definition of `expandedCapacity`. Successful calls to `reserve` and `add` provide `Reserved` evidence linking entry capacity, request and installed capacity. Only the provider can construct this evidence. The client's `appendOne` appends through an alias after any proved prefix. It extends `AppendTrace` and uses `appendCosts` to prove bounds of `2n` moves and `4n` initialized slots for `n` successful appends from empty. Explicit reservations cost extra. The client also checks two successive appends in `measuredAdds`. A [request using the old length](../../tests/installed-toolchain/collections/array-list/RejectedGrowthTrace.lym) fails at the client postcondition. Changing the policy to increment capacity by one breaks the growth proof.

The client `reserveExtra` computes the required length and possible doubling in `Nat`. A request that fits needs no doubling. For growth, the client combines `reservationBound` with the actual `Reserved` step to prove the new capacity stays within the application quota. Both exits preserve length and contents. Failure also preserves the original storage. A request for 3 slots at capacity 2 can install 4. Checking [only the old capacity and the request](../../tests/installed-toolchain/collections/array-list/RejectedQuota.lym) cannot prove the bound. The client checks exception identity at small quotas from 1 to 5. JVM resource exhaustion is a separate failure.

The [prefix proof](array-list/stdlib/lym/collections/arraylist/PrefixCopy.lymx) tracks the copied interval, actual value read, array after each write and number of moves in `Copied`. Each step extends one end by one item. The theorem `copyLength` equates this count to the interval length. Both the backward and [forward](../../tests/installed-toolchain/collections/array-list/ForwardBody.txt) loops prove that the final count equals the live length at entry. Growth charges initialization of the new capacity. The history and counts erase. The JVM probe separately checks executed instruction counts to detect extra reads and writes.

[Implementation](array-list/stdlib/lym/collections/arraylist/ArrayList.lym) · [Client](array-list-client/src/app/Main.lym) · [Expected results](../../tests/installed-toolchain/collections/array-list/Expected.json)

Create a list with `empty<A>()` or `withCapacity<A>(n)`. The `ghost capacity` field of `Storage` indexes the mutable array. Growth copies the live prefix before replacing the whole record. On the JVM the list stores just the array reference and reads its length for capacity. The record requires no separate allocation. A live slot holds `some`, so a valid `none` element is distinct from an empty slot. Deletion and clearing release unused references. Self-append reads only the original prefix.

A successful `reserve(m)` preserves length and element order and promises at least the previous capacity and at least `m`. On a program exception the length, capacity, storage record observed by `allocation` and element sequence all remain unchanged. The client proves both outcomes through an alias in `reserveAlias` using `xs.contents == old(xs.contents)` without importing the array module.

The [sequence model](array-list/stdlib/lym/collections/arraylist/Contents.lymx) collects the payloads of occupied slots among the first `length` positions of the current array in order. A nested `some(none)` contributes one element. This definition also covers partially initialized storage. Sequence equality alone does not establish that the entire prefix is occupied or that its element count matches the stored length.

[Occupancy](array-list/stdlib/lym/collections/arraylist/Occupancy.lymx) connects logical size to actual slots. In `xs.model`, `criterion` proves that `dense` holds exactly when every live slot contains a value. Under this condition `agreement` supplies the capacity bound and the element at each position. The `outside` proof gives the logical result `none` past the end. Clearing unused physical slots requires a separate proof. `measuredSize` needs only the public model and the size contract. The model is erased.

The factories promise termination without exceptions or accesses to existing storage. They establish the empty sequence, the requested capacity, and `dense`. The client builds a one-element list, replaces its element and reads it back. [Assuming density for an arbitrary parameter](../../tests/installed-toolchain/collections/array-list/RejectedOccupancy.lym) fails.

On success `add(x)` appends one element. On failure it preserves both length and contents. In `appendTwice` two aliases append `x` followed by `y`. The exceptional outcome includes either zero or one successful append. [Swapping the order](../../tests/installed-toolchain/collections/array-list/RejectedAppend.lym) fails. Recording the entry sequence only for proof requires no additional array copy or store load. The probe requires exactly one backing load per append. Growth copies the prefix and writes the new element before installing the replacement.

The [position model](array-list/stdlib/lym/collections/arraylist/Positions.lymx) gives `some(result)` at the selected index on both entry and return from `get`. The [replacement proof](array-list/stdlib/lym/collections/arraylist/Replacement.lymx) gives `some(x)` after `set(i,x)`. The client reads back through an alias without importing the array module. Under the entry condition `dense`, these operations also describe the corresponding position and update in the full sequence. The [wrong position](../../tests/installed-toolchain/collections/array-list/RejectedPosition.lym) is rejected.

The termination proof of `copyPrefix` uses the number of remaining items. Reads are confined to the source array and writes to the destination. The [interval proof](array-list/stdlib/lym/collections/arraylist/PrefixCopy.lymx) establishes equality at each copied index. The reserve implementation applies `copiedValues` to that proof before replacing the backing record.

`snapshot()` copies slots and preserves element identity. The half-open window `view(xs,start,end)` validates the whole interval at every access. It follows the current allocation across growth. Shrinking can invalidate a view and insertion can change the element at a position.

The `view` factory preserves the owner and both endpoints. A successful `length()` proves that the endpoints are ordered and the end fits the current list. Access paths through the immutable `owner` select the list and its entry array. A read preserves the contents and a write replaces the element at `start + i`. For arbitrary elements, `overlap` proves that writing index 2 of `[0,3)` and then successfully reading index 0 of `[2,5)` returns the new value. [Claiming that position 3 was updated](../../tests/installed-toolchain/collections/array-list/RejectedWindow.lym) fails.

[Window laws](array-list/stdlib/lym/collections/arraylist/Windows.lymx) translate a successful access to an absolute position in the half-open interval. If one interval ends at or before the other's start, the two positions differ. The `set` contract preserves `at` at every other position. In `adjacent`, writing to `[0,2)` therefore preserves every slot in `[2,5)`. [Assuming an overlapping slot stays unchanged](../../tests/installed-toolchain/collections/array-list/RejectedAdjacent.lym) fails. For reference elements, this says which object remains in the slot. Its fields may change independently.

[The cost probe](../../tests/installed-toolchain/collections/array-list/Costs.java) stores the same object in adjacent slots and checks that opening windows and querying their lengths read no slots. It writes through overlapping windows before and after growth, checking the access counts, the identity of the shared value and preservation of the neighboring slot. The probe retains the old array to verify that the second write reaches only the new one.

The entry conditions on `get`, `set` and `removeAt` require `i < length`. Insertion also accepts `i == length`. The decision uses the evaluated receiver and its current logical length before the method checks for reentrant writes. The client tests spare capacity with an uninhabited element type, unused slots and a stale index after removal through an alias.

The client exercises basic updates, four in-place transformations, cross-type mapping and folding, filtering and short circuits, overlapping windows, reference elements, reentrancy, length guarantees and index boundaries. A failed transformation preserves committed replacements, callback writes and exception identity. Stable insertion sort compares adjacent elements before swapping them. A failing comparison leaves no half-finished swap. The worst-case numbers of comparisons and swaps are quadratic.

The [shift to the right](array-list/stdlib/lym/collections/arraylist/Gap.lymx) protects the unread prefix. With a dense input, [insertion](array-list/stdlib/lym/collections/arraylist/Insertion.lymx) splits the sequence at the actual index into `listTake` and `listDrop`. For deletion the [shift to the left](array-list/stdlib/lym/collections/arraylist/LeftShift.lymx) protects the unread suffix. The [removal proof](array-list/stdlib/lym/collections/arraylist/Removal.lymx) identifies the removed item and the new contents. The client proves prepending and popping the first item using these public contracts. Treating a [prepend as an append](../../tests/installed-toolchain/collections/array-list/RejectedInsertion.lym) or [returning the second item](../../tests/installed-toolchain/collections/array-list/RejectedRemoval.lym) fails.

[Clearing](array-list/stdlib/lym/collections/arraylist/Clearing.lymx) releases all former live slots. The client checks this through an alias, along with zero length, empty contents, and the same allocation. [Appending after clearing](../../tests/installed-toolchain/collections/array-list/RejectedRelease.lym) invalidates the release claim. The [explicit snapshot](array-list/stdlib/lym/collections/arraylist/Snapshot.lymx) joins the unread prefix to the list accumulated by the loop. The client proves that an append changes the owner while preserving the previous snapshot. [Equating them after the write](../../tests/installed-toolchain/collections/array-list/RejectedSnapshot.lym) fails.

Both [bulk append loops](array-list/stdlib/lym/collections/arraylist/Appending.lymx) prove that the output is the target's entry sequence followed by the source's entry sequence. Growth preserves the source's original array. With spare capacity, self-append reads the current prefix and proves every original slot unchanged after each write. During growth, both paths read the original source and install the new array after both copies. Density of both inputs implies density on return. A program exception preserves the target's length and contents. `join` and `twice` check both contracts in a separate client. [Reversing the inputs](../../tests/installed-toolchain/collections/array-list/RejectedJoin.lym) fails. With sufficient capacity the probe checks the identity of the array and of every copied slot wrapper.

Clients use the public logical properties `length` and `limit` to verify normal exits. Factories create an empty list with the requested capacity. Each successful `add` or `insert` adds one element, `removeAt` takes one away, `clear` sets the length to zero and `addAll` adds the two entry lengths. The client proves that two writes through aliases grow the list twice, self-append doubles its length, the capacity query returns the initial capacity and the size query after clearing returns zero. These claims apply to arbitrary inputs of the declared types, conditional on normal return.

`collectTotal`, `mapTotal` and `filterTotal` read the input contents and length and declare `#modifies {}`. They write to newly allocated storage. The independent client proves that the input contents are preserved.

### Live traversal

`snapshotWalk` clears the original list through an alias and still visits 10, 20 and 30 in order on the saved snapshot. The client proves that appending to a separate list preserves an independent counter on both exits.

`forEach` accepts a callback that may throw and has no access to mutable state. Both exits preserve the list length and contents. [Clearing the list through an alias](../../tests/installed-toolchain/collections/array-list/RejectedReentry.lym) fails at callback binding. For wider access, `forEachGuarded` explicitly chooses a runtime check against reentrant writes and releases the guard during cleanup.

`forEachWith<S,step>(state,visit)` lets a closure read and write the designated `VisitState<S>.value`. It must terminate without throwing and change each incoming value `s` to `step(s,item)`. Traversal reads the live array in order. On success every position was occupied and the final state equals the [successive transitions from the initial value](array-list/stdlib/lym/collections/arraylist/Traversal.lymx). The JVM receives neither the proof parameter `step` nor the history of the slots. For 0, 1, 257 and 4097 items, [the probe](../../tests/installed-toolchain/collections/array-list/Costs.java) checks one slot read and one callback invocation per item in order, with no new array or list cells during traversal.

The independent client proves that `countAll` adds the list length to any initial count. With the same traversal, `trace` prepends each item to a log, retaining duplicates. Starting at 7, the client gets 7 for an empty list and reads 11 through an alias after four visits. Neither [updating a different counter](../../tests/installed-toolchain/collections/array-list/RejectedVisitor.lym) nor [incrementing twice](../../tests/installed-toolchain/collections/array-list/RejectedStep.lym) establishes a single increment at each visit.

`forEachUntil<S,plan>` lets a visit update the designated state and throw a supplied exception. Given `dense` at entry, the [stepwise proof](array-list/stdlib/lym/collections/arraylist/Search.lymx) identifies the first requested stop. The failing write and exception identity survive, and later elements receive no visits. Success gives the fold of the entire entry sequence. Both exits preserve the list contents.

The client `recordUntil` starts with log `[9]` and prepends items from `[3,2,3,7]`. Stopping at 3 gives `[3,9]`. Throwing on the final 7 and completing a search for 8 produce identical logs, so the client also checks the exception. Checks reject [omitting the last log entry](../../tests/installed-toolchain/collections/array-list/RejectedVisitStop.lym) and [reading the list through an alias](../../tests/installed-toolchain/collections/array-list/RejectedVisitRead.lym).

### Folding the public sequence

`foldTotal(initial,step)` takes a total function and passes it the previous accumulator and the current item in increasing index order. An empty list returns the initial value. On normal return the result equals the left fold [`foldValues`](array-list/stdlib/lym/collections/arraylist/Folding.lymx) over the entry sequence. The final state of `forEachWith` satisfies the same formula. The proof of `visitFold` connects the slot transitions to the sequence by induction on the prefix length.

The client `checkBoth` proves that prepending each item produces the same result with either call for any input. The client `checkedFold` proves that starting from `[9]` and visiting `[3,2,3,7]` produces `[7,3,2,3,9]`, and that empty input preserves `[9]`. A [claim that discards the initial value](../../tests/installed-toolchain/collections/array-list/RejectedFoldInitial.lym) fails. The JVM probe checks the accumulator and item on each call. The traversal reads each slot once, writes none and never copies the source array.

With `dense` at entry, `findWith`, `anyWith` and `allWith` rule out internal exceptions. The same holds for `get` once the logical index check succeeds. On both exits, `appendTwice` preserves an incoming `dense` guarantee. The client `mappedSum` builds `[10,20,30]` from empty, increments each element and proves that the fold returns 63.

### Interrupted in-place updates

`mapInPlaceWith<S,plan>(state,issue,update)` checks each call against `#satisfies(updateContract<A,S>(plan,issue), state = state.value)`. The callback can read and write only the designated field. It updates that field, then either returns the replacement or throws the supplied exception according to the incoming state and item. Both exits preserve the length and storage identity. If every live slot was occupied on entry, all remain occupied.

The [prefix proof](array-list/stdlib/lym/collections/arraylist/InPlace.lymx) computes the state after `k` successes from the original slots and initial state. Normal return commits every replacement. If the list was writable and all live slots were occupied, failure leaves some `k < length` successful replacements in order, preserving all slots from index `k` onward. The callback state includes the failing call and the exception is `issue` itself. A guarded traversal may instead block the update before any callback runs.

The [client](array-list-client/src/app/Main.lym) rules out normal return on input `[10,20,30,40]` with a counter starting at zero and failure on call three. After catching the exception, `recover` proves its identity, a final count of 3 and contents `[11,21,30,40]`. An alias sees the same contents at runtime. Checks reject [a fresh exception](../../tests/installed-toolchain/collections/array-list/RejectedExceptionIdentity.lym), [a missing write](../../tests/installed-toolchain/collections/array-list/RejectedFailedWrite.lym), [a different counter](../../tests/installed-toolchain/collections/array-list/RejectedOtherState.lym), [an extra count](../../tests/installed-toolchain/collections/array-list/RejectedFailureCount.lym) and [a claimed write to the failed slot](../../tests/installed-toolchain/collections/array-list/RejectedFailedSlot.lym).

The [three-party test](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/ArrayListCallbackJvmTest.kt) publishes the callback separately. After removing the source of both providers, the client proves the third-call failure again, links and runs. Changing the stop count, exception or state object, or writing an extra field, fails checking.

The JVM probe checks the empty case, then first, middle and last failure and full success at lengths 1, 4, 257 and 4097. Each call reads one item and each success writes one. The loop copies no arrays and builds no lists. The static plan and history are absent from the method parameters.

### Query guarantees

Both containers expose [read-only computed properties](../../doc/language-reference/09-state-heap-snapshots.md#只读计算属性) (Chinese). Read the current counts with `xs.size` and `tree.size`. The list also provides `xs.capacity` and `xs.isEmpty`. In the [list client](array-list-client/src/app/Main.lym), `lengths` uses `for (i in xs.indices)` to select the range once on entry. Later changes to the list's length leave that range unchanged. Mutating methods such as `xs.clear()` keep their argument lists.

Both implementations of `size` and the list's `capacity` promise to terminate without throwing, keep the receiver private, read only its state and perform no writes. Each client's `count` reuses these guarantees. The list client also proves that reading the size preserves capacity without unfolding `capacityOf`.

## TreeMap

The [tree and search proofs](tree-map/stdlib/lym/collections/treemap/Shape.lymx) work with an arbitrary payload. Rotations preserve the entire in-order sequence, whose length equals the node count. Counting empty leaves at black height zero, every valid black-rooted tree of black height `b` and size `n` satisfies `2^b ≤ n + 1`. Every downward search visits at most `2b` nodes. Removing either leaf from an all-black three-node tree while leaving its sibling black gives unequal black heights. Recoloring the sibling restores balance in both cases. These theorems assume a finite tree. Establishing that the mutable links represent such a tree after every operation requires a separate proof.

[Implementation](tree-map/stdlib/lym/collections/treemap/TreeMap.lym) · [Client](tree-map-client/src/app/Main.lym) · [Expected results](../../tests/installed-toolchain/collections/tree-map/Expected.json) · [Internal checks](../../tests/installed-toolchain/collections/tree-map/Audit.lym)

```sh
python3 tools/check_collections.py tree-map
```

`empty<K,V>(before) using (laws)` binds the actual pure comparator. [Order laws](tree-map/stdlib/lym/collections/treemap/Order.lymx) require irreflexivity of strict precedence and transitivity of both the relation and its complement. They imply asymmetry, an equivalence relation on ties and identical search decisions at every pivot for equivalent keys. The client supplies evidence for the natural, captured reverse and projected orders. An ascending proof cannot certify the reverse comparator. A mutable direction flag cannot be read from a pure comparator. Only the function is passed at run time.

Two keys identify the same binding when neither precedes the other. Replacement retains the first representative and returns the previous value. The immutable snapshot holds ordered `Entry<K,V>` values. Live traversal in `LinkedTreeMap` follows parent links with a constant number of cursors. A callback failure stops the traversal and releases the reentrancy guard.

### Mutable tree with checked black heights and entries

The [public methods](tree-map/stdlib/lym/collections/treemap/TreeMap.lym) write a single state record on the receiver. It stores the order, count and root. [Nodes and repairs](tree-map/stdlib/lym/collections/treemap/Ranked.lymx) carry indices for the black height and the in-order sequence. A `Page` represents a black node alone or together with its red left child. Its children have black roots of equal black height. Empty leaves have height zero. Adjacent red nodes and unequal black heights are unrepresentable.

Updates rebuild the search path and share unaffected subtrees. Insertion can pass a split with two equal-height children and one pivot up one level. Deletion can borrow from a sibling or merge, propagating a one-level deficit. For an internal pivot, `takeMin` returns the successor and the right subtree without it. Each intermediate type constrains both the height and the sequence. The root can gain or lose one level. The count must equal the new sequence length before the new root can be installed. Clients cannot modify subtrees.

`get`, `contains` and `snapshot` are read-only. Each write returns the entry binding and specifies the entire new sequence using `revised`. The client proves a read after an aliased write for arbitrary keys and values in `storeAndRead`. After inserting 3, 2 and 1, replacing 2 and removing 3, `staged` proves that the snapshot is exactly `[(1,10),(2,22)]`. Removing 4 instead, duplicating a pivot in a merge, losing a deficit or failing to install the new root all fail verification.

`unpack` interprets the actual root as a binary tree. For every `Page`, `balancedPage` proves the red-black properties and `unpacked` proves that appending any tail to the in-order sequence gives exactly its index applied to that tail. `installedHeight` and `installedPath` express the height and path bounds using the receiver's entry count. Search, update and successor extraction recurse on one child one level lower. Repair can inspect one adjacent sibling per level on the way back. The bytecode counts below check executed accesses separately.

The black height, sequence indices and proofs erase. Only explicit snapshots allocate result lists. For 16,384 keys in ascending and seeded shuffled order, the maximum numbers of distinct pages visited per lookup were 14 and 11. Updates allocated at most 27 and 21 new pages including repairs. These counts exclude other objects.

### Ordered visits and interruption

`TreeMap.forEach` passes the key and value separately. Its callback has no access to mutable storage. `forEachWith<S,plan>(state,issue,visit)` passes the whole entry and permits access to `state.value`. Each call satisfies `walkContract` for its own incoming state and entry. The specification `walk` accumulates state in order, committing the first failing transition before stopping. The postconditions connect this result to the actual state, exit and original exception. Both methods preserve the entries.

Each cursor frame stores one pending binding and its right subtree. The stack is indexed by the remaining sequence. `advance` takes its head and pushes the left spine of that subtree. The sequence length strictly decreases, without a runtime counter. Full traversal pushes and consumes each binding exactly once. At every visit the probe checks that the outstanding frame count stays within the height bound. It also checks first, middle and last failure. Neither loop allocates lists or new tree nodes.

The [cursor proof](tree-map/stdlib/lym/collections/treemap/Ranked.lymx) connects the loop invariant `cursorBound` in both traversals to the pushes actually performed. A tree with `n` bindings and black height `h` satisfies `2^h ≤ n+1`. Every prefix, including one interrupted by a callback, uses at most `n` cumulative pushes and holds at most `2h` pending frames. Completion entails exactly `n` pushes. The client `traceAll` proves that a full visit adds exactly `n` entries to any initial log. Callback work and physical allocations are separate costs.

The client proves in `stopFirst` that a two-entry input yields the original exception, one new log key 1 and the same map. `loggedFirst` constructs that input and proves the result `[1]` from an initially empty map and log. Recording the value instead of the key and deleting the next entry through an alias are both rejected at binding.

### Interruptible comparisons

`changeWith<S,plan>(k,w,state,issue,test)` uses the repairs from `put` and `remove`. Every request passes the original order, search key and current pivot to the callback. Its result `Verdict<K,q>` must certify the direction for that request `q`. A callback can obtain this result with `compareKeys(q)`. The callback satisfies `comparisonContract` for its state, stopping decision and exception. Both comparisons and ordered visits use `VisitPlan` and `walk`.

`comparisons(k)` describes the requests at method entry. Execution asks for one pivot at a time, follows the returned verdict and installs the new root once on success. Each black level asks at most two questions and follows one child. The proof `comparisonCost` bounds the length by twice the black height. Failure retains the last external write and preserves the map, order and size. The client's reverse log reads `[3,2]` when deletion of key 3 stops at the second pivot. The old value is still 30. Checks reject [swapped operands](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonOrder.lym), [reading the tree through an alias](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonRead.lym) and [throwing a different exception](../../tests/installed-toolchain/collections/tree-map/RejectedComparisonError.lym).

The [JVM probe](../../tests/installed-toolchain/collections/tree-map/Costs.java) interrupts deletion at every pivot along the paths for the first, middle and last keys. It checks root identity, writes and calls. Each successful request accounts for one or two order tests on the supplied operands. The probe observed no duplicate search or runtime list for the logical sequence of requests. Temporary closures and request objects grow with path length.

### Linked nodes with in-place updates

The [second representation](tree-map/stdlib/lym/collections/treemap/Linked.lym) uses `linked<K,V>(before) using (laws)` to create a `LinkedTreeMap`. It keeps mutable node identities and tests in-place writes and intermediate states separately.

The public `length` observation reads the private count. A new map starts at zero and `size` returns the entry count unchanged. On normal return, `sizeAfterPut` and `sizeAfterRemove` relate the old value option to the new count. The independent client proves that only a new insertion increments the count and only a successful deletion decrements it. The walk below separately compares this count with the actual number of nodes.

Both rotation directions use one local helper. Deleting a node with two children uses its in-order successor. Repair depends on the color at the vacated position. Empty subtrees have no parent pointer, so the repair loop carries the parent and side explicitly. Comparisons finish before link changes begin.

A temporary module runs the internal checks in the same file as the implementation. All insertion and deletion orders on five keys give 14,400 combinations. A separate walk checks root color, key bounds, parent links, red nodes, black height, values and counts after each update. Further checks cover two all-black tree deletions, four monotone 63-key sequences and a mixed sequence. The checker must detect a missing parent link, a red root and a missing black level. The standalone client uses an independently published library without test code.

Whole-tree checks on the linked representation cover these finite inputs.
