package audit;

import lym.collections.arraylist.$Fns;
import lym.collections.arraylist.ArrayList;
import lym.collections.arraylist.VisitState;
import lym.core.Option$none;
import lym.core.Option$some;
import lym.core.Result$err;
import lym.core.Result$ok;
import static audit.Meter.*;

public final class Costs {
    private static Object[] backing(ArrayList xs) {
        require(xs.f0 instanceof Object[], "backing must be the array itself");
        var data = (Object[]) xs.f0;
        require($Fns.capacity(xs) == data.length, "capacity");
        return data;
    }

    private static void slots(ArrayList xs) {
        Object[] data = backing(xs);
        int n = $Fns.size$(xs);
        require(0 <= n && n <= data.length, "length");
        for (int i = 0; i < n; i++) require(data[i] instanceof Option$some, "empty live slot");
        for (int i = n; i < data.length; i++) require(data[i] == Option$none.INSTANCE, "retained tail");
    }

    private static void append(int n) {
        var xs = $Fns.empty();
        var data = backing(xs);
        require(data.length == 0, "empty backing");
        reset();
        int copies = 0, expansions = 0, allocated = 0;
        for (int i = 0; i < n; i++) {
            int before = backingReads;
            $Fns.add(xs, i);
            // Reserve inspects the old store, then add writes through the current one.
            require(backingReads > before && backingReads <= before + 2, "extra backing read for the logical snapshot");
            var prior = data;
            data = backing(xs);
            if (i == prior.length) {
                require(data != prior && data.length == Math.max(1, 2 * i), "geometric growth");
                copies += i;
                allocated += data.length;
                expansions++;
                for (int j = 0; j < i; j++) require(data[j] == prior[j], "copied slot identity");
            } else require(data == prior, "unexpected backing replacement");
            require($Fns.size$(xs) == i + 1 && ((int) ((Option$some) data[i]).f0) == i, "appended value");
            require(arrays == expansions && slots == allocated && initialized == allocated, "allocation");
            require(reads == copies && writes == copies + i + 1 && bulkCopies == 0, "slot work");
            require(wrappers == i + 1 && listCells == 0, "unexpected representation");
        }
        slots(xs);
        require(copies <= 2 * n && allocated <= 4 * n, "cumulative growth work");
        System.out.printf("array-list n=%d growth=%d moved=%d allocated=%d reads=%d writes=%d boxes=%d%n",
                n, expansions, copies, allocated, reads, writes, wrappers);
    }

    private static void appendRanges(int n) {
        var xs = $Fns.withCapacity(3 * n);
        var ys = $Fns.withCapacity(n);
        for (int i = 0; i < n; i++) {
            $Fns.add(xs, i);
            $Fns.add(ys, i + 1);
        }
        Object[] target = backing(xs);
        Object[] source = backing(ys);
        reset();
        $Fns.addAll(xs, xs);
        require(arrays == 0 && reads == n && writes == n && bulkCopies == 0 &&
                wrappers == 0 && listCells == 0 && target == backing(xs), "self with room");
        require($Fns.size$(xs) == 2 * n, "self length");
        for (int i = 0; i < n; i++) require(target[i] == target[i + n], "self slot identity");
        reset();
        $Fns.addAll(xs, ys);
        require(arrays == 0 && reads == n && writes == n && bulkCopies == 0 &&
                wrappers == 0 && listCells == 0 && target == backing(xs), "different source with room");
        require($Fns.size$(xs) == 3 * n && backing(ys) == source && $Fns.size$(ys) == n, "source length");
        for (int i = 0; i < n; i++) {
            require(source[i] == target[i + 2 * n] && (int) $Fns.get(ys, i) == i + 1, "source identity");
        }
        $Fns.clear(ys);
        reset();
        $Fns.addAll(xs, ys);
        require(arrays == 0 && reads == 0 && writes == 0 && bulkCopies == 0 &&
                wrappers == 0 && listCells == 0 && target == backing(xs) && $Fns.size$(xs) == 3 * n, "empty source");
        slots(xs);
        slots(ys);
    }

    // The meter instruments the published collection only. Work done inside
    // the test callbacks (including boxed accumulators) is outside the count.
    private record Instructions(int newObjects, int integerValueOf, int intValue) {}
    private record Traversals(Instructions forEach, Instructions foldTotal) {}

    private static Instructions measured(String operation, int n) {
        System.out.printf("array-list n=%d %s reads=%d BigInteger calls=%d NEW=%d Integer.valueOf=%d intValue=%d%n",
                n, operation, reads, bigIntegerCalls, newObjects, integerValueOfCalls, intValueCalls);
        return new Instructions(newObjects, integerValueOfCalls, intValueCalls);
    }

    private static Traversals visits(int n) {
        var xs = $Fns.withCapacity(n);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        var state = new VisitState<Object>(0);
        reset();
        $Fns.forEachWith(xs, state, item -> {
            int k = (int) state.f0;
            require(k == (int) item, "state or visit out of order");
            state.f0 = k + 1;
        });
        require((int) state.f0 == n && reads == n && writes == 0 && backingReads == 1, "one read per visit");
        require(arrays == 0 && bulkCopies == 0 && wrappers == 0 && listCells == 0, "proof copied the live sequence");
        reset();
        var seen = new int[1];
        $Fns.forEach(xs, item -> {
            require((int) item == seen[0]++, "out of order");
            return new Result$ok(kotlin.Unit.INSTANCE);
        });
        require(seen[0] == n && reads == n && writes == 0 && arrays == 0 && listCells == 0, "read-only visits");
        // The current dynamic bounds check converts two operands, adds one and compares.
        // Leave room to discharge that check statically without weakening the cost ceiling.
        require(bigIntegerCalls <= 4 * n, "unexpected unbounded arithmetic in forEach");
        var each = measured("forEach", n);
        reset();
        seen[0] = 0;
        var folded = $Fns.foldTotal(xs, 7, acc -> item -> {
            int k = seen[0]++;
            require((int) acc == k + 7 && (int) item == k, "fold input or accumulator");
            return (int) acc + 1;
        });
        require((int) folded == n + 7 && seen[0] == n && reads == n && writes == 0, "fold result or cost");
        require(arrays == 0 && bulkCopies == 0 && wrappers == 0 && listCells == 0, "fold copied the source");
        require(bigIntegerCalls <= 4 * n, "unexpected unbounded arithmetic in foldTotal");
        return new Traversals(each, measured("foldTotal", n));
    }

    private static void search(int n, int stop) {
        var xs = $Fns.withCapacity(n);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        int expected = Math.min(n, stop + 1);
        for (int kind = 0; kind < 3; kind++) {
            boolean target = kind != 2;
            var state = new VisitState<Object>(0);
            lym.abi.Fn$OZ test = item -> {
                int k = (int) state.f0;
                require(k == (int) item && k < expected, "search continued or read out of order");
                state.f0 = k + 1;
                return (k == stop) == target;
            };
            reset();
            if (kind == 0) {
                var out = $Fns.findWith(xs, state, test);
                require(stop < n ? out instanceof Option$some x && (int) x.f0 == stop : out == Option$none.INSTANCE,
                        "first match");
            } else if (target) {
                require($Fns.anyWith(xs, state, test) == (stop < n), "any verdict");
            } else {
                require($Fns.allWith(xs, state, test) == (stop >= n), "all verdict");
            }
            require((int) state.f0 == expected && reads == expected && writes == 0 && backingReads == 1, "search cost");
            require(arrays == 0 && bulkCopies == 0 && listCells == 0 && wrappers == (stop < n ? 1 : 0), "search allocation");
        }
    }

    private static void collect(int n) {
        var xs = $Fns.withCapacity(n + 11);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        Object[] original = backing(xs);
        for (int kind = 0; kind < 3; kind++) {
            boolean map = kind == 0;
            boolean none = kind == 2;
            int[] visited = {0};
            reset();
            var out = map ? $Fns.mapTotal(xs, x -> {
                require((int) x == visited[0]++, "map order");
                return (int) x + 7;
            }) : $Fns.filterTotal(xs, x -> {
                require((int) x == visited[0]++, "filter order");
                return !none && (int) x % 2 == 0;
            });
            int kept = map ? n : none ? 0 : (n + 1) / 2;
            require(visited[0] == n && reads == n && writes == kept, "one scan, one write per output");
            require(arrays == 1 && slots == n && initialized == n && bulkCopies == 0, "transform storage");
            require(wrappers == kept && listCells == 0, "extra intermediate sequence or box");
            require(original == backing(xs) && backing(out) != original && $Fns.size$(out) == kept, "result alias or length");
            for (int i = 0; i < n; i++) require((int) $Fns.get(xs, i) == i, "source changed");
            for (int i = 0; i < kept; i++) require((int) $Fns.get(out, i) == (map ? i + 7 : 2 * i), "output order");
            slots(out);
        }
    }

    private static void sort(int n, int order) {
        var xs = $Fns.withCapacity(n + 11);
        Integer[] original = new Integer[n];
        for (int i = 0; i < n; i++) {
            original[i] = order == 0 ? i : order == 1 ? n - i : (i * 13 + 3) % 7;
            $Fns.add(xs, original[i]);
        }
        Object[] storage = backing(xs);
        Object[] expected = storage.clone();
        int swaps = 0, comparisons = 0;
        for (int i = 1; i < n; i++) {
            for (int j = i; j > 0; j--) {
                comparisons++;
                if (original[j - 1] <= original[j]) break;
                swaps++;
                Integer value = original[j - 1];
                original[j - 1] = original[j];
                original[j] = value;
                Object box = expected[j - 1];
                expected[j - 1] = expected[j];
                expected[j] = box;
            }
        }
        int[] calls = {0};
        reset();
        $Fns.sortTotal(xs, a -> b -> {
            calls[0]++;
            return (int) a <= (int) b;
        });
        require(calls[0] == comparisons && reads == 2 * comparisons && writes == 2 * swaps, "insert sort cost");
        require(arrays == 0 && bulkCopies == 0 && wrappers == 0 && listCells == 0, "sort copied or reboxed an item");
        require(storage == backing(xs) && n == $Fns.size$(xs), "sort resized");
        for (int i = 0; i < storage.length; i++) require(storage[i] == expected[i], "slot identity after sorting");
        slots(xs);
    }

    private static void visitUntil(int n, int stop) {
        var xs = $Fns.withCapacity(n);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        Object[] original = backing(xs);
        var state = new VisitState<Object>(0);
        var issue = new RuntimeException("stopped");
        reset();
        try {
            $Fns.forEachUntil(xs, state, issue, item -> {
                int k = (int) state.f0;
                require(k == (int) item && k <= stop, "visit past first stop or out of order");
                state.f0 = k + 1;
                return k == stop ? new Result$err(issue) : new Result$ok(kotlin.Unit.INSTANCE);
            });
            require(stop >= n, "missing visit interruption");
        } catch (RuntimeException raised) {
            require(raised == issue && stop < n, "wrong visit interruption");
        }
        int expectedCalls = Math.min(stop + 1, n);
        require((int) state.f0 == expectedCalls && reads == expectedCalls && writes == 0 && backingReads == 1,
                "unexpected visit work");
        require(arrays == 0 && listCells == 0 && bulkCopies == 0 && wrappers == 0, "visit copied input");
        require(original == backing(xs) && $Fns.size$(xs) == n, "visit changed backing or length");
    }

    private static void transform(int n, int stop) {
        var xs = $Fns.withCapacity(n);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        Object[] original = backing(xs);
        var state = new VisitState<Object>(0);
        var issue = new RuntimeException("interrupted");
        reset();
        try {
            $Fns.mapInPlaceWith(xs, state, issue, item -> {
                int k = (int) state.f0;
                require(k == (int) item, "unexpected input or call order");
                state.f0 = k + 1;
                return k == stop ? new Result$err(issue) : new Result$ok(k + 1);
            });
            require(stop >= n, "missing interruption");
        } catch (RuntimeException raised) {
            require(raised == issue && stop < n, "wrong interruption");
        }
        int expectedCalls = Math.min(stop + 1, n);
        int committed = Math.min(stop, n);
        require((int) state.f0 == expectedCalls && reads == expectedCalls && writes == committed,
                "unexpected callback or write count");
        require(arrays == 0 && listCells == 0 && bulkCopies == 0 && wrappers == committed,
                "unexpected temporary storage");
        require(original == backing(xs) && $Fns.size$(xs) == n, "changed backing or length");
        for (int i = 0; i < n; i++) require((int) $Fns.get(xs, i) == (i < stop ? i + 1 : i), "wrong prefix");
        slots(xs);
    }

    private static void windows() {
        var xs = $Fns.withCapacity(5);
        var shared = new Object();
        var replacement = new Object();
        for (int i = 0; i < 5; i++) $Fns.add(xs, shared);
        Object[] original = backing(xs);
        reset();
        var left = $Fns.view(xs, 0, 2);
        var adjacent = $Fns.view(xs, 2, 5);
        var overlap = $Fns.view(xs, 1, 3);
        require(left.s0 == xs && left.s1 == 0 && left.s2 == 2 && adjacent.s0 == xs && overlap.s0 == xs,
                "view must retain the owner and endpoints");
        require($Fns.length(left) == 2 && $Fns.length(adjacent) == 3 && $Fns.length(overlap) == 2,
                "window lengths");
        require(arrays == 0 && reads == 0 && writes == 0 && wrappers == 0 && listCells == 0 && backingReads == 0,
                "computing a length materialized a snapshot");
        Object neighbor = original[2];
        $Fns.set(left, 1, replacement);
        require($Fns.get(overlap, 0) == replacement && $Fns.get(adjacent, 0) == shared && original[2] == neighbor,
                "disjoint slots can hold the same reference");
        require(arrays == 0 && reads == 2 && writes == 1 && wrappers == 1 && listCells == 0 && bulkCopies == 0,
                "view access must not copy the array");
        $Fns.reserve(xs, 13);
        Object[] current = backing(xs);
        require(original != current && current[2] == neighbor, "growth must preserve references");
        reset();
        $Fns.set(overlap, 1, replacement);
        require($Fns.get(adjacent, 0) == replacement && current[2] != neighbor && original[2] == neighbor,
                "view must write through the current owner, leaving the old array untouched");
        require(arrays == 0 && reads == 1 && writes == 1 && wrappers == 1 && listCells == 0 && bulkCopies == 0,
                "view access after growth");
        slots(xs);
    }

    private static void edits(int n) {
        var xs = $Fns.withCapacity(n + 1);
        for (int i = 0; i < n; i++) $Fns.add(xs, i);
        Object[] data = backing(xs);
        var left = $Fns.view(xs, 0, n);
        var right = $Fns.view(xs, 1, n);
        reset();
        $Fns.set(left, 1, -1);
        require((int) $Fns.get(right, 0) == -1, "overlap");
        $Fns.set(xs, 1, 1);
        $Fns.reserve(xs, n + 1);
        require(arrays == 0 && reads == 1 && writes == 2 && bulkCopies == 0 && data == backing(xs), "point operations");
        for (int i : new int[]{0, n / 2, n}) {
            reset();
            $Fns.insert(xs, i, -1);
            require(reads == n - i && writes == n - i + 1 && arrays == 0, "insert");
            reset();
            require((int) $Fns.removeAt(xs, i) == -1, "removed value");
            require(reads == n - i + 1 && writes == n - i + 1 && arrays == 0, "remove");
            slots(xs);
        }
        reset();
        $Fns.addAll(xs, xs);
        require(arrays == 1 && reads == 2 * n && writes == 2 * n && bulkCopies == 0, "self append");
        require(backing(xs) != data && (int) $Fns.get(left, 1) == 1, "view after growth");
        for (int i = 0; i < 2 * n; i++) require((int) $Fns.get(xs, i) == i % n, "self append order");
        slots(xs);
        reset();
        int[] calls = {0};
        $Fns.mapInPlace(xs, item -> new Result$ok((int) item + ++calls[0]));
        require(calls[0] == 2 * n && reads == 2 * n && writes == 2 * n &&
                arrays == 0 && bulkCopies == 0 && listCells == 0, "in-place traversal");
        reset();
        $Fns.snapshot(xs);
        require(listCells == 2 * n && reads == 2 * n && writes == 0 && arrays == 0, "explicit snapshot");
        reset();
        $Fns.clear(xs);
        require(writes == 2 * n && reads == 0 && arrays == 0, "clear");
        slots(xs);
        $Fns.clear(xs);
        require(writes == 2 * n, "repeated clear");
    }

    public static void main(String[] args) {
        for (int n : new int[]{0, 1, 2, 3, 17, 257, 4096, 4097, 65537}) append(n);
        for (int n : new int[]{0, 1, 257, 4097}) appendRanges(n);
        // Permit fixed setup work, but compare each instruction and method separately.
        var empty = visits(0);
        for (int n : new int[]{1, 257, 4097}) {
            var actual = visits(n);
            if (!actual.equals(empty)) throw new AssertionError(
                    "traversal costs depend on length: n=0 " + empty + ", n=" + n + " " + actual);
        }
        for (int n : new int[]{0, 1, 2, 17, 257}) for (int order = 0; order < 3; order++) sort(n, order);
        for (int n : new int[]{0, 1, 257, 4097}) {
            collect(n);
            for (int stop : new int[]{0, n / 2, Math.max(0, n - 1), n}) {
                search(n, stop);
                visitUntil(n, stop);
            }
        }
        transform(0, 0);
        for (int n : new int[]{1, 4, 257, 4097}) {
            for (int stop : new int[]{0, n / 2, n - 1, n}) transform(n, stop);
        }
        windows();
        edits(257);
    }
}
