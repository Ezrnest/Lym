package audit;

import java.lang.classfile.ClassFile;
import java.lang.classfile.instruction.InvokeInstruction;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Random;
import java.util.jar.JarFile;
import lym.abi.Pair$OO;
import lym.collections.treemap.$Fns;
import lym.collections.treemap.TreeMap;
import lym.collections.treemap.WalkState;
import lym.core.List$cons;
import lym.core.List$nil;
import lym.core.Option$none;
import lym.core.Option$some;
import lym.core.Result$err;
import lym.core.Result$ok;
import static audit.Meter.*;

public final class Costs {
    private static int comparisons;

    private static void start() {
        reset();
        comparisons = 0;
    }

    private static int heightLimit(int size) {
        return 2 * (31 - Integer.numberOfLeadingZeros(size + 1));
    }

    private static void point(int size, int newNodes, int allowedRotations) {
        int h = heightLimit(size);
        require(cells == newNodes && rotations <= allowedRotations, "new nodes and rotations");
        require(comparisons <= 2 * h && (size == 0 || comparisons > 0), "key comparisons");
        require(visited.size() <= 4 * h + 4 && nodeReads + nodeWrites <= 36 * h + 24, "node work");
        require(listCells == 0 && arrays == 0 && bulkCopies == 0, "implicit collection copy");
    }

    private static void walk(int size, int materialized) {
        require(visited.size() == size && nodeReads <= 12 * size && nodeWrites == 0, "linear walk");
        require(cells == 0 && listCells == materialized && comparisons == 0 &&
                arrays == 0 && bulkCopies == 0, "traversal allocation");
    }

    private static void check(int n, boolean shuffled) {
        var keys = new ArrayList<Integer>();
        for (int i = 0; i < n; i++) keys.add(i);
        if (shuffled) Collections.shuffle(keys, new Random(982_451_653));
        var tree = $Fns.linked(x -> y -> {
            comparisons++;
            return (int) x < (int) y;
        });
        int maxInsert = 0, maxLookup = 0, maxRemove = 0, maxCompared = 0;
        int insertionRotations = 0, deletionRotations = 0, insertBoxes = 0, removeBoxes = 0;
        int length = 0;
        for (int key : keys) {
            start();
            require($Fns.put(tree, key, key) == Option$none.INSTANCE, "first insert");
            point(length, 1, 2);
            insertionRotations += rotations;
            insertBoxes += wrappers;
            maxInsert = Math.max(maxInsert, visited.size());
            require($Fns.size$(tree) == ++length, "count after insert");
        }
        for (int key = -1; key <= n; key++) {
            boolean found = 0 <= key && key < n;
            start();
            var value = $Fns.get(tree, key);
            require(found ? (int) ((Option$some) value).f0 == key : value == Option$none.INSTANCE, "lookup value");
            point(n, 0, 0);
            require(nodeWrites == 0 && visited.size() <= heightLimit(n) && comparisons <= 2 * visited.size(),
                    "lookup path");
            maxLookup = Math.max(maxLookup, visited.size());
            maxCompared = Math.max(maxCompared, comparisons);
            if (found) {
                start();
                var prior = $Fns.put(tree, key, ~key);
                require((int) ((Option$some) prior).f0 == key && $Fns.size$(tree) == n, "replacement");
                point(n, 0, 0);
            }
        }
        start();
        int[] next = {0};
        $Fns.forEach(tree, key -> value -> {
            require((int) key == next[0] && (int) value == ~next[0], "traversal order");
            next[0]++;
            return new Result$ok(kotlin.Unit.INSTANCE);
        });
        require(next[0] == n, "traversal count");
        walk(n, 0);
        int walkReads = nodeReads;
        start();
        var entries = $Fns.snapshot(tree);
        walk(n, n);
        for (int i = 0; i < n; i++) {
            var head = (List$cons) entries;
            var pair = (Pair$OO) head.f0;
            require((int) pair.f0 == i && (int) pair.f1 == ~i, "snapshot order");
            entries = head.f1;
        }
        require(entries == List$nil.INSTANCE, "snapshot count");
        start();
        require($Fns.remove(tree, -1) == Option$none.INSTANCE, "absent removal");
        point(n, 0, 0);
        require(nodeWrites == 0, "absent removal writes");
        if (shuffled) Collections.shuffle(keys, new Random(1_000_003));
        for (int key : keys) {
            start();
            var prior = $Fns.remove(tree, key);
            require((int) ((Option$some) prior).f0 == ~key, "removed value");
            point(length, 0, 3);
            deletionRotations += rotations;
            removeBoxes += wrappers;
            maxRemove = Math.max(maxRemove, visited.size());
            require($Fns.size$(tree) == --length, "count after removal");
        }
        if (n >= 256) require(insertionRotations > 0 && deletionRotations > 0, "missing rotation counters");
        System.out.printf("tree-map n=%d order=%s maxDistinct(insert,get,remove)=%d,%d,%d " +
                "maxGetComparisons=%d rotations(insert,remove)=%d,%d forEachLoads=%d " +
                "nodes=%d boxes(insert,remove)=%d,%d%n",
                n, shuffled ? "shuffled" : "ascending", maxInsert, maxLookup, maxRemove,
                maxCompared, insertionRotations, deletionRotations, walkReads, n, insertBoxes, removeBoxes);
    }

    // Each black level stores one or two bindings. A point update can
    // rebuild the path and one adjacent sibling per level during repair.
    private static void path(int size, boolean update) {
        int levels = heightLimit(size) / 2;
        require(comparisons <= 4 * levels && (size == 0 || comparisons != 0), "page comparisons");
        require(visited.size() <= (update ? 2 : 1) * levels, "page path length");
        require(nodeReads <= 10 * levels && nodeWrites >= 3 * cells && nodeWrites <= 5 * cells, "immutable page work");
        require(cells <= (update ? 3 * levels + 1 : 0), "page allocations");
        require(listCells == 0 && arrays == 0 && bulkCopies == 0, "materialized model");
    }

    private static void cursor(int size, int count) {
        // Every pushed binding is either consumed or still on the
        // root-to-leaf trail. Nothing beyond that trail is materialized.
        require(frames >= count && frames <= size && frames - count <= heightLimit(size), "pending traversal entries");
        require(comparisons == 0 && nodeWrites == 0 && cells == 0 && listCells == 0 &&
                arrays == 0 && bulkCopies == 0, "visitor allocated a collection");
    }

    private static void visits(TreeMap tree, int n) {
        start();
        int[] index = {0};
        $Fns.forEach(tree, k -> v -> {
            require((int) k == index[0] && (int) v == ~index[0], "walk order");
            cursor(n, ++index[0]);
            return new Result$ok(kotlin.Unit.INSTANCE);
        });
        require(index[0] == n && frames == n && nodeReads <= 3 * n, "full cursor traversal");
        var issue = new RuntimeException("stop");
        for (int stop : n == 0 ? new int[]{0} : new int[]{0, n / 2, n - 1, n}) {
            start();
            var state = new WalkState<Object>(0);
            try {
                $Fns.forEachWith(tree, state, issue, x -> {
                    int i = (int) state.f0;
                    require((int) x.f0 == i && (int) x.f1 == ~i, "stateful walk order");
                    cursor(n, i + 1);
                    state.f0 = i + 1;
                    return i == stop ? new Result$err(issue) : new Result$ok(kotlin.Unit.INSTANCE);
                });
                require(stop == n, "missed interruption");
            } catch (RuntimeException raised) {
                require(raised == issue && stop < n, "wrong interruption");
            }
            int seen = Math.min(stop + 1, n);
            cursor(n, seen);
            require((int) state.f0 == seen && $Fns.size$(tree) == n && nodeReads <= 3 * frames, "walk prefix");
        }
    }

    private static void decisions(TreeMap tree, int n) {
        var issue = new RuntimeException("interrupt compare");
        for (int key : new int[]{0, n / 2, n - 1}) {
            if (n == 0) break;
            int length = 0;
            // Replace by the same value to obtain the whole path. Interrupt a
            // deletion at each possible pivot of that path, including the last.
            for (int stop = -1; stop < length; stop++) {
                start();
                var state = new WalkState<Object>(0);
                var original = tree.f0;
                int[] charged = {0};
                int limit = stop;
                try {
                    var previous = $Fns.changeWith(tree, key,
                            limit < 0 ? new Option$some(~key) : Option$none.INSTANCE, state, issue, q -> {
                        int index = (int) state.f0;
                        require((int) q.f1 == key && comparisons == charged[0], "extra decision before pivot");
                        require(tree.f0 == original && cells == 0 && nodeWrites == 0, "edit before decision");
                        state.f0 = index + 1;
                        if (index == limit) return new Result$err(issue);
                        charged[0] += key < (int) q.f2 ? 1 : 2;
                        return new Result$ok($Fns.compareKeys(q));
                    });
                    length = (int) state.f0;
                    require(stop < 0 && (int) ((Option$some) previous).f0 == ~key, "missed interruption");
                    require(length > 0 && length <= heightLimit(n), "unbounded decision path");
                    path(n, true);
                } catch (RuntimeException raised) {
                    require(raised == issue && stop >= 0 && (int) state.f0 == stop + 1, "wrong decision prefix");
                    require(tree.f0 == original && nodeWrites == 0 && cells == 0, "change after interruption");
                    require(visited.size() <= heightLimit(n) / 2 && nodeReads <= 10 * heightLimit(n) / 2,
                            "unbounded interrupted path");
                }
                require(comparisons == charged[0] && listCells == 0 && arrays == 0 && bulkCopies == 0,
                        "duplicate decision or materialized route");
            }
        }
    }

    private static void ranked(int n, boolean shuffled) {
        var keys = new ArrayList<Integer>();
        for (int i = 0; i < n; i++) keys.add(i);
        if (shuffled) Collections.shuffle(keys, new Random(982_451_653));
        var tree = $Fns.empty(x -> y -> {
            comparisons++;
            return (int) x < (int) y;
        });
        int maxInsert = 0, maxLookup = 0, maxRemove = 0, maxCompared = 0, maxPages = 0;
        int length = 0;
        for (int key : keys) {
            start();
            require($Fns.put(tree, key, key) == Option$none.INSTANCE, "new page binding");
            path(length, true);
            require(cells > 0, "unobserved page allocation");
            maxPages = Math.max(maxPages, cells);
            maxInsert = Math.max(maxInsert, visited.size());
            require($Fns.size$(tree) == ++length, "count after page insert");
        }
        for (int key = -1; key <= n; key++) {
            boolean found = 0 <= key && key < n;
            start();
            var value = $Fns.get(tree, key);
            require(found ? (int) ((Option$some) value).f0 == key : value == Option$none.INSTANCE, "page lookup");
            path(n, false);
            maxLookup = Math.max(maxLookup, visited.size());
            maxCompared = Math.max(maxCompared, comparisons);
            start();
            require($Fns.contains(tree, key) == found, "page membership");
            path(n, false);
            if (found) {
                start();
                var prior = $Fns.put(tree, key, ~key);
                require((int) ((Option$some) prior).f0 == key && $Fns.size$(tree) == n, "page replacement");
                path(n, true);
                maxPages = Math.max(maxPages, cells);
            }
        }
        decisions(tree, n);
        visits(tree, n);
        start();
        var rows = $Fns.snapshot(tree);
        require(visited.size() <= n && 2 * visited.size() >= n && nodeReads <= 3 * n, "page walk");
        require(cells == 0 && listCells == n && comparisons == 0, "explicit page snapshot");
        for (int i = 0; i < n; i++) {
            var head = (List$cons) rows;
            var pair = (Pair$OO) head.f0;
            require((int) pair.f0 == i && (int) pair.f1 == ~i, "page order");
            rows = head.f1;
        }
        require(rows == List$nil.INSTANCE, "page snapshot length");
        start();
        require($Fns.remove(tree, -1) == Option$none.INSTANCE, "page absent removal");
        path(n, true);
        if (shuffled) Collections.shuffle(keys, new Random(1_000_003));
        for (int key : keys) {
            start();
            var prior = $Fns.remove(tree, key);
            require((int) ((Option$some) prior).f0 == ~key, "page removal");
            path(length, true);
            maxPages = Math.max(maxPages, cells);
            maxRemove = Math.max(maxRemove, visited.size());
            require($Fns.size$(tree) == --length, "count after page removal");
        }
        System.out.printf("tree-map n=%d order=%s maxDistinctPages(insert,get,remove)=%d,%d,%d " +
                "maxGetComparisons=%d maxAllocatedPages=%d%n", n, shuffled ? "shuffled" : "ascending",
                maxInsert, maxLookup, maxRemove, maxCompared, maxPages);
    }

    // A changed archive digest alone would also pass for a change confined to LinkedTreeMap.
    private static boolean delegatesMembership(String path) throws Exception {
        String owner = "lym/collections/treemap/$Fns";
        String parameters = "(Llym/collections/treemap/TreeMap;Ljava/lang/Object;)";
        try (var jar = new JarFile(path)) {
            var code = jar.getInputStream(jar.getJarEntry(owner + ".class")).readAllBytes();
            var contains = ClassFile.of().parse(code).methods().stream()
                .filter(m -> m.methodName().equalsString("contains") && m.methodType().equalsString(parameters + "Z"))
                .findFirst().orElseThrow();
            return contains.code().orElseThrow().elementStream().anyMatch(e ->
                e instanceof InvokeInstruction call && call.owner().asInternalName().equals(owner) &&
                    call.name().equalsString("get") && call.type().equalsString(parameters + "Llym/core/Option;"));
        }
    }

    public static void main(String[] args) throws Exception {
        require(!delegatesMembership(args[0]) && delegatesMembership(args[1]), "TreeMap membership replacement");
        for (int n : new int[]{0, 1, 2, 3, 17, 256, 4096, 16384}) {
            check(n, false);
            check(n, true);
            ranked(n, false);
            ranked(n, true);
        }
    }
}
