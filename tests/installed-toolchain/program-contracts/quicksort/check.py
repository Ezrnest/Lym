"""Verify and run the independently published half-open quicksort example."""
import argparse
from dataclasses import dataclass
import json
import re
from pathlib import Path
import shutil
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cold_check import check_case, run_timed, source_project


REPOSITORY = Path(__file__).resolve().parents[4]
EXAMPLES = REPOSITORY / "examples/program-contracts/quicksort"
FIXTURES = REPOSITORY / "tests/fixtures/program-contracts/quicksort"
SWAP = "swap/Swap.lym"
SWAP_PROVIDER = ("sortbag/Contents.lymx", SWAP)
RANGE = "sortrange/Window.lym"
PARTITION = "partitionloop/Partition.lym"
PARTITION_PROVIDER = (*SWAP_PROVIDER, RANGE, "sortmodel/Pivot.lym", "sortmodel/Descent.lymx", "sortmodel/Endpoint.lym",
                      "sortorder/PartitionOrder.lymx", "partitionhistory/Accepted.lymx", "partitionmath/Physical.lymx", PARTITION)
SORT = "sortengine/Sort.lym"
ASSEMBLY = "sortengine/Assembly.lymx"


def source_set(names):
    return {name: EXAMPLES / name for name in names}


def require_outside_write(report, path, source):
    line = next(i for i, row in enumerate(source.splitlines(), 1) if "Nat.Succ(saved)" in row)
    if not any((span := d.get("span")) and span["sourcePath"] == str(path)
               and span["line"] <= line <= span["endLine"]
               and "could not establish #reads/#modifies: cannot prove the requested read/write permission" in d["message"]
               for d in report["diagnostics"]):
        raise SystemExit(f"expected a footprint rejection covering the transient write: {report['diagnostics']}")


def check_swap(compiler, scratch):
    files = source_set(SWAP_PROVIDER)
    root = scratch / "swap"
    source_project(root, files)
    report = check_case(compiler, "swap on arbitrary valid indices (including aliases)", ["--project", root])
    if report["trustSummary"]["entries"]:
        raise SystemExit(f"swap introduced trusted assumptions: {report['trustSummary']}")
    source = root / "src" / SWAP
    original = source.read_text()
    extra = (original.replace("j: Index<n>)", "j: Index<n>, outside: Index<n>)")
             .replace("    a.setIndexed(i,second)", "    a.setIndexed(outside,Nat.Zero)\n    a.setIndexed(i,second)"))
    for label, changed, obligation in (
        ("the actual second write uses the wrong index", original.replace("a.setIndexed(j,first)", "a.setIndexed(i,first)"), "#ensures"),
        ("the actual second write uses the wrong value", original.replace("a.setIndexed(j,first)", "a.setIndexed(j,second)"), "#ensures"),
        ("a third authorized write breaks the whole-array equation",
         extra.replace("#modifies {a[i],a[j]}", "#modifies {a[i],a[j],a[outside]}"), "#ensures"),
        ("the third slot exceeds the declared footprint", extra, "#reads/#modifies"),
    ):
        source.write_text(changed)
        report = check_case(compiler, label, ["--project", root], 1)
        if not any(f"could not establish {obligation}:" in diagnostic["message"] for diagnostic in report["diagnostics"]):
            raise SystemExit(f"{label}: expected a {obligation} diagnostic, got {report['diagnostics']}")


def check_ranges(compiler, scratch, runtime):
    root = scratch / "bounds"
    window, _ = publish_jvm_provider(compiler, root, (*SWAP_PROVIDER, RANGE), "sortrange.exchangeIn")
    client = "rangeclient/Call.lym"
    consumer = root / "consumer"
    source_project(consumer, {client: FIXTURES / "client" / client})
    sources = consumer / "src"
    application = root / "client.jar"
    run_timed("cold-compile and link the client with widened permissions",
              [compiler, "--cold", "--source-root", sources, "--main", "rangeclient.main", "--jar", application,
               *publication_inputs((window,)), sources / client])
    observed = run_timed("execute the published window exchange through an alias", [runtime, application])
    if observed.strip().removeprefix("result: ").replace(" ", "") != "[9,5,3,8]":
        raise SystemExit(f"window exchange expected [9,5,3,8], got {observed.strip()!r}")

    name = "transient/Restored.lym"
    example = FIXTURES / "rejected" / name
    # The upper endpoint is readable and in bounds. Restoring it cannot authorize its first write.
    endpoint = example.read_text()
    below = (endpoint.replace("lo: Nat,hi: Nat,ordered: natLe(lo,hi)", "lo: Nat,first: Nat,hi: Nat,below: natLe(Nat.Succ(lo),first),ordered: natLe(first,hi)")
             .replace("room: natLe(Nat.Succ(hi)", "room: natLe(Nat.Succ(lo)")
             .replace("a[hi]} #modifies {a[lo", "a[lo]} #modifies {a[first")
             .replace("Size(hi),room", "Size(lo),room"))
    for case, body in (("after upper endpoint", endpoint), ("before lower endpoint", below),
                       ("empty interval", endpoint.replace("lo ..< hi", "hi ..< hi"))):
        project = scratch / case
        source_project(project, {name: example})
        source = project / "src" / name
        source.write_text(body)
        report = check_case(compiler, case, ["--project", project], expected_exit=1)
        require_outside_write(report, source, body)


def check_recursive_ranges(compiler, scratch):
    name = "recursivewindow/Transient.lym"
    files = {name: FIXTURES / "rejected" / name}
    project = scratch / "recursive-window"
    source_project(project, files)
    file = project / "src" / name
    original = file.read_text()
    report = check_case(compiler, "recursive window rejects the transient endpoint write", ["--project", project], 1)
    require_outside_write(report, file, original)
    file.write_text(original.replace("#modifies {a[lo ..< hi]}", "#modifies {a[hi]}"))
    check_case(compiler, "recursive window grants the two endpoint writes", ["--project", project])


def check_decrease(compiler, scratch):
    files = source_set((*PARTITION_PROVIDER, ASSEMBLY, SORT))
    root = scratch / "same-interval"
    source_project(root, files)
    reject_same_range(compiler, root)


def reject_same_range(compiler, root, libraries=(), identity=None):
    file = root / "src" / SORT
    original = file.read_text()
    calls = {
        "left": "quicksort(n,a,lo,p,split.lower,natLeOfSucc(p)(n.toNat,split.index.valid))",
        "right": "quicksort(n,a,Nat.Succ(p),Nat.Succ(last),split.upper,windowBound)",
    }
    same = "quicksort(n,a,lo,Nat.Succ(last),natLeStep(lo)(last,natLeOfSucc(lo)(last,nontrivial)),bounded)"
    decrease_error = re.compile(
        r"recursive call to '(sortengine\.quicksort\$overload[0-9a-f]{64})' needs evidence that its actual measure decreases"
    )
    try:
        for side, call in calls.items():
            assert original.count(call) == 1
            changed = original.replace(call, same)
            file.write_text(changed)
            line = next(i for i, row in enumerate(changed.splitlines(), 1) if same in row)
            data = check_case(compiler, f"nonshrinking {side} recursive interval",
                              ["--project", root, *publication_inputs(libraries, include_jvm=False)], 1)
            targets = {match[1] for diagnostic in data["diagnostics"]
                       if (match := decrease_error.fullmatch(diagnostic["message"]))
                       and (span := diagnostic.get("span")) and span["sourcePath"] == str(file) and span["line"] == line}
            if len(targets) != 1 or (identity is not None and identity not in targets):
                raise SystemExit(f"the {side} nondecreasing call did not fail its descent obligation: {data['diagnostics']}")
            identity, = targets
    finally:
        file.write_text(original)


def reject_stale_right_entry(compiler, root, libraries):
    source = (root / "src" / SORT).resolve()
    original = source.read_text()
    rows = original.splitlines(keepends=True)
    index, = (i for i, row in enumerate(rows) if "val rightRun = check { Rearranged(n,middle,after," in row)
    # Keep the valid rightRun for later lemmas so the new assertion reaches heap-proof checking.
    stale = rows[index].replace("val rightRun = check { Rearranged(n,middle,after,", "check { Rearranged(n,divided,after,")
    rows.insert(index + 1, stale)
    try:
        source.write_text("".join(rows))
        report = check_case(compiler, "right recursion claims the heap from before the left call",
                            ["--project", root, *publication_inputs(libraries, include_jvm=False)], 1)
        if not any("prove the heap assertion: cannot establish the required observation of this exit" in diagnostic["message"]
                   and (span := diagnostic.get("span")) and span["sourcePath"] == str(source)
                   and span["line"] <= index + 2 <= span["endLine"] for diagnostic in report["diagnostics"]):
            raise SystemExit(f"expected the right call's postcondition to reject the stale entry: {report['diagnostics']}")
    finally:
        source.write_text(original)


def check_order(compiler, scratch):
    source = "sortorder/PartitionOrder.lymx"
    files = source_set((SWAP_PROVIDER[0], source))
    project = scratch / "order"
    source_project(project, files)
    report = check_case(compiler, "arbitrary scan exchanges and recursive interval composition", ["--project", project])
    if report["trustSummary"]["entries"]:
        raise SystemExit(f"partition order introduced trusted assumptions: {report['trustSummary']}")
    fixture = project / "src" / source
    original = fixture.read_text()
    for name, old, new, theorem in (
        ("wrong accepted side", "accepted: natLe(xs.getIndexed(r),pivot)", "accepted: natLe(pivot,xs.getIndexed(r))", "scanAccept"),
        ("wrong final pivot capture", "held: xs.getIndexed(last) == pivot", "held: xs.getIndexed(w) == pivot", "finishPartition"),
        ("discarded right frame", "rightRun: Rearranged(n,middle,after,Succ(p.value.toNat),hi)",
         "rightRun: Rearranged(n,middle,middle,Succ(p.value.toNat),hi)", "joinAfterCalls"),
    ):
        assert original.count(old) == 1
        fixture.write_text(original.replace(old, new))
        data = check_case(compiler, name, ["--project", project], 1)
        rows = original.splitlines()
        header = next(i for i, row in enumerate(rows) if row.startswith(f"public theorem {theorem}<"))
        proof_start = next(i + 1 for i in range(header, len(rows)) if "by proof {" in rows[i])
        proof_end = rows.index("}", proof_start) + 1
        if not any((span := d.get("span")) and span["sourcePath"] == str(fixture)
                   and span["line"] <= proof_end and span["endLine"] >= proof_start
                   for d in data["diagnostics"]):
            raise SystemExit(f"expected a rejection of {theorem}'s proof: {data['diagnostics']}")

    case = scratch / "wrong-pivot"
    source_project(case, source_set((*PARTITION_PROVIDER, ASSEMBLY, SORT)))
    source = case / "src" / SORT
    rows = source.read_text().splitlines(keepends=True)
    index, = (i for i, row in enumerate(rows) if "check { Rearranged(n,initial,after," in row)
    rows.insert(index, "                    check { after.getIndexed(split.index) == Nat.Succ(pivotBefore) }\n")
    source.write_text("".join(rows))
    report = check_case(compiler, "reject a changed frozen pivot after recursion", ["--project", case], 1)
    if not any("prove the heap assertion" in d["message"] and (span := d.get("span"))
               and span["sourcePath"] == str(source) and span["line"] <= index + 1 <= span["endLine"]
               for d in report["diagnostics"]):
        raise SystemExit(f"expected a failed proof of the changed pivot: {report['diagnostics']}")


def published_method(implementation, symbol):
    with zipfile.ZipFile(implementation) as jar:
        receipt = dict(line.split("=", 1) for line in jar.read("META-INF/lym/jvm-library.properties").decode().splitlines())
    exports = [key.removesuffix(".symbol") for key, value in receipt.items()
               if re.fullmatch(r"export\.\d+\.symbol", key)
               and re.fullmatch(re.escape(symbol) + r"\$overload[0-9a-f]{64}", value)]
    if len(exports) != 1:
        raise SystemExit(f"expected one checked JVM implementation for {symbol} in {implementation}")
    export = exports[0]
    return receipt[export + ".symbol"], receipt[export + ".owner"], receipt[export + ".method"]


def require_published_call(code, implementation, symbol):
    _, owner, method = published_method(implementation, symbol)
    call = owner.replace(".", "/") + "." + method + ":"
    if not any("invokestatic" in line and "// Method " + call in line for line in code.splitlines()):
        raise SystemExit(f"missing physical call to the published {symbol} entry {call}")
    return owner


def implementation_classes(implementation, owner):
    owner_path = owner.replace(".", "/")
    with zipfile.ZipFile(implementation) as jar:
        classes = [name for name in jar.namelist() if name.endswith(".class") and
                   (name == owner_path + ".class" or name.startswith(owner_path + "$"))]
        if owner_path + ".class" not in classes:
            raise SystemExit(f"missing published class {owner} in {implementation}")
        return classes, b"".join(jar.read(name) for name in classes)


def check_sort_bytecode(implementation, partition):
    identity, sort_owner, sort_method = published_method(implementation, "sortengine.quicksort")
    classes, compiled = implementation_classes(implementation, sort_owner)
    if sort_method.encode() not in compiled:
        raise SystemExit(f"missing implementation for the published sort entry {sort_owner}.{sort_method}")
    for logical in (b"CompletionPost", b"$completionPoint$", b"pivotBefore", b"leftBefore", b"rightBefore", b"snapshot",
                    b"getSlots", b"copyOf", b"multiplicity", b"Rearranged", b"SortedBetween", b"PartitionOrder",
                    b"sortbag", b"sortorder", b"java/util/List", b"java/util/ArrayList"):
        if logical in compiled:
            raise SystemExit(f"sort executes erased data or proof code: {logical!r}")
    names = [name.removesuffix(".class").replace("/", ".") for name in classes]
    code = run_timed("inspect sort's linked partition call and proof erasure",
                     ["javap", "-c", "-p", "-classpath", implementation, *names])
    require_published_call(code, partition, "partitionloop.partition")
    return identity


def jvm_launcher(compiler, runtime):
    if runtime is not None:
        return runtime.resolve(strict=True)
    for candidate in (compiler.with_name("lym"), compiler.parent.parent.parent / "lym/bin/lym",
                      REPOSITORY / "src/runtime-jvm/build/install/lym/bin/lym"):
        if candidate.is_file():
            return candidate
    installed = shutil.which("lym")
    if installed is None:
        raise SystemExit("JVM acceptance needs the matching lym launcher; supply --lym PATH")
    return Path(installed)


def check_partition_erasure(implementation, swap=None):
    _, owner, _ = published_method(implementation, "partitionloop.partition")
    classes, compiled = implementation_classes(implementation, owner)
    for logical in (b"CompletionPost", b"$completionPoint$", b"scanFilter", b"listAppend", b"partitionhistory",
                    b"sortbag", b"partitionmath", b"PartitionOrder", b"Rearranged", b"snapshot",
                    b"java/util/List", b"java/util/ArrayList"):
        if logical in compiled:
            raise SystemExit(f"partition retains erased proof or snapshot code: {logical!r}")
    names = [name.removesuffix(".class").replace("/", ".") for name in classes]
    code = run_timed("inspect partition array operations and proof erasure",
                     ["javap", "-c", "-p", "-classpath", implementation, *names])
    if not re.search(r"\d+: aaload\b", code):
        raise SystemExit("partition does not retain native array reads")
    if swap is not None:
        swap_owner = require_published_call(code, swap, "swap.swap")
        swap_code = run_timed("inspect the linked swap's native writes", ["javap", "-c", "-p", "-classpath", swap, swap_owner])
        if len(re.findall(r"\d+: aastore\b", swap_code)) < 2:
            raise SystemExit("published swap does not retain both native array writes")
    elif not re.search(r"\d+: aastore\b", code):
        raise SystemExit("partition does not retain native array writes")
    instructions = [row for row in code.splitlines() if re.match(r"\s*\d+: ", row)]
    for index, row in enumerate(instructions):
        if "java/util/Arrays.copyOf:" in row:
            previous = " ".join(instructions[max(0, index - 12):index])
            following = " ".join(instructions[index + 1:index + 8])
            if ".getOwnsSlots:" not in previous or ".replaceSlots:" not in following:
                raise SystemExit(f"partition takes an executable snapshot: {row.strip()}")


@dataclass(frozen=True)
class JvmPublication:
    interface: Path
    jar: Path
    interface_digest: str
    jar_digest: str


def publication_inputs(libraries, *, include_jvm=True):
    args = []
    for library in libraries:
        args.extend(("--library", library.interface, library.interface_digest))
        if include_jvm:
            args.extend(("--jvm-library", library.jar, library.jar_digest))
    return args


def publish_jvm_provider(compiler, root, files, entry, libraries=()):
    provider = root / "provider"
    source_project(provider, source_set(files))
    name = entry.rsplit(".", 1)[-1]
    interface, jar = root / (name + ".lymi"), root / (name + ".jar")
    report = json.loads(run_timed(f"cold-check and publish {entry}",
                                 [compiler, "publish-jvm", "--cold", "--timings", "--json", "--project", provider,
                                  "--main", entry, "--interface", interface, "--jar", jar, *publication_inputs(libraries)]))
    if report["stage"] != "publish-jvm" or not report["passed"] or report["trustSummary"]["entries"]:
        raise SystemExit(f"unexpected {entry} publication report: {report}")
    disconnected = root / "disconnected-provider"
    provider.rename(disconnected)
    return JvmPublication(interface, jar, report["interfaceSha256"], report["sha256"]), disconnected


def check_sorting_publication(compiler, scratch, runtime):
    root = scratch / "sorting-publication"
    swap, _ = publish_jvm_provider(compiler, root / "swap", SWAP_PROVIDER, "swap.swap")
    partition_sources = tuple(name for name in PARTITION_PROVIDER if name not in SWAP_PROVIDER)
    partition, partition_project = publish_jvm_provider(
        compiler, root / "partition", partition_sources, "partitionloop.partition", (swap,))
    sort, disconnected = publish_jvm_provider(compiler, root / "sort", (ASSEMBLY, SORT), "sortengine.quicksort", (swap, partition))

    client = "sortclient/Use.lym"
    consumer = root / "consumer"
    source_project(consumer, {client: EXAMPLES / client})
    sources = consumer / "src"
    application = root / "client.jar"
    run_timed("cold-compile and link the sort client from published libraries",
              [compiler, "--cold", "--timings", "--source-root", sources, "--main", "sortclient.main", "--jar", application,
               *publication_inputs((swap, partition, sort)), sources / client])
    actual = run_timed("execute the published quicksort on the client's aliased arrays", [runtime, application])
    expected = [
        [2, 9, 0, 2, 3, 3, 8],  # explicit partition and its returned pivot
        [9, 5, 4, 3, 2, 1, 8],  # empty interval
        [9, 5, 4, 3, 2, 1, 8],  # singleton interval
        [9, 1, 2, 3, 4, 5, 8],  # ascending
        [9, 1, 2, 3, 4, 5, 8],  # descending
        [9, 2, 2, 2, 2, 2, 8],  # all equal
        [9, 0, 0, 2, 3, 3, 8],  # zeros and duplicates
        [9, 1, 2, 3, 4, 5, 8],  # both recursive intervals must change
    ]
    if actual.strip().removeprefix("result: ").replace(" ", "") != json.dumps(expected, separators=(",", ":")):
        raise SystemExit(f"sort client expected {expected}, got {actual.strip()!r}")
    check_partition_erasure(partition.jar, swap.jar)
    identity = check_sort_bytecode(sort.jar, partition.jar)
    reject_same_range(compiler, disconnected, (swap, partition), identity)
    reject_stale_right_entry(compiler, disconnected, (swap, partition))
    check_partition_back_edge(compiler, partition_project, (swap,))


def check_partition_loop(compiler, scratch, runtime):
    root = scratch / "partition-loop"
    publication, disconnected = publish_jvm_provider(compiler, root, PARTITION_PROVIDER, "partitionloop.partition")
    check_partition_erasure(publication.jar)

    client = "loopclient/Call.lym"
    consumer = root / "consumer"
    source_project(consumer, {client: FIXTURES / "client" / client})
    sources = consumer / "src"
    application = root / "client.jar"
    run_timed("compile and link the partition client from the published library",
              [compiler, "--timings", "--source-root", sources, "--main", "loopclient.main", "--jar", application,
               *publication_inputs((publication,)), sources / client])
    actual = run_timed("execute partition and singleton partition on the same array", [runtime, application])
    expected = "[3,1,9,3,0,3,5,8]"
    if actual.strip().removeprefix("result: ").replace(" ", "") != expected:
        raise SystemExit(f"partition client expected {expected}, got {actual.strip()!r}")

    check_partition_back_edge(compiler, disconnected)


def check_partition_back_edge(compiler, project, libraries=()):
    source = (project / "src" / PARTITION).resolve()
    original = source.read_text()
    skip = original.find("val skip = check")
    edges = [match for match in re.finditer(r"(?m)^([ \t]*)r = Nat\.Succ\(r\)(?=\n\1continue[ \t]*$)", original)
             if match.start() > skip >= 0]
    if len(edges) != 1:
        raise SystemExit("could not find the single scan advance on the rejected-item branch")
    edge = edges[0]
    assignment = original.count("\n", 0, edge.start()) + 1
    source.write_text(original[:edge.start()] + edge[1] + "r = r" + original[edge.end():])
    try:
        bad = check_case(compiler, "reject a nondecreasing partition back edge",
                         ["--project", project, *publication_inputs(libraries, include_jvm=False)], 1)
    finally:
        source.write_text(original)
    if not any(diagnostic["message"] == "loop back edge needs evidence that its actual state decreases"
               and (span := diagnostic.get("span")) and span["sourcePath"] == str(source)
               and span["line"] in (assignment, assignment + 1) for diagnostic in bad["diagnostics"]):
        raise SystemExit(f"expected the actual partition back edge's decrease diagnostic: {bad['diagnostics']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lymc", type=Path)
    parser.add_argument("--lym", type=Path, help="matching JVM launcher for acceptance checks")
    parser.add_argument("--only", default="sorting-publication",
                        choices=("swap", "ranges", "sorting-publication", "recursive-ranges",
                                 "decrease", "partition-loop", "order"),
                        help="select a single check (default: %(default)s)")
    options = parser.parse_args()
    compiler = options.lymc.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="lym-quicksort-") as directory:
        root = Path(directory).resolve()
        if options.only == "order":
            check_order(compiler, root)
        elif options.only == "swap":
            check_swap(compiler, root)
        elif options.only == "ranges":
            check_ranges(compiler, root, jvm_launcher(compiler, options.lym))
        elif options.only == "recursive-ranges":
            check_recursive_ranges(compiler, root)
        elif options.only == "sorting-publication":
            check_sorting_publication(compiler, root, jvm_launcher(compiler, options.lym))
        elif options.only == "decrease":
            check_decrease(compiler, root)
        elif options.only == "partition-loop":
            check_partition_loop(compiler, root, jvm_launcher(compiler, options.lym))


if __name__ == "__main__":
    main()
