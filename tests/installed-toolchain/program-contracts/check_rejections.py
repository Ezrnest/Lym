"""Recheck one deliberate source change per fresh project using the published customer's inputs."""

import json
import os
import re
from pathlib import Path

from cold_check import source_project, timed_process


TRANSACTION_REJECTIONS = {
    "undo-thrown-debit": ("#ensures throws { (src.balance == minus(old(src.balance),amount))", "#ensures throws { (src.balance == old(src.balance))"),
    "forged-transfer-error": ("if (fail) { throw issue }", "if (fail) { throw other }",
        ("fail: Bool, issue: RuntimeException): Unit", "fail: Bool, issue: RuntimeException, other: RuntimeException): Unit")),
    "stale-admission": ("            return reserve(src", "            src.balance = 0\n            return reserve(src",
        ("#modifies {book.attempts}", "#modifies {book.attempts,src.balance}")),
    "dropped-rollback": ("restore(src,saved)", "unit"),
    "transient-write": ("src.balance = minus(src.balance,amount)",
        "val prior = src.reserve; src.reserve = Nat.Succ(prior); src.reserve = prior; src.balance = minus(src.balance,amount)",
        ("#reads {src.balance,dst.balance} #modifies {src.balance,dst.balance}\n    #ensures { fail",
         "#reads {src.balance,dst.balance,src.reserve} #modifies {src.balance,dst.balance}\n    #ensures { fail")),
    "unpermitted-write-before-throw": ("if (fail) { throw issue }", "if (fail) { dst.reserve = 1; throw issue }"),
    "rollback-from-ghost": ("restore(src,saved)", "restore(src,entryBalance)"),
    "aliased-transfers": ("    #requires static { apart : sameRef(src,dst) == false }\n", ""),
}

CONTAINER_REJECTIONS = (
    ("put", "containerlib/Container.lym",
     "#reads {} #modifies { box.value }\n    #ensures { box.value == next } { box.value = next }",
     "#reads { box.value } #modifies { box.value }\n    #ensures { box.value == next } { box.value = box.value }"),
    ("dictionary", "containerclient/Main.lym", "public fun run()",
     """public theorem foreignLaw<A: Type>(selected: Canonical<A>, other: Canonical<A>, x: A):
    selected.canonical(selected.canonical(x)) == selected.canonical(x) by proof { @exact(other.stable(x)) }

public fun run()"""),
    ("element-type", "containerclient/ModelAccess.lym", "right: Box<B>,x: A): A #total", "right: Box<B>,x: A): B #total"),
    ("stale-admit", "containerclient/ModelAccess.lym", "    box.value = expected",
     "    admit<A>(box,expected)\n    box.value = expected"),
    ("retarget", "containerclient/ModelAccess.lym", "return admit<Box<A>>(root,replacement)", "return admit<Box<A>>(root,old)"),
)

BOUND_SLOT_REJECTIONS = (
    ("wider-write", "#nothrow #reads {this} #modifies {this}", "#nothrow #reads {this} #modifies {this.current}",
     "Marked", "cannot widen the declared modifies range", "override fun store"),
    ("changed-exception", "override fun store(next: Nat): Stored<Nat,next> #terminating #nothrow",
     "override fun store(next: Nat): Stored<Nat,next> #terminating #throws Exception", "store",
     "exception carrier", "#throws Exception"),
    ("missing-termination", "override fun store(next: Nat): Stored<Nat,next> #terminating #nothrow",
     "override fun store(next: Nat): Stored<Nat,next> #nothrow", "Marked",
     "must preserve the declared termination guarantee", "override fun store"),
    ("stronger-precondition", "#requires static { next == next }", "#requires static { next == Nat.Zero }",
     "Journal", "implementation requires", "next == Nat.Zero"),
    ("wrong-static-argument", "val got = view.submit(accepted)", "val got = view.submit(Nat.Zero)",
     "admitted", "missing static evidence for precondition", "view.submit(Nat.Zero)"),
    ("wrong-result", "#ensures {result.value == next} by proof { @exact(result.same) } {\n        this.updates",
     "#ensures {result.value == Nat.Zero} by proof { @exact(result.same) } {\n        this.updates",
     "Journal", "type mismatch", "result.value == Nat.Zero"),
)


def apply_edits(name, source, edits):
    for old, new in edits:
        if source.count(old) != 1:
            raise SystemExit(f"{name}: expected one occurrence of {old!r}")
        source = source.replace(old, new)
    return source


def cases(family):
    if family == "transactions":
        where = {
            "undo-thrown-debit": ("transfer", "#ensures", "#ensures throws"),
            "forged-transfer-error": ("transfer", "#ensures", "#ensures throws"),
            "stale-admission": ("admit", "#ensures", "#ensures { src.balance"),
            "dropped-rollback": ("transferOrRollback", "#ensures", "#ensures { src.balance"),
            "transient-write": ("transfer", "#reads/#modifies", "fun transfer("),
            "unpermitted-write-before-throw": ("transfer", "#reads/#modifies", "fun transfer("),
            "rollback-from-ghost": ("transferOrRollback", "ghost binding", "restore(src,entryBalance)"),
            "aliased-transfers": ("transfer", "#ensures", "#ensures"),
        }
        for name, (old, new, *remaining) in TRANSACTION_REJECTIONS.items():
            yield name, "transactions/Transactions.lym", [(old, new), *remaining], where[name]
    elif family == "replacement":
        yield "wrong-final-store", "use/Main.lym", [
            ("#ensures throws { Image<A>(w.store.n,w.store.data.snapshot()) == Image<A>(finalStore.n,old(finalStore.data.snapshot())) }",
             "#ensures throws { Image<A>(w.store.n,w.store.data.snapshot()) == Image<A>(candidate.n,old(candidate.data.snapshot())) }")
        ], ("relay", "#ensures", "#ensures throws")
        yield "no-store-write", "use/Main.lym", [("#modifies {w.store}", "#modifies {}")], (
            "relay", "callee #modifies is not contained in the caller's entry #modifies range", "cleanup<A>(")
    elif family == "once":
        yield "lost-write-on-throw", "consumer/Once.lym", [
            ("(error == issue) ∧ (c.calls == Nat.Succ(old(c.calls)))", "(error == issue) ∧ (c.calls == old(c.calls))")
        ], ("call", "#ensures", "#ensures throws")
        yield "wrong-callback-input", "consumer/Once.lym", [("once(c,issue,stop,", "once(c,issue,false,")], (
            "call", "#ensures", "#ensures")
    elif family == "containers":
        where = {
            "put": ("put", "#ensures", ""),
            "dictionary": ("foreignLaw", "type mismatch", "other.stable"),
            "element-type": ("keep", "type mismatch", ""),
            "stale-admit": ("publish", "'coherent'", "admit<A>"),
            "retarget": ("retarget", "'coherent'", "admit<Box<A>>"),
        }
        for name, path, old, new in CONTAINER_REJECTIONS:
            yield name, path, [(old, new)], where[name]
    elif family == "ring":
        reverse = "    y.prev = Option.some<Node>(z)"
        incoming = "val z = splice(x,y,value)"
        observer = ("public fun observeCompleteLink(neighbor: Node, joined: Option<Node>): Unit #total\n"
                    "    #requires static { linked : neighbor.prev == joined } { return unit }\n\n")
        aliased = ("public fun invalid(x: Node): Node #nothrow #reads {} #modifies {x.next} {\n"
                   "    x.next = Option.some<Node>(x)\n    val alias = x\n    return splice(x,alias,7)\n}\n\n")
        for name, edits, where in (
            ("missing-reverse", [(reverse + "\n", "")], ("splice", "#ensures", "")),
            ("incorrect-receiver", [(reverse, "    x.prev = Option.some<Node>(z)")], ("splice", "#ensures", "y.prev")),
            ("wrong-payload", [("val z = Node(value,", "val z = Node(0,"),
                               ("    check { newValue == value } by proof { @exact(refl) }\n", "")], ("splice", "#ensures", "")),
            ("wrong-neighbor", [(incoming, "val z = splice(x,x,value)")], ("insertAfter", "precondition 'apart'", "splice(x,x,")),
            ("stale-neighbor", [(incoming, "x.next = Option.none<Node>\n            " + incoming)],
             ("insertAfter", "precondition 'adjacent'", "splice(x,y,")),
            ("aliased-nodes", [("public fun newNode", aliased + "public fun newNode")],
             ("invalid", "precondition 'apart'", "return splice(x,alias,7)")),
            ("early-reentry", [("public fun splice", observer + "public fun splice"),
                               (reverse, "    observeCompleteLink(y,Option.some<Node>(z))\n" + reverse)],
             ("splice", "no current observation of 'prev'", "observeCompleteLink(y,")),
            ("global-reverse", [(reverse + "\n", ""), ("    #ensures { y.prev == Option.some<Node>(result) } {", "    {")],
             ("afterRead", "type mismatch", "")),
            ("dangling-next", [("    first.next = Option.some<Node>(second)\n", "")], ("pairCases", "type mismatch", "")),
        ):
            yield name, "rings/Nodes.lym", edits, where
    elif family == "universe-factory":
        yield "lowered-reply", "higherclient/Client.lym", [("make<Higher>", "make.{0}<Higher>")], (
            "compare", "type mismatch: inferred Sort 2, expected Sort 1", "make.{0}<Higher>")
    elif family == "ranked-reply":
        yield "wrong-request", "rankclient/Client.lym", [("result.reply.request == n", "result.reply.request == Nat.Succ(n)")], (
            "receive", "type mismatch", "")
    elif family == "dependent-generator":
        yield "wrong-length", "generatorclient/Client.lym", [("generate<A>(seed,n)", "generate<A>(seed,Nat.Succ(n))")], (
            "forward", "type mismatch", "generate<A>")
    elif family == "proof-package":
        yield "other-worker", "thirdparty/Use.lymx", [
            ("IssuedRowsSurvive(recordEntry(first,n))", "IssuedRowsSurvive(clearEntry(first,n))")
        ], ("sameEntryAndGrowth", "type mismatch", "")
    elif family == "bound-slot":
        for name, old, new, owner, diagnostic, fragment in BOUND_SLOT_REJECTIONS:
            yield name, "virtualcontainer/BoundSlot.lym", [(old, new)], (owner, diagnostic, fragment)
        for name, grant in [("wrong-receiver", "other"), ("one-field", "view.latest")]:
            yield name, "scoped/Client.lym", [("#modifies {view}", f"#modifies {{{grant}}}")], (
                "relay", "cannot prove callee #modifies is contained", "")


def require_source_rejection(name, file, where, report):
    owner, diagnostic, fragment = where
    declarations = re.compile(r"^\s*(?:(?:public|private|internal|ghost|open|override|inductive)\s+)*"
                              r"(?:fun|theorem|class)\s+(?:<[^\n]*?>\s*)?(\w+)")
    lines = file.read_text().splitlines()
    for error in report["diagnostics"]:
        span = error.get("span") or {}
        if (report["passed"] or error["severity"] != "error" or Path(span.get("sourcePath", "")).resolve() != file or
                diagnostic not in error["message"]):
            continue
        line = span["line"]
        declaration = next((match[1] for text in reversed(lines[:line]) if (match := declarations.match(text))), None)
        if declaration == owner and fragment in "\n".join(lines[line - 1:span.get("endLine", line)]):
            return
    raise SystemExit(f"{name}: expected {owner} at {fragment!r}, got {report['diagnostics']}")


def check_rejections(compiler, directory, family, provider, client, library):
    client_paths = {Path(path) for path in client}
    for name, path, edits, where in cases(family):
        project = directory / "rejected" / name
        is_customer = Path(path) in client_paths
        source_project(project, client if is_customer else provider)
        file = project / "src" / path
        file.write_text(apply_edits(name, file.read_text(), edits))
        args = [compiler, "check", "--cold", "--json", "--project", project]
        if is_customer:
            args.extend(library)
        home = project / "home"
        home.mkdir()
        env = os.environ.copy()
        env["JAVA_OPTS"] = f'{env.get("JAVA_OPTS", "")} -Xmx512m -Duser.home="{home}"'
        output = timed_process(f"{family} reject {name}", list(map(str, args)), env=env)
        (project / "check.log").write_text(output.stdout + output.stderr)
        if output.returncode != 1:
            raise SystemExit(f"{name}: expected a checked source rejection, got exit {output.returncode}")
        require_source_rejection(name, file, where, json.loads(output.stdout))
