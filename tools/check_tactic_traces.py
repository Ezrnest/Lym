"""Observe installed tactic executions independently of the final proof dependency audit."""

import json
from contextlib import contextmanager
from pathlib import Path

from check_installed_toolchain import check_rejections, run


@contextmanager
def only_theorem(client, name):
    """Keep the original temporary path and package identity across budget changes."""
    original = client.read_text()
    header = original.split("public theorem")[0]
    body = original.split(f"public theorem {name}", 1)[1].split("public theorem")[0]
    try:
        client.write_text(header + f"public theorem {name}" + body)
        yield
    finally:
        client.write_text(original)


def replay_pair(checker, inputs, issuer, environment):
    elapsed = {}

    def inspect(stage, *options):
        lines, elapsed[stage] = run(checker, [
            "check", "--json", "--tactic-trace", *options, *inputs,
        ], issuer, environment)
        checked = json.loads("\n".join(lines))
        if not checked["passed"] or "dependencyReads" in checked:
            raise RuntimeError(f"unexpected diagnostic observations for {stage}")
        traces = checked["tacticTrace"]
        for trace in traces:
            trace["span"].pop("sourcePath")
        return traces

    traces = inspect("first")
    if traces != inspect("repeat"):
        raise RuntimeError("repeated search changed the branch order, goals or cost")
    return traces, elapsed


def check_search(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 5 or not all(t["result"] == "closed" for t in traces):
        raise RuntimeError(f"unexpected source tactic invocations: {traces}")
    selected = [event for t in traces for event in t["events"] if event["operation"] == "matchRules"]
    zero, one = "zero.atZero", "one.atOne"
    if [m["rules"] for m in selected] != [[zero], [zero, one], [one, zero], [zero, one], ["zero.reflexive"]]:
        raise RuntimeError(f"wrong rule selection or order: {selected}")
    if [g["name"] for g in selected[0]["groups"]] != ["zero.initial"]:
        raise RuntimeError("disabled group entered the search")
    retry = traces[3]["events"]
    if [e["operation"] for e in retry] != ["matchRules", "apply", "assumption", "rollback", "apply", "assumption"]:
        raise RuntimeError(f"unexpected witness search: {retry}")
    if ([e["rules"] for e in retry if e["operation"] == "apply"] != [[zero], [one]]
            or retry[1]["target"] != retry[4]["target"] or retry[2]["target"] == retry[5]["target"]):
        raise RuntimeError(f"unexpected branch targets: {retry}")
    record("search", searchSeconds=elapsed, tacticTrace=traces)


def check_dependent(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 2 or not all(t["tactic"] == "tryPairs" and t["result"] == "closed" for t in traces):
        raise RuntimeError(f"unexpected witness plan invocations: {traces}")
    for trace, retry in zip(traces, [True, False]):
        events = trace["events"]
        attempt = ["exact", "exact", "assumption"]
        expected = ["matchRules", "apply", *attempt] + (["rollback", *attempt] if retry else [])
        if ([e["operation"] for e in events] != expected
                or [e["rules"] for e in events[:2]] != [["dependent.choose"]] * 2
                or [e["goalCount"] for e in events if e["operation"] in attempt] != [3, 2, 1] * (1 + retry)):
            raise RuntimeError(f"unexpected dependent rule application: {events}")
        if retry and (events[2]["target"] != events[6]["target"] or events[3]["target"] == events[7]["target"]
                      or events[4]["target"] == events[8]["target"]):
            raise RuntimeError(f"dependent goals did not follow the new witnesses: {events}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("premature", "    @exact(a)", "    @onGoal(2) { @exact(b) }", ["depends on an earlier unresolved premise"]),
        ("wrongBox", "    @exact(a)", "    @exact(Nat.Succ(a))", ["type mismatch"]),
        ("wrongEvidence", "h: lookup(a, b) == value", "h: value == lookup(a, b)", ["type mismatch"]),
        ("stale", "a, b, c, d)", "a, b, c, b)", ["neither pair"]),
        ("backwards", "h: lookup(c, d) == value", "h: value == lookup(c, d)", ["neither pair"]),
    ])
    record("witnesses", searchSeconds=elapsed, tacticTrace=traces)


def check_inferred(checker, inputs, issuer, environment, record, case, theorem, rejections):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 2 or not all(t["tactic"] == "chooseOnly" and t["result"] == "closed" for t in traces):
        raise RuntimeError(f"unexpected {case} invocations: {traces}")
    for trace in traces:
        events = trace["events"]
        if ([e["operation"] for e in events] != ["matchRules", "apply", "assumption"]
                or [e["rules"] for e in events[:2]] != [[theorem]] * 2
                or events[2]["goalCount"] != 1):
            raise RuntimeError(f"unexpected obligations for {case}: {events}")
    check_rejections(checker, inputs, issuer, environment, elapsed, rejections)
    record(case, searchSeconds=elapsed, tacticTrace=traces)


def check_repeated(checker, inputs, issuer, environment, record):
    check_inferred(checker, inputs, issuer, environment, record, "repeated", "verified.certify", [
        ("notSuccessor", "@apply(certify)", "@apply(following)", ["does not match"]),
        ("differentBody", "lookup(i, j) == value", "value == lookup(i, j)", ["does not match"]),
        ("wrongProof", "h: lookup(a, b) == value", "h: value == lookup(a, b)", ["type mismatch"]),
        ("differentType", "lookup(i, j) == Nat", "lookup(i, j) == Bool", ["expected one rule"]),
        ("wrongTypeProof", "h: lookup(a, b) == Nat", "h: lookup(a, b) == Bool", ["missing evidence"]),
    ])


def check_images(checker, inputs, issuer, environment, record):
    check_inferred(checker, inputs, issuer, environment, record, "images", "stages.image", [
        ("notSuccessor", "@apply(image)", "@apply(afterZero)", ["does not match"]),
        ("inconsistentImage", "two(label(i, v), label(i, v))", "two(label(i, v), label(a, v))",
         ["does not match"]),
        ("inconsistentPair", "score(two(j, j))", "score(two(j, label(a, v)))", ["does not match"]),
        ("wrongGoal", "k: List<Pair<Nat, Type>> -> score(k) == goal",
         "k: List<Pair<Nat, Type>> -> score(k) == Nat.Succ(goal)", ["expected one rule"]),
        ("otherProof", "h: score(two(label(a, v), label(a, v))) == goal",
         "h: score(two(label(a, v), label(a, v))) == Nat.Succ(goal)", ["type mismatch"]),
    ])


def check_schedule(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 13 or not all(t["result"] == "closed" for t in traces):
        raise RuntimeError(f"unexpected scheduling attempts: {traces}")
    a, b = "zero.atZero", "one.atOne"
    expected = [[a], [a, b], [a, b, a], [a, b, a, b], [a, b, a, b, a], [a, b, a, b, a]]
    expected.extend([[a, b], [a, b], [a, b], [a], [a, b], [a, b] * 4 + [a], [a, b]])
    for trace, rules in zip(traces, expected):
        if [r for e in trace["events"] if e["operation"] == "apply" for r in e["rules"]] != rules:
            raise RuntimeError(f"unexpected candidate order: {trace}")
    for trace, size in zip(traces[4:6], (5, 1)):
        actions = [e["operation"] for e in trace["events"]]
        if actions.count("matchRules") != size or actions.count("intro") != 4 * size:
            raise RuntimeError(f"wrong prefix replay count: {actions}")
    for index, switches in [(6, 2), (7, 3), (8, 4), (12, 8)]:
        trace = traces[index]
        saved = {}
        restores = []
        for event in trace["events"]:
            key = event["savedBranch"]
            if event["operation"] == "save":
                saved[key] = event["target"]
            if event["operation"] == "restore":
                if saved.pop(key) != event["target"]:
                    raise RuntimeError(f"branch {key} resumed with another goal")
                restores.append(event["target"])
        if len(restores) != switches or trace["peakSavedBranches"] != 2:
            raise RuntimeError(f"unexpected branch usage: {trace}")
        for i, premise in enumerate(restores[1:]):
            if f"Nat({i % 2})" not in premise:
                raise RuntimeError(f"wrong witness on resume: {premise}")

    # Use one temporary source identity and a populated client cache for both budget decisions.
    for name, succeeds in [("longReplay", False), ("longSaved", True)]:
        with only_theorem(Path(inputs[-1]), name):
            _, elapsed[name] = run(checker, ["check", *inputs], issuer, environment)
            _, elapsed[name + "Limited"] = run(checker, [
                "check", "--tactic-budget", "65536,4096,100", *inputs,
            ], issuer, environment, rejection=None if succeeds else ["execution budget exhausted", "@atFork", "at goal"])
    record("schedule", searchSeconds=elapsed, tacticTrace=traces, executionLimit=100)


def check_retry(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 4 or any(t["result"] != "closed" or t["peakSavedBranches"] != 2 for t in traces):
        raise RuntimeError(f"unclosed search or retained snapshots: {traces}")
    baseline = traces[0]
    for phase, trace in zip(("generation", "output", "execution"), traces[1:]):
        events = trace["events"]
        exhausted = [e for e in events if e["operation"].endswith("Exhausted")]
        if [e["operation"] for e in exhausted] != [phase + "Exhausted"]:
            raise RuntimeError(f"wrong child failure for {phase}: {events}")
        at = events.index(exhausted[0])
        before, after = events[:at], events[at + 1:]
        if not any(e["operation"] == "restore" for e in before):
            raise RuntimeError(f"{phase} exhausted before switching branches")
        if ([dict(e, savedBranch=None) for e in after] != [dict(e, savedBranch=None) for e in baseline["events"]]
                or any(trace[key] <= baseline[key] for key in ("generation", "output", "execution"))):
            raise RuntimeError(f"retry lost the original goal or refunded costs: {events}")

    spent = traces[-1]["execution"]
    branch = next(e["savedBranch"] for e in reversed(traces[-1]["events"]) if e["operation"] == "restore")
    with only_theorem(Path(inputs[-1]), "limitExecution"):
        _, elapsed["exact"] = run(checker, [
            "check", "--tactic-budget", f"65536,4096,{spent}", *inputs,
        ], issuer, environment)
        failure, elapsed["below"] = run(checker, [
            "check", "--json", "--tactic-budget", f"65536,4096,{spent - 1}", *inputs,
        ], issuer, environment, rejection=["@retry failed", "execution budget exhausted",
                                          f"in restored branch #{branch}", "Nat(1)"])
        message = json.loads("\n".join(failure))["diagnostics"][0]["message"]
    record("retry", searchSeconds=elapsed, tacticTrace=traces, parentFailure=message)


def check_simplification(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 4 or any(t["result"] != "closed" for t in traces):
        raise RuntimeError(f"unexpected simplification traces: {traces}")
    if [group["name"] for group in traces[0]["events"][0]["groups"]] != ["guard.atFixedPoints"]:
        raise RuntimeError("an unselected simplification group entered the search")
    rewrites = [[r for e in t["events"] if e["operation"] == "rewrite" for r in e["rules"]] for t in traces]
    if rewrites[:3] != [["guard.fixed"], ["guard.fixed"], ["boxes.remove", "guard.fixed"]]:
        raise RuntimeError(f"incorrect simplification order: {rewrites}")
    missing = ["guard.fixed", "no evidence for"]
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("disabled", "@simplify(fixed, unpack, true)", "@simplify(fixed, unpack, false)", missing),
        ("unrelated", "point: f(x) == x", "point: f(x) == f(x)", missing),
    ])
    record("simplification", searchSeconds=elapsed, tacticTrace=traces)


def check_levels(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 4 or any(t["tactic"] != "reverseWith" or t["result"] != "closed" or
                              [e["operation"] for e in t["events"]] != ["exact"] for t in traces):
        raise RuntimeError(f"unexpected universe-aware applications: {traces}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("conditional", "Sort max(v,u)", "Sort imax(v,u)", ["different universe"]),
        ("higher", "swap<Bool>", "swap<Type>", ["different universe"]),
        ("other-head", "related(y, x)", "similar(y, x)", ["different relation declarations"]),
        ("wrong-order", "related(y, x)", "related(x, y)", ["type mismatch"]),
    ])
    record("levels", searchSeconds=elapsed, tacticTrace=traces)


def check_indexed(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 5 or any(t["tactic"] != "byIndex" or t["result"] != "closed" for t in traces):
        raise RuntimeError(f"unexpected indexed tactic traces: {traces}")
    for i, parent in enumerate([None, "lym.core.Nat.Zero", "lym.core.Nat.Succ", None, None]):
        events = [(e["operation"], e["branch"]) for e in traces[i]["events"]]
        expected = [("induct", parent)]
        if i < 4:  # At height zero the fork is impossible.
            expected.append(("exact", "balanced.Tree.fork"))
        if events != expected:
            raise RuntimeError(f"incorrect induction branches: {events}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("swapped", "k, left, first, right, second", "k, left, second, right, first", ["type mismatch"]),
        ("wrong-child", "l, r)) == l", "l, r)) == r", ["type mismatch"]),
        ("wrong-fork", "step(k, l, r)", "step(k, r, l)", ["type mismatch"]),
        ("generalized", "tree, dependentJoin<A>", "tree, join<A>", ["type mismatch"]),
        ("base", "{ @exact(refl) }", "{ @assumption() }", ["base plan did not close"]),
    ])
    record("indexed", searchSeconds=elapsed, tacticTrace=traces)


def check_branches(traces, family, expected):
    if len(traces) != len(expected):
        raise RuntimeError(f"unexpected {family} traces: {traces}")
    for trace, cases in zip(traces, expected):
        events = [(e["operation"], e["branch"]) for e in trace["events"]]
        steps = [("induct", None)] + [("assumption", f"{family}.{case}") for case in cases]
        if trace["tactic"] != "byBranch" or trace["result"] != "closed" or events != steps:
            raise RuntimeError(f"incorrect reachable {family} cases: {events}, expected {steps}")


def check_frames(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    check_branches(traces, "frame.Frame", [["data"], ["end", "data"], ["empty", "end", "data"]])
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("wrongPiece", "x, y) => y", "x, y) => x", ["type mismatch"]),
        ("wrongIndex", "pieceIndex<A, j>(y)", "pieceIndex<A, i>(x)", ["type mismatch"]),
        ("unknownHeader", "left: Nat, right: Nat>(p: Frame<A, Stage.active, Header.pair(left, right)>",
         "left: Nat, right: Nat, h: Header<Stage.active>>(p: Frame<A, Stage.active, h>",
         ["missing constructor case 'frame.Frame.end'"]),
    ])
    record("frames", searchSeconds=elapsed, tacticTrace=traces)


def check_transfers(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    both = ["outgoing", "incoming"]
    check_branches(traces, "frame.Transfer", [["incoming"], both, ["stopped", *both], ["queued", "stopped", *both]])
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("wrongPiece", "x, y) => y", "x, y) => x", ["type mismatch"]),
        ("wrongIndex", "pieceIndex<A, j>(y)", "pieceIndex<A, i>(x)", ["type mismatch"]),
        ("wrongDirection", "Direction.receive(left, right)", "Direction.send(left, right)",
         ["missing constructor case 'frame.Transfer.outgoing'"]),
        ("duplicate", "pair(left, right), Direction.receive(left, right)>): Piece<A, right>",
         "pair(left, left), Direction.receive(left, left)>): Piece<A, left>", ["type mismatch"]),
    ])
    record("transfers", searchSeconds=elapsed, tacticTrace=traces)


def check_grid(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    all_cases = ["origin", "vertical", "horizontal", "interior"]
    expected = [["interior"], ["vertical", "interior"], ["origin", "interior"], all_cases, ["interior"]]
    check_branches(traces, "grid.Mark", expected)
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("axes", "readInterior<A, i, j>", "readInterior<A, j, i>", ["type mismatch"]),
        ("coordinate", "i, Succ(j), x", "i, j, x", ["type mismatch"]),
        ("wrong-dependent", "first)): Q(Succ(r), Succ(c), p, first)", "first)): Q(Succ(r), Succ(c), p, second)",
         ["type mismatch"]),
        ("arbitrary", "A: Type u, n: Nat>(p: Mark<A, n, n>", "A: Type u, n: Nat, m: Nat>(p: Mark<A, n, m>",
         ["missing constructor case 'grid.Mark.vertical'"]),
    ])
    record("grid", searchSeconds=elapsed, tacticTrace=traces)


def check_conversation(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if [(t["tactic"], t["result"]) for t in traces] != [("simplifyInduction", "closed"), ("selectCases", "closed")]:
        raise RuntimeError(f"unexpected message proofs: {traces}")
    induction, selection = (t["events"] for t in traces)
    append, reply = "frame.Conversation.append", "frame.Message.reply"
    branches = ["frame.Conversation.empty", append, "frame.Message.pending", "frame.Message.sent", reply]
    if (induction[0]["operation"] != "inductWith"
            or [e["branch"] for e in induction if e["operation"] == "refl"] != branches
            or [e["branch"] for e in induction if e["operation"] == "rewrite"] != [append, append, reply]
            or [(e["operation"], e["branch"]) for e in selection] != [("cases", None), ("refl", reply)]):
        raise RuntimeError(f"incorrect mutual induction or fixed index cases: {traces}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("implicitField", "mapMessage(keep<A>, entry) == entry", "j == j", ["depends on a different constructor field"]),
        ("wrongHypothesis", "@rewrite(incoming)", "@rewrite(earlier)", ["pattern did not match"]),
        ("missingCompanion", "case Message.sent(i, j, x, y) => @exact(refl)", "",
         ["missing constructor case 'frame.Message.sent'"]),
        ("direction", "Direction.receive(left, right)>): Piece", "Direction.send(left, right)>): Piece",
         ["missing constructor case 'frame.Message.sent'"]),
        ("wrongPiece", "y, quoted) => y", "y, quoted) => x", ["type mismatch"]),
        ("length", "with quote => @exact(quote)", "with quote => @exact(refl)", ["type mismatch"]),
        ("tailIndex", "replies<A, k>(prior)", "replies<A, n>(prior)", ["index does not match the smaller field"]),
        ("quotedReply", "Pair(8, 1)", "Pair(8, 0)", ["type mismatch"]),
    ])
    record("conversation", searchSeconds=elapsed, tacticTrace=traces)


def check_shapes(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    trace, = traces
    if trace["tactic"] != "simplifyBoth" or trace["result"] != "closed" or trace["events"][0]["operation"] != "inductWith":
        raise RuntimeError("expected induction over the tree and both child collections")
    closed = [e["branch"] for e in trace["events"] if e["operation"] == "refl"]
    steps = [e["branch"] for e in trace["events"] if e["operation"] == "rewrite"]
    nodes = ["shapes.Tree." + case for case in ("leaf", "optional", "pair", "layers", "indexed", "join")]
    if (closed != [*nodes, "lym.core.List.nil", "lym.core.List.cons", "shapes.Chain.stop", "shapes.Chain.link"]
            or steps != [nodes[-1]] * 2 + ["lym.core.List.cons"] * 2 + ["shapes.Chain.link"] * 2):
        raise RuntimeError(f"unexpected nested induction branches: {closed} and rewrites: {steps}")
    changes = [(case, f"case Tree.{case}({field})", f"case Tree.{case}({field}) with unexpected",
                [f"constructor 'shapes.Tree.{case}' has only 0 induction hypotheses"])
               for case, field in [("optional", "c"), ("pair", "p"), ("layers", "rows"), ("indexed", "n, row")]]
    changes.extend([
        ("wrongSpine", "{ ys: Chain<Tree<A>> -> Eq<Chain<Tree<A>>>(rebuildChain(ys), ys) }",
         "{ ys: List<Tree<A>> -> Eq<List<Tree<A>>>(rebuildList(ys), ys) }", ["invalid companion motive for 'shapes.Chain'"]),
        ("omittedEmpty", "case Chain.stop => @exact(refl)", "", ["missing constructor case 'shapes.Chain.stop'"]),
        ("wrongChild", "children.second", "children.first", ["type mismatch"]),
    ])
    check_rejections(checker, inputs, issuer, environment, elapsed, changes)
    record("shapes", searchSeconds=elapsed, tacticTrace=traces)


def check_grouped(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if sorted(t["tactic"] for t in traces) != [
            "commonGoal", "commonGoal", "paired", "paired", "selectCases", "selectCases", "simplifyInduction"]:
        raise RuntimeError(f"unexpected grouped induction traces: {traces}")
    fixed = []
    selected = []
    for trace in traces:
        events = trace["events"]
        if trace["tactic"] == "selectCases":
            if trace["result"] != "closed" or events[0]["operation"] != "cases":
                raise RuntimeError("expected a complete match on the selected family")
            selected.append([e["branch"] for e in events if e["operation"] == "refl"])
            continue
        if trace["result"] != "closed" or events[0]["operation"] != "inductWith":
            raise RuntimeError("expected a complete multi-motive induction")
        if trace["tactic"] == "paired":
            branches = list(dict.fromkeys(e["branch"] for e in events if e["branch"]))
            if branches != ["paths.Left.zero", "paths.Left.next", "paths.Right.back"]:
                raise RuntimeError(f"incorrect mutual induction order: {branches}")
        elif trace["tactic"] == "commonGoal":
            fixed.append([e["branch"] for e in events if e["operation"] == "assumption"])
        else:
            closed = [e["branch"] for e in events if e["operation"] == "refl"]
            steps = [e["branch"] for e in events if e["operation"] == "rewrite"]
            if (closed != ["trees.Tree.node", "lym.core.List.nil", "lym.core.List.cons"]
                    or steps != ["trees.Tree.node", "lym.core.List.cons", "lym.core.List.cons"]):
                raise RuntimeError(f"incorrect nested induction branches: {events}")
    if fixed != [["paths.Left.zero", "paths.Right.back"], ["paths.Left.zero", "paths.Left.next"]]:
        raise RuntimeError(f"incorrect fixed indices in mutual induction: {fixed}")
    if selected != [["paths.Left.zero", "paths.Left.next"], ["paths.Left.zero"]]:
        raise RuntimeError(f"incorrect ordinary cases in mutual block: {selected}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("wrongRight", "@paired(start, R", "@paired(start, L", ["invalid companion motive for 'paths.Right'"]),
        ("wrongLeft", "@paired(start, L", "@paired(start, R", ["invalid companion motive for 'paths.Left'"]),
        ("dropCondition", "Eq<Nat, k, 1> -> L(k, tail)", "L(k, tail)", ["type mismatch"]),
        ("otherIndex", "Eq<Nat, k, 1> -> L(k, tail)", "Eq<Nat, k, 0> -> L(k, tail)", ["type mismatch"]),
        ("missingCompanion", "case Right.back(k, tail) with ih => @exact(ok)", "",
         ["missing constructor case 'paths.Right.back'"]),
        ("dropReachable", "when (x) { case Left.zero => @exact(refl) }", "when (x) {}",
         ["missing constructor case 'paths.Left.zero'"]),
    ])
    record("grouped", searchSeconds=elapsed, tacticTrace=traces)


def check_polynomial(checker, inputs, issuer, environment, record):
    traces, elapsed = replay_pair(checker, inputs, issuer, environment)
    if len(traces) != 12 or any(t["tactic"] != "ring" or t["result"] != "closed"
                                or [e["operation"] for e in t["events"]] != ["exact"] for t in traces):
        raise RuntimeError(f"unexpected polynomial certificates: {traces}")
    check_rejections(checker, inputs, issuer, environment, elapsed, [
        ("wrongTerm", "op(x, y), s.parent.multiplication.op(y, y)",
         "op(y, y), s.parent.multiplication.op(y, y)", ["@ring failed", "type mismatch"]),
        ("wrongStructure", "s: CommSemiring<A>, x: A):\n    s.parent.parent.op(x, s.parent.parent.identity)",
         "s: CommSemiring<A>, t: CommSemiring<A>, x: A):\n    t.parent.parent.op(x, t.parent.parent.identity)",
         ["@ring failed", "type mismatch"]),
        ("semiringOnly", "s: CommSemiring<A>, x: A, y: A):\n    s.parent.multiplication.op(x, y) == s.parent.multiplication.op(y, x)",
         "s: Semiring<A>, x: A, y: A):\n    s.multiplication.op(x, y) == s.multiplication.op(y, x)",
         ["unresolved argument", "algebra.certificates"]),
        ("parentConflict", "universe u", """universe u
            public fun conflict<A: Type u>(s: Semiring<A>, g: AddGroup<A>, same: s.parent == g.parent): Ring<A> =
                Ring.mk<A>(s, inverseLaws(g))""",
         ["Ring.semiring.parent.op", "Ring.additive.base.op"]),
    ])
    record("polynomial", searchSeconds=elapsed, tacticTrace=traces)
