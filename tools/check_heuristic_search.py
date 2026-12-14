"""Observe installed search plans independently of the final proof dependency audit."""

import json
from pathlib import Path

from check_installed_toolchain import run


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
    client = Path(inputs[-1])
    original = client.read_text()
    try:
        for name, succeeds in [("longReplay", False), ("longSaved", True)]:
            header = original.split("public theorem")[0]
            body = original.split(f"public theorem {name}", 1)[1].split("public theorem")[0]
            client.write_text(header + f"public theorem {name}" + body)
            _, elapsed[name] = run(checker, ["check", *inputs], issuer, environment)
            _, elapsed[name + "Limited"] = run(checker, [
                "check", "--tactic-budget", "65536,4096,100", *inputs,
            ], issuer, environment, rejection=None if succeeds else ["execution budget exhausted", "@atFork", "at goal"])
    finally:
        client.write_text(original)
    record("schedule", searchSeconds=elapsed, tacticTrace=traces, executionLimit=100)
