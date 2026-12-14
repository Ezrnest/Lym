"""Observe installed search plans independently of the final proof dependency audit."""

import json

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
    if len(traces) != 6 or not all(t["result"] == "closed" for t in traces):
        raise RuntimeError(f"unexpected scheduling attempts: {traces}")
    a, b = "zero.atZero", "one.atOne"
    expected = [[a], [a, b], [a, b, a], [a, b, a, b], [a, b, a, b, a], [a, b, a, b, a]]
    for trace, rules in zip(traces, expected):
        if [r for e in trace["events"] if e["operation"] == "apply" for r in e["rules"]] != rules:
            raise RuntimeError(f"unexpected candidate order: {trace}")
    for trace, size in zip(traces[4:6], (5, 1)):
        actions = [e["operation"] for e in trace["events"]]
        if actions.count("matchRules") != size or actions.count("intro") != 4 * size:
            raise RuntimeError(f"wrong prefix replay count: {actions}")
    record("schedule", searchSeconds=elapsed, tacticTrace=traces)
