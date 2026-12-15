"""Cross-package structure and universe examples, checked with installed tools and pinned proof inputs."""

import json
import shutil
import tempfile
from pathlib import Path

from check_installed_toolchain import check_rejections
from proof_attachments import ProofAudit


FIXTURES = Path(__file__).resolve().parents[1] / "tests/installed-toolchain"
ALGEBRA = FIXTURES / "polynomial"
STRUCTURES = FIXTURES / "structures"


def subgroup_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        ext, mapped = "subgroup.memberExt", "hom.mapSubAdd"
        cancel, image = "client.cancelInside", "client.imageAdd"
        with audit.issue() as issuer:
            issuer.publish("algebra", ALGEBRA, ["algebra/Ring.lymx"])
            shutil.rmtree(issuer.directory / "provider")
            subgroup, subgroup_pin = issuer.publish("subgroup", STRUCTURES, ["subgroup/Subgroup.lymx"],
                                                     "subgroup", dependencies=issuer.libraries)
            issuer.export(ext, subgroup, subgroup_pin)
            shutil.rmtree(issuer.directory / "provider")
            hom, hom_pin = issuer.publish("hom", STRUCTURES, ["hom/Hom.lymx"], "hom", dependencies=issuer.libraries)
            issuer.export(mapped, hom, hom_pin)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(STRUCTURES, "client", ["client/Subgroup.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("noTypeCoercion", "typeCoercion carrier, ", "", ["local annotation must be a type"]),
                ("noFunctionCoercion", "functionCoercion asFunction, ", "", ["needs a function value"]),
                ("noValueCoercion", ", coercion forget", "", ["type mismatch"]),
                ("missingGroup", "withContext(g, c, instance subgroupGroup)",
                 "withContext(c, instance subgroupGroup)", ["missing lexical context", "algebra.AddGroup"]),
                ("missingClosure", "withContext(g, c, instance subgroupGroup)",
                 "withContext(g, instance subgroupGroup)", ["missing lexical context", "subgroup.Subgroup"]),
                ("differentGroup", "universe u, v", """universe u, v
public fun bad<A: Type u, H: A -> Prop>(
    g: AddGroup<A>, k: AddGroup<A>, c: Subgroup<A, g, H>, x: Subtype<A, H>): Subtype<A, H> =
    withContext(k, c, instance subgroupGroup) { cancel(x) }""", ["missing lexical context", "subgroup.Subgroup"]),
                ("ambiguous", "universe u, v", """universe u, v
public fun bad<A: Type u, H: A -> Prop>(
    g: AddGroup<A>, k: AddGroup<A>, c: Subgroup<A, g, H>, x: Subtype<A, H>): Subtype<A, H> =
    withContext(first = g, second = k, c, instance subgroupGroup) { cancel(x) }""",
                 ["ambiguous lexical context", "first", "second", "subgroup.subgroupGroup"]),
            ])
            issuer.export(cancel, client)
            issuer.export(image, client)
        audit.verify("cancelOnly", cancel, pending={ext: subgroup_pin}, verified=["client.cancelLaw"])
        audit.verify("cancelComplete", cancel, [ext], verified=["client.cancelLaw", ext])
        audit.verify("clientOnly", image, pending={mapped: hom_pin}, paths=[f"dependency {image} -> {mapped}"])
        audit.reject("unreachable", image, [ext], f"unrelated proof for '{ext}'")
        audit.verify("afterMap", image, [mapped], verified=[mapped], pending={ext: subgroup_pin})
        audit.reject("missingExt", image, [mapped], f"unverified external theorems: [{ext}]")
        audit.verify("completeEvidence", image, [mapped, ext], verified=[mapped, ext])
        audit.verify("reversed", image, [ext, mapped], verified=[mapped, ext])


def context_case(checker, record, *, profile=False):
    """The same application and theorem with different import scopes."""
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        with audit.issue() as issuer:
            issuer.publish("algebra", ALGEBRA, ["algebra/Ring.lymx"])
            shutil.rmtree(issuer.directory / "provider")
            issuer.publish("coefficients", STRUCTURES, ["coefficients/Scalars.lymx"], "coefficients",
                           dependencies=issuer.libraries)
            shutil.rmtree(issuer.directory / "provider")
            inputs = issuer.sources(STRUCTURES, "client", ["client/Context.lymx"], issuer.libraries)
            source = Path(inputs[-1])
            original = source.read_text()
            trials = {}

            def with_imports(imports):
                return original.replace("universe u", imports + "\n\nuniverse u") if imports else original

            def observe(stage, text, reject=None):
                source.write_text(text)
                lines = audit.run(stage, checker, ["check", "--json", "--context-trace", *inputs],
                                  issuer.directory, issuer.environment, rejection=reject)
                report = json.loads("\n".join(lines))
                if report["passed"] != (reject is None) or "tacticTrace" in report or "dependencyReads" in report:
                    raise RuntimeError(f"unexpected context report at {stage}")
                traces = report["contextTrace"]
                for trace in traces:
                    trace["span"].pop("sourcePath")
                    if trace["kind"] != "argument" or len(trace["scopes"]) != 1:
                        raise RuntimeError(f"wrong search scope at {stage}: {trace}")
                roots = [trace for trace in traces if not trace["via"]]
                if len(roots) != 1 or roots[0] != traces[-1] or "algebra.Monoid" not in roots[0]["target"]:
                    raise RuntimeError(f"expected a single monoid lookup at {stage}: {traces}")
                counts = {key: sum(trace["scopes"][0][key] for trace in traces)
                          for key in ("bindings", "parentEdges", "rules", "attempts", "candidates")}
                trials[stage] = {"contextTrace": traces, "counts": counts}
                return roots[0], counts

            first = "import algebra.Ring.semiring"
            chain = first + "\nimport algebra.Semiring.addition"
            # Every premise has one visible binding. Count those inspections separately from
            # parent traversals, registered rules, attempted builders and unmerged candidates.
            extra = "import coefficients.*"
            cases = [
                ("narrow", "", (5, 0, 12, 4, 6)),
                ("firstRole", first, (4, 3, 8, 3, 5)),
                ("ringName", "import algebra.Ring", (4, 6, 8, 3, 5)),
                ("twoRoles", chain, (1, 2, 0, 0, 1)),
                ("all", "import algebra.*\nimport coefficients.*", (1, 3, 0, 0, 1)),
                ("inactive", extra, (5, 0, 12, 4, 6)),
            ]
            for stage, imports, expected in cases:
                root, counts = observe(stage, with_imports(imports))
                if tuple(counts.values()) != expected:
                    raise RuntimeError(f"wrong search work at {stage}: {counts}")
                if stage in ("twoRoles", "all"):
                    if root["result"] != "parent" or root["choices"] != ["root.semiring.addition"]:
                        raise RuntimeError(f"did not use the inherited monoid at {stage}: {root}")
                else:
                    left = "algebra.ringSemiring(root)" if stage in ("narrow", "inactive") else "root.semiring"
                    choice = f"algebra.semiringAddition({left}) = algebra.groupAddition(algebra.ringGroup(root))"
                    if root["result"] != "instance" or root["choices"] != [choice]:
                        raise RuntimeError(f"did not merge the two additions at {stage}: {root}")
                if stage != "narrow":  # Export below measures the unchanged customer.
                    issuer.profile_client(inputs, stage + ".")
                audit.record(stage, searches=trials.copy())

            # Merely importing the alternative above changes nothing. Registering it supplies
            # a genuinely different operation at the same rank as the two equal additions.
            active = with_imports(extra).replace("instance groupAddition)", "instance groupAddition, instance product)")
            conflict, _ = observe("active", active, ["ambiguous lexical context", "coefficients.product"])
            baseline = trials["inactive"]["contextTrace"][-1]
            if (conflict["result"] != "ambiguous" or conflict["scopes"][0]["candidates"] != 3
                    or conflict["choices"] != [*baseline["choices"], "coefficients.product(root)"]):
                raise RuntimeError(f"wrong conflicting dictionaries: {conflict}")
            again, _ = observe("restored", original)
            if trials["narrow"] != trials["restored"]:
                raise RuntimeError(f"context search changed after removing the alternative: {again}")
            audit.record("restored", searches=trials.copy())
            issuer.export("client.inferredAddition", inputs)
        audit.verify("completeEvidence", "client.inferredAddition")


def unit_rules_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        laws = {"removeLeft": ["applied", "explicit", "underComposition", "searched"],
                "removeRight": ["guarded", "simplified"], "changeLeft": ["changed"]}
        with audit.issue() as issuer:
            issuer.publish("search", FIXTURES / "heuristic", ["search/Select.lymx"], "search")
            shutil.rmtree(issuer.directory / "provider")
            inputs, pin = issuer.publish("category", STRUCTURES, ["category/Category.lymx", "category/Units.lymx"])
            for law in laws:
                issuer.export(f"category.{law}", inputs, pin)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(STRUCTURES, "client", ["client/Units.lymx"], issuer.libraries)
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("ambiguous", "@exact(removeLeft.{w, z}(C, x, y, f))", "@apply(removeLeft)", ["does not match"]),
                ("incompatible", "2, 1", "1, 2", ["does not match"]),
                ("ambiguousGuard", "w + 1, w + 1 + 1", "w, imax(w + 1, w)", ["no matching rule"]),
                ("wrongDirection", "h: f == g", "h: g == f", ["no candidate closed"]),
            ])
            for names in laws.values():
                for name in names:
                    issuer.export(f"client.{name}", client)
        for rule, names in laws.items():
            law = f"category.{rule}"
            audit.verify(f"{rule}Only", f"client.{names[0]}", pending={law: pin})
            for name in names:
                audit.verify(name, f"client.{name}", [law], verified=[law])
        audit.reject("unrelated", "client.changed", ["category.changeLeft", "category.removeLeft"],
                     "unrelated proof for 'category.removeLeft'")


def category_case(checker, record, *, profile=False):
    with tempfile.TemporaryDirectory(prefix="lym-evidence-") as temporary:
        audit = ProofAudit(checker, record, Path(temporary), profile=profile)
        identity, composition, paste = "category.compositeId", "category.compositeCompose", "category.pasteSquares"
        functor, trans = "client.functorAssoc", "client.transAssoc"
        axiom = "lym.logic.extensionality.function.funExt"
        with audit.issue() as issuer:
            inputs, pin = issuer.publish("category", STRUCTURES, ["category/Category.lymx"])
            for name in (identity, composition, paste):
                issuer.export(name, inputs, pin)
            shutil.rmtree(issuer.directory / "provider")
            client = issuer.sources(STRUCTURES, "client", ["client/FunctorCategory.lymx"], issuer.libraries)
            guard = "public theorem conditionalGuard"
            check_rejections(checker, client, issuer.directory, issuer.environment, audit.elapsed, [
                ("impossibleGuard", guard, """public ghost fun bad(C: Category.{uC, max(uC, vC)}, x: C.obj):
    C.hom(x, x) = guardedArrows(C, x)
""" + guard, ["incompatible universe arguments", "argument 1 'C'", "category.Category level 2",
              "requires imax(?2, ?1) = max(uC, vC)", "expected result", "requires ?1 = uC"]),
                ("unresolvedGuard", guard, """public ghost fun bad(C: Category.{uC, imax(uC + 1, uC)}, x: C.obj):
    C.hom(x, x) = guardedArrows(C, x)
""" + guard, ["missing positions 2", "requires imax(?2, ?1) = imax((uC + 1), uC)"]),
                ("twoGuards", guard, """public ghost fun bad(C: Category.{uC, imax(uC, vC)}, x: C.obj):
    C.hom(x, x) = guardedTarget(C, x)
""" + guard, ["missing positions 2", "requires imax(?1, ?2) = imax(uC, vC)"]),
                ("collapsedBounds", guard, """public ghost fun bad<C: Category.{uC, uC}, D: Category.{uC, uC},
    E: Category.{uC, 0}>(G: Functor<D, E>, F: Functor<C, D>, x: C.obj): E.obj = through(G, F, x)
""" + guard, ["missing positions 3, 4"]),
                ("wrongUniverse", "composeFunctor.{0, 3, 2, 1, 1, 0}", "composeFunctor.{0, 3, 2, 0, 1, 0}",
                 ["type mismatch"]),
                ("wrongEndpoints", "componentAt(composeTrans(b, a), x)",
                 "componentAt(composeTrans<C, D, F, G, H>(a, b), x)", ["type mismatch"]),
                ("wrongMiddle", "universe uC, vC, uD, vD, uE, vE, uB, vB", """universe uC, vC, uD, vD, uE, vE, uB, vB
public ghost fun middle(C: Category.{0, 3}, D: Category.{2, 1}, X: Category.{2, 1}, E: Category.{1, 0},
    F: Functor<C, D>, G: Functor<X, E>): Functor<C, E> = composeFunctor<C, D, E>(G, F)""", ["type mismatch"]),
                ("missingLaw", "universe uC, vC, uD, vD, uE, vE, uB, vB", """universe uC, vC, uD, vD, uE, vE, uB, vB
public ghost fun missing(C: Category.{0, 3}, D: Category.{2, 1}, F: Functor<C, D>, G: Functor<C, D>,
    a: NatTrans<C, D, F, G>): NatTrans<C, D, F, G> = NatTrans<C, D, F, G>(a.component)""", ["type mismatch"]),
                ("missingAxiom", f"import {axiom}", "", ["funExt"]),
            ])
            issuer.export(functor, client)
            issuer.export(trans, client)
            issuer.export("client.separateBounds", client)
            issuer.export("client.unshiftedGuard", client)
        audit.verify("joined", "client.separateBounds", package=[axiom], definitions=["category.through"])
        audit.verify("zeroGuard", "client.unshiftedGuard", package=[axiom], definitions=["category.guardedTarget"])
        laws = [identity, composition]
        paths = [f"dependency {functor} -> category.composeFunctor -> {law}" for law in sorted(laws)]
        audit.verify("functorOnly", functor, pending=dict.fromkeys(laws, pin), package=[axiom], paths=paths)
        audit.verify("afterId", functor, [identity], verified=[identity], pending={composition: pin}, package=[axiom])
        audit.verify("functorComplete", functor, laws, verified=laws, package=[axiom])
        audit.reject("unrelated", functor, [*laws, paste], f"unrelated proof for '{paste}'")
        local = ["client.transExt", "client.componentExt"]
        path = f"dependency {trans} -> client.transExt -> {axiom}"
        audit.verify("transOnly", trans, pending={paste: pin}, verified=local, package=[axiom], actual=[axiom],
                     paths=[f"dependency {trans} -> category.composeTrans -> {paste}", path])
        audit.verify("transComplete", trans, [paste], verified=[*local, paste], package=[axiom], actual=[axiom],
                     paths=[path])
