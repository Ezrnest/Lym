"""Cross-package structure and universe examples, checked with installed tools and pinned proof inputs."""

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
