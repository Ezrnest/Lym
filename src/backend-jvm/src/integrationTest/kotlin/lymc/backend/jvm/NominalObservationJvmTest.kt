package lymc.backend.jvm

import java.nio.file.Files
import java.nio.file.Path
import java.util.jar.JarFile
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import lymc.backend.jvm.abi.providerNominalClassEntry
import lymc.elab.LogicDiagnostic
import lymc.erasure.lowerEffectToMir
import lymc.launcher.JVM_TARGET_LIBRARY
import lymc.testing.testResource
import lymc.toolchain.CompilationSession
import lymc.translation.validation.CheckedEffectMir
import org.jetbrains.org.objectweb.asm.ClassReader
import org.jetbrains.org.objectweb.asm.Opcodes
import org.jetbrains.org.objectweb.asm.tree.ClassNode
import org.junit.jupiter.api.io.TempDir

class NominalObservationJvmTest {
    @TempDir lateinit var root: Path

    @Test fun forwardedAndLocallyIssuedClosuresFrameOnlyIndependentReceivers() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Relay.lym")
        val source = """
            package cells
            import lym.core.*
            public class Owner(var count: Nat) { public ghost val length: Nat = this.count }
            public class State(var value: Nat)
            public fun call(s: State,f: fun(x: Nat): Unit #nothrow #terminating #reads {s.value} #modifies {s.value}): Unit
                #nothrow #terminating #reads {s.value} #modifies {s.value} = f(5)
            public fun via(o: Owner,s: State,user: fun(x: Nat): Unit #nothrow #terminating #reads {s.value} #modifies {s.value}): Unit
                #nothrow #terminating #reads {s.value} #modifies {s.value}
                #ensures { o.length == old(o.length) } = call(s,user)
        """.trimIndent()
        provider.writeText(source)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("relay.jar"),
            listOf("cells.call", "cells.via")) { assertTrue(it.trustedAxioms.isEmpty()) }
        // A second argument of the writer's own type could denote the very same object.
        val aliases = source.replace("o: Owner", "o: State").replace("o.length", "o.logical")
            .replace("class State(var value: Nat)", "class State(var value: Nat) { public ghost val logical: Nat = this.value }")
        CompilationSession().use { verifier ->
            provider.writeText(aliases)
            val bad = assertFailsWith<LogicDiagnostic> { verifier.check(listOf(provider), listOf(providerRoot)) }
            assertTrue(bad.message.orEmpty().contains("could not establish #ensures"), bad.message)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Entry.lym")
        val program = """
            package use
            import lym.core.*
            import cells.*
            public fun update(o: Owner,s: State): Unit #nothrow #terminating
                #reads {s.value} #modifies {s.value}
                #ensures { o.length == old(o.length) } =
                via(o,s,{ k -> { s.value = k } })
            public fun entry(): List<Nat> #nothrow {
                val o = Owner(17)
                val s = State(42)
                update(o,s)
                return [o.count,s.value]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(program)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(program.replace("s.value = k", "o.count = k"))
            val bad = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue(bad.message.orEmpty().contains("#reads/#modifies"), bad.message)
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[17, 5]", it.display()) }
    }

    @Test fun nonWritingArrayVisitsPreserveContentsThroughTheSecondException() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        val source = """
            package cells
            import lym.core.*
            import lym.collections.array.*
            public class Box(var data: MutableArray<Nat,3>) {
                public ghost val contents: Array<Nat,3> = this.data.snapshot()
            }
            public class Counter(var n: Nat)
            public fun observe(c: Box,t: Counter,issue: RuntimeException,
                visit: (fun(x: Box,h: Counter,e: RuntimeException,stop: Bool): Unit #throws RuntimeException #terminating
                    #reads {x.contents,h.n} #modifies {h.n}
                    #ensures { h.n == Nat.Succ(old(h.n)) }
                    #ensures throws { if (stop) ((error == e) ∧ (h.n == Nat.Succ(old(h.n)))) else False })): RuntimeException #nothrow #terminating
                #ensures { c.contents == old(c.contents) }
                #ensures { t.n == Nat.Succ(Nat.Succ(old(t.n))) }
                #ensures { result == issue } =
                try { visit(c,t,issue,false); visit(c,t,issue,true); issue } catch { case caught: RuntimeException => caught }
            public fun propagate(c: Box,t: Counter,issue: RuntimeException,stopNow: Bool,
                visit: (fun(x: Box,h: Counter,e: RuntimeException,stop: Bool): Unit #throws RuntimeException #terminating
                    #reads {x.contents,h.n} #modifies {h.n}
                    #ensures { h.n == Nat.Succ(old(h.n)) }
                    #ensures throws { if (stop) ((error == e) ∧ (h.n == Nat.Succ(old(h.n)))) else False })): Unit
                #throws RuntimeException #terminating
                #ensures { c.contents == old(c.contents) }
                #ensures { t.n == Nat.Succ(Nat.Succ(old(t.n))) }
                #ensures throws { c.contents == old(c.contents) }
                #ensures throws { t.n == Nat.Succ(Nat.Succ(old(t.n))) }
                #ensures throws { error == issue }
                #ensures throws { stopNow == true } {
                visit(c,t,issue,false)
                visit(c,t,issue,stopNow)
            }
        """.trimIndent()
        provider.writeText(source)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("observe.jar"), listOf("cells.observe", "cells.propagate")) {
            assertTrue(it.trustedAxioms.isEmpty())
        }
        CompilationSession().use { verifier ->
            for (bad in listOf(
                source.replace("#ensures throws { error == issue }", "#ensures throws { False }"),
                source.replace("#ensures throws { t.n == Nat.Succ(Nat.Succ(old(t.n))) }", "#ensures throws { t.n == Nat.Succ(old(t.n)) }"),
                source.replace("#modifies {h.n}", "#modifies {h.n,x.contents}"),
                source.replace("visit(c,t,issue,false)", "visit(c,t,issue,true)"),
                source.replace("Nat.Succ(Nat.Succ(old(t.n)))", "Nat.Succ(old(t.n))"),
            )) {
                provider.writeText(bad)
                assertFailsWith<LogicDiagnostic> { verifier.check(listOf(provider), listOf(providerRoot)) }
            }
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Visit.lym")
        val program = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun record(x: Box,h: Counter,e: RuntimeException,stop: Bool): Unit #throws RuntimeException #terminating
                #reads {x.contents,h.n} #modifies {h.n}
                #ensures { h.n == Nat.Succ(old(h.n)) }
                #ensures throws { if (stop) ((error == e) ∧ (h.n == Nat.Succ(old(h.n)))) else False } {
                val value = x.data.getIndexed(Index<3>(1,True.intro))
                h.n = Nat.Succ(h.n)
                if (stop) { throw e }
            }
            public fun entry(): Pair<List<Nat>,Bool> #nothrow {
                val a = makeMutableArray<Nat>(3,9)
                val c = Box(a)
                val t = Counter(0)
                val failure = RuntimeException("stop")
                val caught = observe(c,t,failure,record)
                val other = Counter(10)
                val again = try { propagate(c,other,failure,true,record); RuntimeException("unexpected") }
                    catch { case raised: RuntimeException => raised }
                return ([t.n,other.n,a.getIndexed(Index<3>(1,True.intro))],sameRef(caught,failure) && sameRef(again,failure))
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(program)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(program.replace("h.n = Nat.Succ(h.n)", "x.data.setIndexed(Index<3>(1,True.intro),value); h.n = Nat.Succ(h.n)"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue(failure.message.orEmpty().contains("access") || failure.message.orEmpty().contains("permission"),
                failure.message)
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("([2, 12, 9], true)", it.display()) }
    }

    @Test fun publicSnapshotsConsumeNoStorageAndStillSelectTheRightArrayAtInvocation() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Box.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            import lym.collections.array.*
            public class Box<A: Type>(private var data: MutableArray<A,3>,private var spare: MutableArray<A,3>) {
                public ghost val contents: Array<A,3> = this.data.snapshot()
                public ghost val other: Array<A,3> = this.spare.snapshot()
                public ghost val at: Index<3> -> A = { i: Index<3> -> this.data.snapshot().getIndexed(i) }
                public fun put(i: Index<3>,v: A): Unit #nothrow #terminating
                    #reads {this.contents} #modifies {this.contents}
                    #ensures { this.contents == old(this.contents).updatedIndexed(i,v) }
                    #ensures { this.at(i) == v } {
                    ghost val initial = this.contents
                    this.data.setIndexed(i,v)
                    check { this.contents == initial.updatedIndexed(i,v) } by proof { @assumption() }
                    check { initial.updatedIndexed(i,v).getIndexed(i) == v } by proof { @exact(getUpdatedSame(initial,i,v)) }
                }
            }
            public fun pack<A: Type>(src: MutableArray<A,3>,spare: MutableArray<A,3>): Box<A> #nothrow #terminating
                #ensures { result.contents == old(src.snapshot()) } = Box<A>(src,spare)
        """.trimIndent())
        val jar = root.resolve("box.jar")
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, jar, listOf("cells.Box.put", "cells.pack")) {
            assertTrue(it.trustedAxioms.isEmpty())
        }
        Files.delete(provider)
        JarFile(jar.toFile()).use { archive ->
            val counter = assertNotNull(archive.getJarEntry(providerNominalClassEntry("cells.Box")))
            val bytes = archive.getInputStream(counter).use { it.readBytes() }
            val shape = ClassNode()
            ClassReader(bytes).accept(shape, ClassReader.SKIP_CODE)
            assertEquals(2, shape.fields.count { it.access and Opcodes.ACC_STATIC == 0 })
            assertTrue(shape.methods.none { it.name == "contents" || it.name == "other" || it.name == "at" })
        }
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val source = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun relay<A: Type>(p: Box<A>,i: Index<3>,v: A): Unit #nothrow #terminating
                #reads {p.contents} #modifies {p.contents}
                #ensures { p.contents == old(p.contents).updatedIndexed(i,v) } {
                ghost val before = p.contents
                p.put(i,v)
                ghost val after = p.at
                check { p.contents == before.updatedIndexed(i,v) } by proof { @assumption() }
                check { after(i) == v } by proof { @assumption() }
            }
            public fun refresh<A: Type>(src: MutableArray<A,3>,spare: MutableArray<A,3>,i: Index<3>,v: A): Box<A> #nothrow #terminating
                #ensures { result.contents == old(src.snapshot()).updatedIndexed(i,v) } {
                val c = pack<A>(src,spare)
                relay<A>(c,i,v)
                return c
            }
            public fun invoke(p: Box<Nat>, i: Index<3>,v: Nat,
                f: (fun(b: Box<Nat>,j: Index<3>,x: Nat): Unit #nothrow #terminating
                      #reads {b.contents} #modifies {b.contents})): Unit
                #nothrow #terminating #reads {p.contents} #modifies {p.contents} { f(p,i,v) }
            public fun write(p: Box<Nat>,i: Index<3>,v: Nat): Unit #nothrow #terminating
                #reads {p.contents} #modifies {p.contents} { p.put(i,v) }
            public fun indirect(p: Box<Nat>,i: Index<3>,v: Nat): Unit #nothrow #terminating
                #reads {p.contents} #modifies {p.contents} { invoke(p,i,v,write) }
            public fun entry(): List<Nat> #nothrow {
                val a = makeMutableArray<Nat>(3,2)
                val b = makeMutableArray<Nat>(3,7)
                val i = Index<3>(1,True.intro)
                val c = refresh<Nat>(a,b,i,9)
                val before = a.getIndexed(i)
                indirect(c,i,11)
                val oldSpare = b.getIndexed(i)
                indirect(Box<Nat>(b,b),i,13)
                return [before,a.getIndexed(i),oldSpare,b.getIndexed(i)]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(source.replace("p.contents == old(p.contents)", "p.other == old(p.other)"),
                source.replace("pack<A>(src,spare)", "pack<A>(spare,src)"),
                source.replace("after(i) == v", "before.getIndexed(i) == v"),
                source.replace("old(src.snapshot()).updatedIndexed(i,v)", "old(src.snapshot())"),
                source.replace("#modifies {b.contents}", "#modifies {b.other}"))) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[9, 11, 7, 13]", it.display()) }
    }

    @Test fun stableObjectFieldsRetainTheActualReferentAcrossPublishedCalls() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Window.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Box<A: Type>(var slot: A) {}
            public class Window<A: Type>(val owner: Box<A>, val other: Box<A>) {
                public fun set(x: A): Unit #nothrow #terminating
                    #reads {} #modifies {this.owner.slot}
                    #ensures { this.owner.slot == x } {
                    this.owner.slot = x
                }
                public fun get(): A #nothrow #terminating
                    #reads {this.owner.slot} #modifies {}
                    #ensures { result == old(this.owner.slot) } = this.owner.slot
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("window.jar"),
            listOf("cells.Window.set", "cells.Window.get")) { assertTrue(it.trustedAxioms.isEmpty()) }
        JarFile(library.file.toFile()).use { jar ->
            val keys = jar.getInputStream(jar.getJarEntry(JVM_TARGET_LIBRARY)).bufferedReader().useLines { lines ->
                lines.filter(String::isNotEmpty).map { it.substringBefore('=') }.toList()
            }
            assertTrue(keys.count { it.startsWith("nominal.") } >= 2, keys.toString())
            assertEquals(keys.sorted(), keys)
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Client.lym")
        val source = """
            package use
            import cells.*
            import lym.core.*
            public fun relay<A: Type>(v: Window<A>, x: A): A #nothrow #terminating
                #reads {v.owner.slot} #modifies {v.owner.slot}
                #ensures { result == x } #ensures { v.owner.slot == x } {
                v.set(x)
                return v.get()
            }
            public fun entry(): List<Nat> #nothrow {
                val a = Box<Nat>(2)
                val b = Box<Nat>(3)
                val x = relay<Nat>(Window<Nat>(a,b),4)
                val y = b.slot
                val z = relay<Nat>(Window<Nat>(b,b),5)
                return [x,y,z,a.slot,b.slot]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("#reads {v.owner.slot}", "#reads {v.other.slot}"),
                source.replace("#modifies {v.owner.slot}", "#modifies {v.other.slot}"),
                source.replace("v.owner.slot == x", "v.other.slot == x"),
                source.replace("v.owner.slot == x", "v.other.slot == old(v.other.slot)"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[4, 3, 5, 4, 5]", it.display()) }
    }

    @Test fun anAccessQualifierRequiresTheSelectedAllocationOnEveryCall() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Container.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            import lym.collections.array.*
            public inductive class Buffers(xs: MutableArray<Nat,3>,ys: MutableArray<Nat,3>)
            public inductive class Bundle(b: Buffers)
            public class Container(var store: Bundle)
            public fun setValue(box: Container,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} {
                box.store.b.xs.setIndexed(i,x)
            }
            public fun apply(box: Container,i: Index<3>,x: Nat,
                action: (fun(p: Container,j: Index<3>,n: Nat): Unit #nothrow #terminating
                    #reads {p.store,p.store.b.xs[j]} #modifies {p.store.b.xs[j]})): Unit
                #nothrow #terminating #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} {
                action(box,i,x)
            }
            public fun update(box: Container,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]}
                #ensures { box.store.b.xs.snapshot() == old(box.store.b.xs.snapshot()).updatedIndexed(i,x) } {
                box.store.b.xs.setIndexed(i,x)
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.setValue", "cells.apply", "cells.update")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        val source = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun put(box: Container,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} { setValue(box,i,x) }
            public fun via(box: Container,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]} { apply(box,i,x,setValue) }
            public fun relay(box: Container,i: Index<3>,x: Nat): Unit #nothrow #terminating
                #reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]}
                #ensures { box.store.b.xs.snapshot() == old(box.store.b.xs.snapshot()).updatedIndexed(i,x) } {
                update(box,i,x)
            }
            public fun entry(): List<Nat> #nothrow {
                val a = makeMutableArray<Nat>(3,2)
                val b = makeMutableArray<Nat>(3,5)
                val i = Index<3>(1,True.intro)
                val box = Container(Bundle(Buffers(a,b)))
                put(box,i,8)
                val before = a.getIndexed(i)
                box.store = Bundle(Buffers(b,a))
                via(box,i,9)
                val after = b.getIndexed(i)
                relay(box,i,11)
                return [before,after,a.getIndexed(i),b.getIndexed(i)]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val bounds = "#reads {box.store,box.store.b.xs[i]} #modifies {box.store.b.xs[i]}"
            for (call in listOf("setValue(box,i,x)", "apply(box,i,x,setValue)")) {
                client.writeText(source.replace("$bounds { $call }", "{ $call }"))
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
                assertTrue("#terminating" in failure.message.orEmpty(), failure.message)
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[8, 9, 8, 11]", it.display()) }
    }

    @Test fun eachCallUsesItsOwnEntryFieldAndSuppliesThePositionForTheNextCall() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("links").createDirectories().resolve("Link.lym")
        provider.writeText("""
            package links
            import lym.core.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell)
            public fun bump(p: Owner): Unit #nothrow #terminating
                #ensures { p.ref.n == Nat.Succ(old(p.ref.n)) } {
                val c = p.ref
                c.n = Nat.Succ(c.n)
            }
            public fun redirect(p: Owner,next: Cell): Unit #nothrow #terminating
                #ensures { old(p.ref).n == Nat.Succ(old(p.ref.n)) }
                #ensures { p.ref == next } {
                val past = p.ref
                past.n = Nat.Succ(past.n)
                p.ref = next
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("links.jar"),
            listOf("links.bump", "links.redirect")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        val source = """
            package use
            import links.*
            import lym.core.*
            public fun twice(p: Owner): Unit #nothrow #terminating
                #ensures { p.ref.n == Nat.Succ(Nat.Succ(old(p.ref.n))) } {
                bump(p)
                bump(p)
            }
            public fun fresh(p: Owner,c: Cell): Nat #nothrow #terminating
                #ensures { (p.ref.n == result) ∧ (result == Nat.Succ(old(c.n))) } {
                p.ref = c
                bump(p)
                return p.ref.n
            }
            public fun entry(): List<Nat> #nothrow {
                val oldCell = Cell(4)
                val holder = Owner(oldCell)
                val other = Cell(11)
                val alias = holder
                twice(holder)
                val once = oldCell.n
                val current = fresh(holder,other)
                val saved = alias.ref
                redirect(alias,oldCell)
                return [once,current,saved.n,holder.ref.n,other.n]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("Nat.Succ(Nat.Succ(old(p.ref.n)))", "Nat.Succ(old(p.ref.n))"),
                source.replace("p.ref = c", "c.n = Nat.Succ(c.n)\n    p.ref = c"),
            )) {
                client.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
                assertTrue("#ensures" in failure.message.orEmpty(), failure.message)
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[6, 12, 13, 6, 13]", it.display()) }
    }

    @Test fun anExitPublishesTheActualPositionAfterChangingAReferenceOrItsStorageRecord() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Store.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            import lym.collections.array.*
            public class Cell(var n: Nat)
            public class Owner(var ref: Cell)
            public fun replace(owner: Owner,x: Nat): Unit #nothrow #terminating
                #ensures { owner.ref.n == x } {
                val next = Cell(x)
                owner.ref = next
            }
            public inductive class Storage<A: Type>(n: Size,data: MutableArray<A,n>)
            public inductive class Image<A: Type>(n: Size,data: Array<A,n>)
            public class Warehouse<A: Type>(var store: Storage<A>)
            public fun install<A: Type>(owner: Warehouse<A>,next: Storage<A>): Unit #nothrow #terminating
                #reads {} #modifies {owner.store}
                #ensures { owner.store == next }
                #ensures { Image<A>(owner.store.n,owner.store.data.snapshot()) == Image<A>(next.n,old(next.data.snapshot())) } {
                owner.store = next
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.replace", "cells.install")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        val source = """
            package use
            import cells.*
            import lym.core.*
            import lym.collections.array.*
            public fun relay(owner: Owner,x: Nat): Nat #nothrow #terminating
                #ensures { (owner.ref.n == result) ∧ (result == x) } {
                replace(owner,x)
                return owner.ref.n
            }
            public fun forward<A: Type>(owner: Warehouse<A>,next: Storage<A>): Unit #nothrow #terminating
                #ensures { Image<A>(owner.store.n,owner.store.data.snapshot()) == Image<A>(next.n,old(next.data.snapshot())) } {
                install<A>(owner,next)
            }
            public fun entry(): List<Nat> #nothrow {
                val oldCell = Cell(4)
                val p = Owner(oldCell)
                val alias = p
                val read = relay(p,7)
                val a = makeMutableArray<Nat>(1,3)
                val b = makeMutableArray<Nat>(2,8)
                val w = Warehouse<Nat>(Storage<Nat>(1,a))
                forward<Nat>(w,Storage<Nat>(2,b))
                b.setIndexed(Index<2>(1,True.intro),9)
                val current = w.store
                val linked: Nat = if (sameRef(current.data,b)) 1 else 0
                return [oldCell.n,read,alias.ref.n,a.getIndexed(Index<1>(0,True.intro)),current.n.toNat,linked,b.getIndexed(Index<2>(1,True.intro))]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replace("replace(owner,x)", "val stale = owner.ref\n    replace(owner,x)")
                .replace("return owner.ref.n", "return stale.n"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue("heap" in failure.message.orEmpty(), failure.message)
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[4, 7, 7, 3, 2, 1, 9]", it.display()) }
    }

    @Test fun cleanupSelectsTheLastDependentStoreOnBothExits() {
        val example = testResource("examples/program-contracts/replacement")
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Store.lym")
        val code = example.resolve("cells/Store.lym").readText()
        CompilationSession().use { compiler ->
            val canWrite = code.replace("owner,next,before,after,issue", "owner,last,before,after,issue")
                .replaceFirst("#modifies {owner.store}", "#modifies {owner.store,next.data}")
                .replace("#reads {owner.store.data,next.data} #modifies {owner.store}",
                    "#reads {owner.store.data,last.data} #modifies {owner.store,last.data}")
            for ((bad, reason) in listOf(
                code.replace("owner.store = last", "owner.store = Storage<A>(next.n,last.data)") to "type mismatch",
                code.replace("owner.store = last", "owner.store = next") to "#ensures",
                code.replace("if (before) { throw issue }", "if (before) { owner.store = next; throw issue }") to "#ensures",
                canWrite to "#ensures",
            )) {
                provider.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(provider), listOf(providerRoot)) }
                assertTrue(reason in failure.message.orEmpty(), failure.message)
            }
        }
        provider.writeText(code)
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("stores.jar"),
            listOf("cells.attempt", "cells.cleanup")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        val source = example.resolve("use/Main.lym").readText()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replaceFirst("Image<A>(finalStore.n,old(finalStore.data.snapshot()))",
                "Image<A>(candidate.n,old(candidate.data.snapshot()))"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue("#ensures" in failure.message.orEmpty(), failure.message)
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.main"))
        val verified = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(verified, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) {
            assertEquals("[[1, 0, 0], [1, 2, 2], [0, 2, 2], [1, 3, 3], [1, 3, 3], [0, 3, 3]]", it.display())
        }
    }

    @Test fun projectedArraysRetainTheActualLengthAndIdentityAcrossLibraries() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("arrays").createDirectories().resolve("Box.lym")
        provider.writeText("""
            package arrays
            import lym.core.*
            import lym.collections.array.*
            public inductive class Box<A: Type>(n: Size, xs: MutableArray<A,n>, ys: MutableArray<A,n>)
            public inductive class Wrap<A: Type>(v: Box<A>)
            public fun write<A: Type>(b: Box<A>, i: Index<b.n>, value: A): Unit #nothrow #terminating
                #reads {b.xs[i]} #modifies {b.xs[i]}
                #ensures { b.xs.snapshot() == old(b.xs.snapshot()).updatedIndexed(i,value) } {
                b.xs.setIndexed(i,value)
            }
            public fun through<A: Type>(w: Wrap<A>, i: Index<w.v.n>, value: A): Unit #nothrow #terminating
                #reads {w.v.xs[i]} #modifies {w.v.xs[i]}
                #ensures { w.v.xs.snapshot() == old(w.v.xs.snapshot()).updatedIndexed(i,value) } {
                write<A>(w.v,i,value)
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("arrays.jar"),
            listOf("arrays.write", "arrays.through")) { assertTrue(it.trustedAxioms.isEmpty()) }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        val source = """
            package use
            import arrays.*
            import lym.core.*
            import lym.collections.array.*
            public fun relay<A: Type>(n: Size,x: MutableArray<A,n>,y: MutableArray<A,n>,i: Index<n>,v: A): Unit
                #nothrow #terminating #ensures { x.snapshot() == old(x.snapshot()).updatedIndexed(i,v) } {
                through<A>(Wrap<A>(Box<A>(n,x,y)),i,v)
            }
            public fun putOnce(b: Box<Nat>, i: Index<b.n>): Unit
                #terminating #nothrow #reads {b.xs[i]} #modifies {b.xs[i]} { write<Nat>(b,i,7) }
            public fun entry(): List<Nat> #nothrow {
                val a = makeMutableArray<Nat>(2,4)
                val b = makeMutableArray<Nat>(2,9)
                val i = Index<2>(1,True.intro)
                val j = Index<2>(0,True.intro)
                relay<Nat>(2,a,b,i,7)
                val before = b.getIndexed(i)
                relay<Nat>(2,b,b,j,8)
                return [a.getIndexed(j),a.getIndexed(i),before,b.getIndexed(j)]
            }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            client.writeText(source.replace("Box<A>(n,x,y)", "Box<A>(n,y,x)"))
            val failure = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue("#ensures" in failure.message.orEmpty(), failure.message)
            client.writeText(source.replace("modifies {b.xs[i]}", "modifies {b.ys[i]}"))
            val changed = assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            assertTrue("#modifies" in changed.message.orEmpty(), changed.message)
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.entry"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[4, 7, 9, 8]", it.display()) }
    }

    @Test fun theClientCanNameOnlyThePublishedStorageAndTheCallbackRespectsItsSlot() {
        val example = testResource("examples/program-contracts/buffer")
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("buffers").createDirectories().resolve("Buffer.lym")
        Files.copy(example.resolve("buffers/Buffer.lym"), provider)
        val jar = root.resolve("buffer.jar")
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, jar,
            listOf("buffers.Buffer.put", "buffers.Buffer.peek", "buffers.Buffer.sync")) {
            assertTrue(it.trustedAxioms.isEmpty())
        }
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("bufferclient").createDirectories().resolve("Main.lym")
        val source = example.resolve("bufferclient/Main.lym").readText()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            val owner = checked.modules.single()
            val caller = checked.declarationName("bufferclient.copy")
            val access = owner.replayDependencies(caller)
            assertTrue(caller.child("\$dataAccess") in access.certificates)
            assertTrue(access.axioms.isEmpty())
            for (bad in listOf(
                source.replace("b.contents[i], b.changed", "b.contents[i]"),
                source.replace("b.contents[0..<2], b.synced", "b.contents[0..<2], b.changed"),
                source.replace("b.contents[i]", "b.items[i]"),
                source.replace("b.synced", "b.hidden"),
                source.replace("alias.peek(i)", "alias.items.getIndexed(i)"),
                source.replace("alias.peek(i)", "alias.contents.getIndexed(i)"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            for (bad in listOf(
                source.replace("    return b.peek(i)", "    b.put(i,other)\n    return b.peek(i)")
                    .replace("v: A): A", "v: A,other: A): A").replace("alias,i,7)", "alias,i,7,9)"),
                source.replace("    return b.peek(i)", "    return b.peek(j)")
                    .replace("v: A): A", "v: A,j: Index<m>): A").replace("alias,i,7)", "alias,i,7,Index<2>(0,True.intro))")
                    .replace("b.contents[i],b.changed} #modifies", "b.contents[i],b.contents[j],b.changed} #modifies"),
            )) {
                client.writeText(bad)
                val failure = assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
                assertTrue("#ensures" in failure.message.orEmpty(), failure.message)
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("bufferclient.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[4, 9, 7]", it.display()) }
    }

    @Test fun anEntryDecisionReadsOnlyItsSignedProjectionAndRechecksAfterAliasWrites() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("gates").createDirectories().resolve("Gate.lym")
        provider.writeText("""
            package gates
            import lym.core.*
            import lym.math.nat.order.*
            public class Gate(private var tag: Size, private var count: Size) {
                public ghost val length: Size = this.count
                public ghost val twice: Size = this.count + this.count
                public fun admit(i: Size): Size #nothrow #requires { valid: Lt(i.toNat,this.length.toNat) } = i
                public fun close(): Unit #nothrow { this.count = 0 }
            }
        """.trimIndent())
        val jar = root.resolve("gate.jar")
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, jar, listOf("gates.Gate.admit", "gates.Gate.close"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("clients").createDirectories().resolve("Main.lym")
        val source = """
            package clients
            import lym.core.*
            import gates.*
            import lym.math.nat.order.*
            private class View(val owner: Gate)
            public fun forward(g: Gate,i: Size): Size #nothrow #requires { valid: Lt(i.toNat,g.length.toNat) } = g.admit(i)
            public fun main(): List<Size> #nothrow = try {
                val g = Gate(9,2)
                val v = View(g)
                val alias = v.owner
                val inRange = forward(g,1)
                val limit = try { alias.admit(2) } catch { case caught: Exception => 42 }
                alias.close()
                val stale = try { g.admit(0) } catch { case caught: Exception => 17 };
                [inRange,limit,stale]
            } catch { case caught: Exception => [99] }
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (bad in listOf("g.length", "g.count", "g.tag")) {
                client.writeText(source.replace("forward(g,1)", bad))
                assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            client.writeText(source.replace("= g.admit(i)", "{ val alias = g; alias.close(); return g.admit(i) }"))
            assertFailsWith<LogicDiagnostic> { compiler.check(listOf(client), listOf(clientRoot)) }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("clients.main"))
        val mir = lowerEffectToMir(entry)
        val imported = mir.layouts.single { it.nominal.owner == "gates.Gate" }
        assertEquals(listOf(1), imported.fields.map { it.guardSlot })
        assertEquals(0, imported.constructorParameters.size)
        val checked = CheckedEffectMir.verifyErasure(entry, mir)
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[1, 42, 17]", it.display()) }
    }

    @Test fun aSeparatedCallbackUpdatesItsCounterBetweenTwoWritesRestoringTheInvariant() {
        val file = root.resolve("repair").createDirectories().resolve("Main.lym")
        file.writeText("""
            package repair
            import lym.core.*
            public class Counter(var calls: Nat)
            public class PairCell(private var left: Nat, private var right: Nat) {
                public ghost val current: Nat = this.left
                public #invariant aligned { this.left == this.right }
                public fun read(): Nat #nothrow = this.right
                public fun put(other: Counter, n: Nat, f: fun(x: Counter): Nat #nothrow #terminating #reads {x} #modifies {x}): Nat #nothrow
                    #ensures {this.current == n} {
                    this.left = n
                    val r = f(other)
                    this.right = n
                    return r
                }
            }
            public fun main(): List<Nat> #nothrow {
                val c = PairCell(0,0)
                val d = Counter(4)
                val r = c.put(d,7, { x -> {
                    x.calls = Nat.Succ(x.calls)
                    return x.calls
                } })
                return [r,d.calls,c.read()]
            }
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(file), listOf(root)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("repair.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("counter.jar")
        generateJvmFixture(checked).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[5, 5, 7]", it.display()) }
    }

    @Test fun independentlyPublishedPeersRepairTheirOwnFieldsBeforeReturning() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Pair.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Cell(private var x: Nat, private var y: Nat, private var stamp: Nat) {
                public ghost val first: Nat = this.x
                public ghost val revision: Nat = this.stamp
                public #invariant aligned { this.x == this.y }
                private #invariant reverse { this.y == this.x }
                public fun value(): Nat #nothrow = this.y
                public fun version(): Nat #terminating #nothrow #reads {this.revision} #modifies {} = this.stamp
                public fun resetBoth(other: Cell, n: Nat,
                    f: fun(): Nat #terminating #nothrow #reads {other.revision} #modifies {}): Nat #nothrow
                    #ensures { old(other.aligned) -> other.aligned } {
                    if (sameRef(this,other)) { return 0 }
                    this.x = n
                    this.y = n
                    other.x = n
                    val rev = f()
                    other.y = n
                    return rev
                }
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("cells.jar"),
            listOf("cells.Cell.resetBoth", "cells.Cell.value", "cells.Cell.version"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("clients").createDirectories().resolve("Main.lym")
        client.writeText("""
            package clients
            import lym.core.*
            import cells.Cell
            public fun main(): List<Nat> #nothrow {
                val a = Cell(1,1,7)
                val b = Cell(2,2,8)
                val alias = b
                val rev = a.resetBoth(b, 5, { -> alias.version() })
                val self = b.resetBoth(alias, 6, { -> b.version() })
                return [rev,self,a.value(),alias.value()]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("clients.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[8, 0, 5, 5]", it.display()) }
    }

    @Test fun constructionProofsEraseAndCleanupRestoresTheReceiverOnFailure() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("paired").createDirectories().resolve("Pair.lym")
        provider.writeText("""
            package paired
            import lym.core.*

            public class PairCell(private var left: Nat, private var right: Nat) {
                public ghost val first: Nat = this.left
                public #invariant aligned { this.first == this.right }
                private #invariant hidden { this.right == this.left }
                public fun put(n: Nat, fail: Bool): Unit {
                    this.left = n
                    try {
                        if (fail) { throw RuntimeException("early") }
                    } finally {
                        this.right = n
                    }
                }
                public fun reset(n: Nat): Unit #nothrow {
                    this.left = n
                    this.right = n
                }
                public fun current(): Nat #nothrow = this.left
            }

        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("pair.jar"),
            listOf("paired.PairCell.reset", "paired.PairCell.current", "paired.PairCell.put"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("clients").createDirectories().resolve("Main.lym")
        client.writeText("""
            package clients
            import lym.core.*
            import paired.PairCell
            public fun make(n: Nat): PairCell #nothrow #ensures {result.aligned} {
                val c = PairCell(n,n)
                val alias = c
                alias.reset(Nat.Succ(n))
                return c
            }
            public fun main(): Nat #nothrow {
                val c = make(3)
                return try {
                    c.put(17,true)
                    0
                } catch { case caught: RuntimeException => c.current() }
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("clients.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("17", it.display()) }
    }

    @Test fun aLogicalProjectionDoesNotGrantAccessToProviderStorage() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("sealedstate").createDirectories().resolve("Vault.lym")
        provider.writeText("""
            package sealedstate
            import lym.core.*
            public class Vault(private var stored: Nat,private var untouched: Nat) {
                public ghost val current: Nat = this.stored
                public ghost val next: Nat = Nat.Succ(this.stored)
                public fun tick(): Nat #terminating #nothrow #ensures { this.current == old(this.next) }
                    #ensures { result == this.current } {
                    this.stored = Nat.Succ(this.stored)
                    return this.stored
                }
            }
        """.trimIndent())
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, root.resolve("vault.jar"),
            listOf("sealedstate.Vault.tick"))
        Files.delete(provider)
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("clients").createDirectories().resolve("Main.lym")
        val source = """
            package clients
            import lym.core.*
            import sealedstate.Vault

            public fun count(c: Vault): Nat #nothrow #ensures { c.current == Nat.Succ(old(c.next)) }
                #ensures { result == c.current } {
                val alias = c
                ghost val before = c.current
                alias.tick()
                check { c.current == Nat.Succ(before) }
                return c.tick()
            }

            public fun main(): Nat #nothrow = count(Vault(4,17))
        """.trimIndent()
        val compilation = CompilationSession(listOf(logic)).use { compiler ->
            client.writeText(source)
            val checked = compiler.check(listOf(client), listOf(clientRoot))
            for (bad in listOf(
                source.replace("Nat.Succ(before)", "before"),
                source.replace("Nat.Succ(old(c.next))", "old(c.next)"),
                source.replace("alias.tick()", "alias.stored = 3"),
                source.replace("return c.tick()", "return c.stored"),
                source.replace("return c.tick()", "return c.current"),
                source.replace("result == c.current", "result == c.stored"),
                source.replace("alias.tick()", "alias.current = 3"),
            )) {
                client.writeText(bad)
                assertFailsWith<LogicDiagnostic>(bad) { compiler.check(listOf(client), listOf(clientRoot)) }
            }
            checked
        }
        val entry = assertNotNull(compilation.effectExecutionEntry("clients.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("client.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("6", it.display()) }
    }

    @Test fun projectedStateTracksAliasWritesWithoutAllocatingFieldsOrGetters() {
        val providerRoot = root.resolve("provider")
        val provider = providerRoot.resolve("cells").createDirectories().resolve("Counter.lym")
        provider.writeText("""
            package cells
            import lym.core.*
            public class Counter(var calls: Nat, val tag: Nat) {
                public ghost val next: Nat = Nat.Succ(this.calls)
                public ghost val current: Nat = calls
                public ghost val combined: Pair<Nat,Nat> = (calls,tag)
                public ghost fun matches(n: Nat): Prop = this.calls == n
                public fun tick(): Nat #nothrow #ensures { this.current == old(this.next) }
                    #ensures { result == this.current } {
                    this.calls = Nat.Succ(this.calls)
                    return this.calls
                }
            }
        """.trimIndent())
        val jar = root.resolve("counter.jar")
        val (logic, library) = publishJvmFixtureLibrary(provider, providerRoot, jar, listOf("cells.Counter.tick"))
        Files.delete(provider)
        JarFile(jar.toFile()).use { archive ->
            val counter = assertNotNull(archive.getJarEntry(providerNominalClassEntry("cells.Counter")))
            val bytes = archive.getInputStream(counter).use { it.readBytes() }
            val shape = ClassNode()
            ClassReader(bytes).accept(shape, ClassReader.SKIP_CODE)
            assertEquals(2, shape.fields.count { it.access and Opcodes.ACC_STATIC == 0 })
            assertEquals(emptyList(), shape.methods.map { it.name }.filter { it in setOf("next", "current", "combined", "matches") })
        }
        val clientRoot = root.resolve("client")
        val client = clientRoot.resolve("use").createDirectories().resolve("Main.lym")
        client.writeText("""
            package use
            import lym.core.*
            import cells.*
            public fun advance(c: Counter): Nat #nothrow #ensures { c.matches(result) }
                #ensures { c.current == Nat.Succ(old(c.next)) } {
                val alias = c
                alias.tick()
                return c.tick()
            }
            public fun main(): List<Nat> #nothrow {
                val c = Counter(10,8)
                val alias = c
                val result = advance(c)
                return [result,alias.calls,alias.tag]
            }
        """.trimIndent())
        val compilation = CompilationSession(listOf(logic)).use { it.check(listOf(client), listOf(clientRoot)) }
        val entry = assertNotNull(compilation.effectExecutionEntry("use.main"))
        val checked = CheckedEffectMir.verifyErasure(entry, lowerEffectToMir(entry))
        val application = root.resolve("main.jar")
        generateJvmFixture(checked, listOf(library), compilation.libraryOrigins).compile().writeJar(application)
        withJvmFixture(application) { assertEquals("[12, 12, 8]", it.display()) }
    }
}
