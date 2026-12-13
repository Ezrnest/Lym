package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue
import lymc.core.LymKernel
import lymc.frontend.SourceFile
import lymc.frontend.ast.*

class GenericDeclarationSyntaxTest {
    @Test fun functionParametersFollowTheNameInAllMemberScopes() {
        val declarations = parseLogic(SourceFile("Names.lym", """
            fun id<A>(x: A): A = x
            class Box() { fun id<A>(x: A): A = x }
            interface Identity { fun id<A>(x: A): A }
            object Instance: Identity { fun id<A>(x: A): A = x }
        """.trimIndent())).declarations
        val methods = listOf(
            assertIs<FunDecl>(declarations[0]),
            assertIs<ClassMethod>(assertIs<ClassDecl>(declarations[1]).members.single()).declaration,
            assertIs<FormalFunMember>(assertIs<FormalInterfaceDecl>(declarations[2]).members.single()).declaration,
            assertIs<FormalFunMember>(assertIs<FormalObjectDecl>(declarations[3]).members.single()).declaration,
        )
        for (method in methods) {
            assertEquals("id", method.name)
            assertEquals("A", method.typeParams.single().name)
            assertEquals("x", method.params.single().name)
        }
    }

    @Test fun theFirstParameterIdentifiesAnExtensionFunctionOrProperty() {
        val declarations = parseLogic(SourceFile("Members.lym", """
            fun map<A, B>(this: Box<A>, f: A -> B): B = f(this.value)
            val content<A>(this: Box<A>): A = this.value
        """.trimIndent())).declarations
        val map = assertIs<FunDecl>(declarations[0])
        val content = assertIs<FunDecl>(declarations[1])
        assertEquals(listOf("A", "B"), map.typeParams.map { it.name })
        assertEquals(listOf("this", "f"), map.params.map { it.name })
        assertEquals("map", map.extensionMemberName)
        assertEquals("content", content.extensionMemberName)
        assertTrue(content.isExtensionProperty)
        assertEquals("this", content.params.single().name)
        for (member in listOf(map, content)) {
            assertTrue(FunModifier.EXTENSION in member.modifiers)
            assertEquals("Box<A>", member.params.first().type.render())
        }
    }

    @Test fun typeAliasesAllowGenericParametersAndValueIndicesTogether() {
        val program = parseLogic(SourceFile("Aliases.lymx", """
            public inductive class Tag: Type { case mark: Tag }
            public type Endo<A> = A -> A
            public type At<A: Type>(x: A) = Endo<A>
            public type Explicit(x: Tag) = At<Tag>(x)
            public type Inferred(x: Tag) = At(x)
        """.trimIndent()))
        val mixed = assertIs<TypeAliasDecl>(program.declarations[2])
        assertEquals("A", mixed.typeParams.single().name)
        assertEquals("x", mixed.params.single().name)
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(program)
        for (declaration in program.declarations) {
            val item = elaborator.elaborate(declaration, kernel, { null }, { null })
            if (item is DeclarationCandidate.Inductive) kernel.checkInductive(item.inductive)
            else kernel.checkDeclaration(assertIs<DeclarationCandidate.Definition>(item).declaration)
        }
    }

    @Test fun oldDeclarationsAndMisplacedReceiversHaveActionableDiagnostics() {
        for ((text, expected) in listOf(
            "fun <A> id(x: A): A = x" to "follow the function name",
            "fun Box.read(): A = this.value" to "this: Box",
            "val Box.value: A = this.x" to "this: Box",
            "val item<A>: A = x" to "require a receiver",
            "val item(x: A): A = x" to "exactly one receiver",
            "val item(this: A, x: A): A = x" to "exactly one receiver",
            "fun f(x: A, this: A): A = x" to "first parameter",
            "fun f(x: A)(this: A): A = x" to "first group",
            "fun f(ghost this: A): A = this" to "ghost or context",
        )) {
            val error = assertFailsWith<LogicDiagnostic> { parseLogic(SourceFile("Invalid.lym", text)) }
            assertContains(error.message.orEmpty(), expected)
        }
    }
}
