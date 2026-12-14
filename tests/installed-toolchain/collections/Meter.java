package audit;

import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassTransform;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.CodeElement;
import java.lang.classfile.Instruction;
import java.lang.classfile.Opcode;
import java.lang.classfile.instruction.FieldInstruction;
import java.lang.classfile.instruction.InvokeInstruction;
import java.lang.classfile.instruction.NewObjectInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.MethodTypeDesc;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.IdentityHashMap;
import java.util.jar.JarFile;
import static java.lang.constant.ConstantDescs.*;

/** Instrument a disposable copy of a published library. Count executed JVM
 * instructions, including those in local workers and generated field accessors. */
public final class Meter {
    public static int arrays, slots, initialized, reads, writes, bulkCopies, wrappers, cells, rotations;
    public static int nodeReads, nodeWrites, listCells;
    static final IdentityHashMap<Object, Boolean> visited = new IdentityHashMap<>();
    private static final ClassDesc SELF = ClassDesc.of("audit.Meter");
    private static String node;

    public static void reset() {
        arrays = slots = initialized = reads = writes = bulkCopies = wrappers = cells = rotations = 0;
        nodeReads = nodeWrites = listCells = 0;
        visited.clear();
    }

    public static void allocate(int n) { arrays++; slots += n; }
    public static void initialize() { initialized++; }
    public static void read() { reads++; }
    public static void write() { writes++; }
    public static void copy() { bulkCopies++; }
    public static void box() { wrappers++; }
    public static void newNode() { cells++; }
    public static void cons() { listCells++; }
    public static void rotate() { rotations++; }
    public static void readNode(Object target) { nodeReads++; visited.put(target, true); }
    public static void writeNode() { nodeWrites++; }

    static void require(boolean valid, String operation) {
        if (!valid) throw new AssertionError(operation + " arrays=" + arrays + " slots=" + slots +
            " init=" + initialized + " reads=" + reads + " writes=" + writes + " copies=" + bulkCopies +
            " wrappers=" + wrappers + " nodes=" + cells + " rotations=" + rotations +
            " visited=" + visited.size() + " loads=" + nodeReads + " stores=" + nodeWrites + " cons=" + listCells);
    }

    private static void count(CodeBuilder code, String what) {
        code.invokestatic(SELF, what, MethodTypeDesc.of(CD_void));
    }

    private static void probe(CodeBuilder code, CodeElement element) {
        if (element instanceof Instruction ins) {
            switch (ins.opcode()) {
                case ANEWARRAY, NEWARRAY -> code.dup().invokestatic(SELF, "allocate", MethodTypeDesc.of(CD_void, CD_int));
                case AASTORE -> count(code, "initialize");
                case AALOAD -> count(code, "read");
                default -> {}
            }
        }
        if (element instanceof InvokeInstruction call) {
            String owner = call.owner().asInternalName();
            String name = call.name().stringValue();
            if (owner.equals("java/lang/reflect/Array")) {
                if (name.equals("get")) count(code, "read");
                if (name.equals("set")) count(code, "write");
                if (name.equals("newInstance")) count(code, "copy");
            }
            if (name.equals("arraycopy") || name.equals("clone") || name.startsWith("copyOf")) count(code, "copy");
            if (owner.startsWith("lym/collections/") && name.equals("rotate")) count(code, "rotate");
        }
        if (element instanceof NewObjectInstruction allocation) {
            String type = allocation.className().asInternalName();
            if (type.equals(node)) count(code, "newNode");
            if (type.equals("lym/core/Option$some")) count(code, "box");
            if (type.equals("lym/core/List$cons")) count(code, "cons");
        }
        if (element instanceof FieldInstruction access && access.owner().asInternalName().equals(node)) {
            if (access.opcode() == Opcode.GETFIELD) {
                code.dup().invokestatic(SELF, "readNode", MethodTypeDesc.of(CD_void, CD_Object));
            }
            if (access.opcode() == Opcode.PUTFIELD) count(code, "writeNode");
        }
        code.with(element);
    }

    public static void main(String[] args) throws Exception {
        Path output = Path.of(args[1]);
        var codec = ClassFile.of();
        try (var jar = new JarFile(args[0])) {
            var classes = jar.stream().filter(e -> e.getName().startsWith("lym/collections/") &&
                e.getName().endsWith(".class")).toList();
            require(!classes.isEmpty(), "missing implementation");
            for (var entry : classes) {
                var model = codec.parse(jar.getInputStream(entry).readAllBytes());
                var fields = model.fields().stream().filter(f -> !f.flags().has(java.lang.reflect.AccessFlag.STATIC))
                    .map(f -> f.fieldType().stringValue()).toList();
                if (fields.equals(java.util.List.of("Ljava/lang/Object;", "Ljava/lang/Object;", "Z",
                        "Llym/core/Option;", "Llym/core/Option;", "Llym/core/Option;"))) {
                    require(node == null, "ambiguous node layout");
                    node = model.thisClass().asInternalName();
                }
            }
            for (var entry : classes) {
                var model = codec.parse(jar.getInputStream(entry).readAllBytes());
                var file = output.resolve(entry.getName()).normalize();
                require(file.startsWith(output), "unexpected class path");
                Files.createDirectories(file.getParent());
                Files.write(file, codec.transformClass(model, ClassTransform.transformingMethodBodies(Meter::probe)));
            }
        }
    }
}
