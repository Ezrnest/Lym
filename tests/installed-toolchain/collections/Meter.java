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
import java.util.BitSet;
import java.util.IdentityHashMap;
import java.util.jar.JarFile;
import static java.lang.constant.ConstantDescs.*;

/** Instrument a disposable copy of a published library. Count executed JVM
 * instructions, including those in local workers and generated field accessors. */
public final class Meter {
    public static int arrays, slots, initialized, reads, writes, bulkCopies, wrappers, cells, rotations;
    public static int nodeReads, nodeWrites, listCells, backingReads, frames;
    static final IdentityHashMap<Object, Boolean> visited = new IdentityHashMap<>();
    private static final IdentityHashMap<Object, BitSet> filled = new IdentityHashMap<>();
    private static final ClassDesc SELF = ClassDesc.of("audit.Meter");
    private static String node, frame;
    private static final String PAGE = "lym/collections/treemap/Page$pRanked$";

    public static void reset() {
        arrays = slots = initialized = reads = writes = bulkCopies = wrappers = cells = rotations = 0;
        nodeReads = nodeWrites = listCells = backingReads = frames = 0;
        visited.clear();
        filled.clear();
    }

    // Both initialization and later updates can lower to AASTORE. Track
    // the first successful store per slot of an array allocated in this run.
    public static void allocate(Object data) {
        arrays++;
        slots += java.lang.reflect.Array.getLength(data);
        filled.put(data, new BitSet());
    }

    private static void stored(Object data, int index) {
        var seen = filled.get(data);
        if (seen == null || seen.get(index)) {
            writes++;
        } else {
            seen.set(index);
            initialized++;
        }
    }

    public static void store(Object[] data, int index, Object value) {
        data[index] = value;
        stored(data, index);
    }

    public static void reflectiveStore(Object data, int index, Object value) {
        java.lang.reflect.Array.set(data, index, value);
        stored(data, index);
    }

    public static void read() { reads++; }
    public static void backingRead() { backingReads++; }
    public static void copy() { bulkCopies++; }
    public static void box() { wrappers++; }
    public static void newNode() { cells++; }
    public static void cons() { listCells++; }
    public static void push() { frames++; }
    public static void rotate() { rotations++; }
    public static void readNode(Object target) { nodeReads++; visited.put(target, true); }
    public static void writeNode() { nodeWrites++; }

    static void require(boolean valid, String operation) {
        if (!valid) throw new AssertionError(operation + " arrays=" + arrays + " slots=" + slots +
            " init=" + initialized + " reads=" + reads + " writes=" + writes + " copies=" + bulkCopies +
            " wrappers=" + wrappers + " nodes=" + cells + " rotations=" + rotations +
            " visited=" + visited.size() + " loads=" + nodeReads + " stores=" + nodeWrites + " cons=" + listCells +
            " frames=" + frames);
    }

    private static void count(CodeBuilder code, String what) {
        code.invokestatic(SELF, what, MethodTypeDesc.of(CD_void));
    }

    private static void probe(CodeBuilder code, CodeElement element) {
        if (element instanceof Instruction ins) {
            switch (ins.opcode()) {
                case ANEWARRAY, NEWARRAY -> {
                    code.with(element).dup().invokestatic(SELF, "allocate", MethodTypeDesc.of(CD_void, CD_Object));
                    return;
                }
                case AASTORE -> {
                    code.invokestatic(SELF, "store", MethodTypeDesc.of(CD_void, CD_Object.arrayType(), CD_int, CD_Object));
                    return;
                }
                case AALOAD -> count(code, "read");
                default -> {}
            }
        }
        if (element instanceof InvokeInstruction call) {
            String owner = call.owner().asInternalName();
            String name = call.name().stringValue();
            if (owner.equals("java/lang/reflect/Array")) {
                if (name.equals("get")) count(code, "read");
                if (name.equals("set")) {
                    code.invokestatic(SELF, "reflectiveStore", call.typeSymbol());
                    return;
                }
                if (name.equals("newInstance")) count(code, "copy");
            }
            if (name.equals("arraycopy") || name.equals("clone") || name.startsWith("copyOf")) count(code, "copy");
            if (owner.startsWith("lym/collections/") && name.equals("rotate")) count(code, "rotate");
        }
        if (element instanceof NewObjectInstruction allocation) {
            String type = allocation.className().asInternalName();
            if (type.equals(node) || type.startsWith(PAGE)) count(code, "newNode");
            if (type.equals("lym/core/Option$some")) count(code, "box");
            if (type.equals(frame)) count(code, "push");
            if (type.equals("lym/core/List$cons")) count(code, "cons");
        }
        if (element instanceof FieldInstruction access && access.opcode() == Opcode.GETFIELD &&
                access.owner().asInternalName().equals("lym/collections/arraylist/ArrayList") &&
                access.name().equalsString("f0")) count(code, "backingRead");
        if (element instanceof FieldInstruction access &&
                (access.owner().asInternalName().equals(node) || access.owner().asInternalName().startsWith(PAGE))) {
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
                if (model.thisClass().asInternalName().startsWith(PAGE)) {
                    require(model.fields().stream().allMatch(f -> f.flags().has(java.lang.reflect.AccessFlag.FINAL)),
                            "mutable page field");
                }
                var fields = model.fields().stream().filter(f -> !f.flags().has(java.lang.reflect.AccessFlag.STATIC))
                    .map(f -> f.fieldType().stringValue()).toList();
                // The walker's pending case stores one entry, the right
                // subtree, and another trail. Its generated number is private.
                if (fields.size() == 3 && fields.get(0).equals("Ljava/lang/Object;") &&
                        fields.get(1).equals("Llym/collections/treemap/Page$pRanked;") &&
                        model.interfaces().stream().anyMatch(i -> fields.get(2).equals("L" + i.asInternalName() + ";"))) {
                    require(frame == null, "ambiguous traversal frame");
                    frame = model.thisClass().asInternalName();
                }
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
