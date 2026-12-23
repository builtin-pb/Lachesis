import Tools.Runner

/-!
# A litmus launch refused before it runs

Decided programs for two refusals of `litmus/admission/`, each with its other side:
* **`.explicitcluster` with no cluster dimension** (S:50025–50027: the kernel "must be launched with cluster dimension
  explicitly specified (either at launch time or via .reqnctapercluster), otherwise program will fail"):
  `readLitmus` refuses it once every directive is read, so `.reqnctapercluster` before or after it gives the
  same launch, as does a `cluster` line (`explicitcluster_needs_cluster`).
* **A named `.extern .shared` array with an extent** (`Vars.of`): ptxas 13.3 keeps it in declaration order (CO,
  `litmus/admission/sized-extern-shared-array-not-covered`), where the layout's one unsized window goes after the static
  arrays, so it is not covered; the same array without `.extern` lies first, and an unsized `.extern` one last
  (`sized_extern_not_covered`).
-/

namespace Lachesis.Admission

open Lachesis Runner

/-- The front end's error for a litmus text. -/
def decodeError (text : String) : Option String :=
  match Front.readLitmus text with
  | .ok _ => none
  | .error e => some e

/-- Two CTAs under `dirs`; thread 0 stores `%cluster_nctaid.x`, the outcome its value 2. -/
def launch (dirs : String) : String :=
  s!"name launch\nexpect allowed\ngrid 2\n{dirs}decl .global .u32 out;\nthread 0 0\n" ++
    "  mov.u32 %r1, %cluster_nctaid.x;\n  st.global.u32 [out], %r1;\nfinal out = 2\n"

theorem explicitcluster_needs_cluster :
    decodeError (launch "directive .explicitcluster\n") =
      some "refused: .explicitcluster on a launch with no cluster dimension, which fails (S:50025-50027)" ∧
    summary (launch "directive .explicitcluster\ndirective .reqnctapercluster 2\n") = some ([], true) ∧
    summary (launch "directive .reqnctapercluster 2\ndirective .explicitcluster\n") = some ([], true) ∧
    summary (launch "cluster 2\ndirective .explicitcluster\n") = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `a` declared by `decl`, then a static array `b`; thread 0 stores `a`'s address, the outcome 0x400, the first shared
byte. -/
def extern (decl : String) : String :=
  s!"name extern\nexpect allowed\ndecl {decl}\ndecl .shared .align 4 .b8 b[16];\ndecl .global .u32 out;\n" ++
    "thread 0 0\n  st.shared.u32 [b], 5;\n  mov.u32 %r1, a;\n  st.global.u32 [out], %r1;\nfinal out = 1024\n"

theorem sized_extern_not_covered :
    decodeError (extern ".extern .shared .align 4 .b8 a[16];") =
      some "not covered: .extern .shared declarations other than one unsized array (T1011)" ∧
    summary (extern ".shared .align 4 .b8 a[16];") = some ([], true) ∧
    summary (extern ".extern .shared .align 4 .b8 a[];") = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

#print axioms explicitcluster_needs_cluster
#print axioms sized_extern_not_covered

end Lachesis.Admission
