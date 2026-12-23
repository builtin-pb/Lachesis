import Proofs.Snapshot.Fp8Gemm.Iterations.Operations
import Proofs.Snapshot.Shared.Project.Matrix

/-! # An actual multiply has the descriptor of its iteration -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n i j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32}
local notation "W" => won win t
local notation "S" => Trace.st X k

variable {w : Worker v win t} {j' : Fin 4} {z : State} {out : StepOut Loc}

theorem pass.issued {s : Segment} (im : pass v win t n s) (j : Fin 4) :
    (X).Site s (product j).pc W := by
  obtain ⟨_,one,_,high⟩ := lines j
  have inside : (product j).pc < body.last := by rw [hi]; omega
  have go := issues R t.2 n W
  fin_cases j
  · exact Slice.Fragment.Image.site im (v.start t) go.1 one inside
  · exact Slice.Fragment.Image.site im (v.start t) go.2.1 one inside
  · exact Slice.Fragment.Image.site im (v.start t) go.2.2.1 one inside
  exact Slice.Fragment.Image.site im (v.start t) go.2.2.2.1 one inside

theorem Worker.At.words (hit : w.At (product j').pc n k) :
    W ∧ (product j').reads.mapM ((S).val Eₜ) =
      some [wordA (n%8) j',wordB (n%8) j',code] :=
  ⟨(hit.image.issued j').ran hit.toOccurs,
    Slice.Fragment.Image.read hit.image (fixed h n W) (config h)
      (operands R t.2 n W j') hit.lo hit.hi hit.live hit.pc⟩

structure Shape (s : Fin 8) (j : Fin 4) (x : Lachesis.Mma) : Prop where
  kind : x.kind = .f8f6f4
  inst : x.toIDesc = ⟨1,0,0,false,false,128,256,false⟩
  left : x.a = wordA s j
  right : x.b = wordB s j

private theorem shape {e : Env Nat Loc} {state : State} {p : Product} {s : Fin 8}
    {x : Lachesis.Mma}
    (vals : p.reads.mapM (state.val e) = some [wordA s j',wordB s j',code])
    (op : e.mmaOf state .f8f6f4 (.reg 742) 0 (.reg p.ra) none (.reg p.rb) (.reg p.desc)
      (List.replicate 8 (.reg p.mask)) none (.reg p.cond) = some x) : Shape s j' x := by
  obtain ⟨l,r,i,hL,hR,hI,eq⟩ := Warp.mapM_three vals
  cases eq
  have dec : IDesc.of code = some ⟨1,0,0,false,false,128,256,false⟩ := by rfl
  simp only [Env.mmaOf,hL,hR,hI,dec,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at op
  obtain ⟨_,_,_,_,_,_,rfl⟩ := op
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Worker.At.operation (hit : w.At (product j').pc n k)
    (run : Took Eₜ S (product j').instr out z)
    {unit : List (Access Loc Nat .unit)} (atI : out.unit[i]? = some unit) :
    ∃ x ss, Shape ⟨n%8,by omega⟩ j' x ∧ (Eₜ).sides = some ss ∧ MatrixUnit Eₜ x ss i unit := by
  obtain ⟨x,ss,op,sides,_,_,_,units⟩ := matrix run
  exact ⟨x,ss,shape (p:=product j') hit.words.2 op,sides,units atI⟩

end Mma

end Lachesis.Gemm.Iterations
