import Proofs.Snapshot.Fp8Gemm.Iterations.Product
import Proofs.Snapshot.Shared.Project.FromUnit

/-! # An issue event selects the corresponding matrix instruction -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

namespace Matrix
variable {fp : List Loc} {v' : Val} {dst : Nat} {dims : Nat × Nat}

private theorem productAt {k : Nat} {guard : Option (Nat × Bool)} {instr : Instr Nat}
    (site : program.body[k]? = some (guard,instr)) (kind : instr.emits (.mma dst dims)) :
    ∃ j, k = (Mma.product j).pc ∧ instr = (Mma.product j).instr := by
  suffices ∃ j, (Mma.product j).pc = k by
    obtain ⟨j,rfl⟩ := this
    exact ⟨j,rfl,(Prod.mk.inj (Option.some.inj (site.symm.trans (Mma.lines j).1))).2⟩
  cases instr <;> try contradiction
  case mma => exact Mma.position site
  case cpBulk _ _ _ _ _ mb _ _ => cases mb <;> contradiction

theorem decode (v : View h runs G)
    (read : G.ev e = .unit f ⟨fp,.read .weak (.feed .src) v'⟩)
    (issuer : G.asyncOp f = some (.mma dst dims)) :
    ∃ (t : Thread ℓ) (k i j : Nat) (p : Fin 4) (out : StepOut Loc) (unit : List (Access Loc Nat .unit)),
      v.name e = .unit t k i j ∧ (runs t)[k]? = some out ∧
      out.unit[i]? = some unit ∧ unit[j]? = some ⟨fp,.read .weak (.feed .src) v'⟩ ∧
      G.ev f = .own t (t,k) 0 (.issue (.mma dst dims)) ∧
      ((v.run t).st k).pc = (Mma.product p).pc ∧
      Took ((ℓ.prog program).env t) ((v.run t).st k) (Mma.product p).instr out ((v.run t).st (k+1)) := by
  obtain ⟨t,k,i,j,out,unit,g,instr,stamp,row,pos,col,issue,site,kind,step⟩ :=
    v.index.feed v.run read issuer
  obtain ⟨p,eq,rfl⟩ := productAt site kind
  exact ⟨t,k,i,j,p,out,unit,stamp,row,pos,col,issue,eq,step⟩

end Matrix

end Lachesis.Gemm.Inputs
