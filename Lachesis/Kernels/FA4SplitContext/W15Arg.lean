import Kernels.FA4SplitContext.W15Inspect
import Kernels.FA4SplitContext.PrepareFields

/-! # The three scalar parameters used by the publication guard -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Combine.Control (real)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n h m pc j x v : Nat} {b : Regs} (ht : t.1.val = 1)
include ht

theorem arg {idx : Nat} (bounded : Nat.blt pc 5309)
    (choice : idx = 16 ∧ v = 16 ∨ idx = 17 ∧ v = c.batch ∨ idx = 18 ∧ v = c.splits)
    (code : forward.line pc = (none,.ld .weak (.sp .param) 4 [x] (.imm (2^18*(idx+1)))))
    (next : Proof H t n h m (pc+1) ((x,v)::b)) :
    Proof H t n h m pc b := by
  intro s eq kn j Q i r k le path
  have idx' : idx ∈ [16,17,18] := by simp; omega
  have mem := (Tile.layout H ht).args idx idx'
  have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,kn,trivial⟩
  have line := at_.fetch (Tile.text H ht) bounded code
  let op : Instr Reg := .ld .weak (.sp .param) 4 [x] (.imm (2^18*(idx+1)))
  have action (u : Told) (d : Pick) :
      Instr.step (S.prog.env t) s u d op = some
        (⟨[[.acc ⟨Tile.params t idx,.read .weak .ret (u.own 0)⟩]],[]⟩,
         (s.set x ((u.own 0).loaded 4 (d.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,TState.val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  cases path with
  | here _ h => exact .other (clear rfl line h)
  | more _ h hr vis rest =>
    have after := silent_step Q hr (clear rfl line h)
    have can : Can (S.prog.env t) s op := ⟨.all,.all,_,_,action .all .all⟩
    have actual := real h (can.valid line rfl)
    obtain ⟨u,d,h⟩ := took line rfl actual
    rw [action] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨e,read⟩ := vis (k:=0) (j:=0) rfl
    have arg : S.launches[t.1].d.params[idx]? = some (argVar forward.program idx) := by
      rw [Tile.second H ht,Tile.kernel H]
      exact (Tile.arg_info idx').1
    have value : (u.own 0).loaded 4 (d.num 0) = v := by
      rw [H.param_load arg read,Tile.second H ht,Val.loaded,Nat.mod_eq_of_lt (Prepare.field_small _ _ _)]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h16,h17,h18,_⟩ := H.contract.forwardArgs
      rw [Nat.field,pow_zero,Nat.div_one]
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [h16]; rfl
      · rw [h17]; exact Nat.mod_eq_of_lt (H.contract.batch_le.trans_lt (by decide))
      · rw [h18]; exact Nat.mod_eq_of_lt (H.contract.splits_bounds.2.trans_lt (by decide))
    rw [value] at rest
    exact next (at_.set x v).next.pc (kn.add x v) after (Nat.le_of_succ_le le) rest

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.arg
