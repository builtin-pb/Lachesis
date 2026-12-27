import Kernels.SparseAttention.Identity

/-! # Paths through the warp dispatch -/

namespace Lachesis.SparseAttention.History
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m pc x y p v : Nat} {r : Rec} {b : Regs}

theorem Point.branch (h : H.Point t i pc m b)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (some (x,true),.bra j))
    (ha : b.lookup x = some y) (dest : (if y = 0 then pc+1 else j) = p) :
    H.Point t (i+1) p m b := by
  refine h.quiet ?_
  intro r hr s
  have hl := s.fetch (H.setup.ofText t) hp hc
  have g := s.guard (e := env k d t) ha
  split at dest
  · rename_i he
    subst p; rw [he] at g
    obtain ⟨can,after⟩ := Flow.skip hl g
    rcases (H.st_tape t).next hr with hv|hf
    · obtain ⟨e1,e2⟩ := after r _ hv
      rw [e2]; exact ⟨e1,s.next⟩
    · exact (hf.noStep.2 _ _ can).elim
  · rename_i he
    subst p
    rw [show (y != 0) = true by simpa] at g
    rcases (H.st_tape t).next hr with hv|hf
    · obtain ⟨u,v,ht⟩ := took hl g hv
      simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ht
      rw [← ht.2]
      exact ⟨ht.1.symm,rfl,s.mt,s.kn,trivial⟩
    · have can : Can (env k d t) (H.st t i) (.bra j) := ⟨.all,.all,_,_,rfl⟩
      obtain ⟨_,_,hv⟩ := can.valid hl g
      exact (hf.noStep.2 _ _ hv).elim

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem simple (H : History k d) (large : 3 ≤ wp t) :
    H.Point t 14 125 2 (common t) := by
  have hw := H.setup.warp t
  have a := (H.common_at t).alu rfl rfl rfl rfl rfl (a_eq _ _)
  have b := a.branch (p := 10) rfl rfl rfl (by unfold ind; split_ifs <;> omega)
  have c := b.alu rfl rfl rfl rfl rfl (a_eq _ _)
  have d := c.branch (p := 12) rfl rfl rfl (by unfold ind; split_ifs <;> omega)
  have e := d.alu rfl rfl rfl rfl rfl (a_ne _ _)
  refine (e.branch (p := 125) rfl rfl rfl (by rw [ite_eq_right (ind_ne.mpr (by omega))])).sel ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.History
