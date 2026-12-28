import Kernels.SpeculativeTree.PhaseByte
import Kernels.SpeculativeTree.FinalSharedAccess

/-! # Byte intervals for the final shared publications -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow FinalShared
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3=2)
  {s z : State} {r : Record} {κ b o pc p : Nat} {name : String} {l : Location}

def footprint (i : Instr Reg) : Option (Src Reg × Nat) :=
  match i with
  | .st _ (.sp .shared) k a xs => some (a,xs.length*k)
  | .atom _ (.sp .shared) k _ _ a _ => some (a,k)
  | _ => none

theorem position {i : Instr Reg} {a : Src Reg} {width : Nat}
    (hc : (S.prog.env t).code[s.pc]? = some (none,i))
    (hi : footprint i = some (a,width))
    (ha : s.val (S.prog.env t) a = some p)
    (val : Valid (S.prog.env t) s r z) (hw : Written r l) :
    ∃ j < width, (S.prog.env t).locate (.sp .shared) 1 (p+j) = some l := by
  obtain ⟨_,_,h⟩ := valid_line hc val
  unfold footprint at hi
  split at hi
  next _ k _ _ =>
    cases hi
    obtain ⟨q,hq,i,hi,j,hj,h⟩ := store_at h hw
    have hi := Nat.mul_le_mul_right k (show i+1 ≤ _ from hi)
    rw [Nat.succ_mul] at hi
    cases ha.symm.trans hq
    exact ⟨i*k+j,by omega,by rw [←Nat.add_assoc]; exact h⟩
  · cases hi
    simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,hl,_,_,_,_,h⟩ := h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨a,ha,_,hm⟩ := hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,Ev.acc.injEq] at ha
    subst a
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
    obtain ⟨_,_,hl⟩ := hl
    obtain ⟨j,hj,hl⟩ := mapM_mem hl l hm
    exact ⟨j,List.mem_range.mp hj,hl⟩
  · contradiction

def Range (t : S.Thread) (pc κ b : Nat) (name : String) (o : Nat) :=
  κ = t.1.val ∧ b = t.2.1.val ∧ History.Possible pc t.2.2.val name o
include H ht

open private shared_at layout from Kernels.SpeculativeTree.FinalSharedAccess in
private theorem dynamic {p : Nat} (hp : p < 8192)
    (h : (S.prog.env t).locate (.sp .shared) 1 (7184+p) =
      some (some κ,.byte name (some (b,none)) o)) :
    κ = t.1.val ∧ b = t.2.1.val ∧ name = dynName ∧ o = p := by
  rw [shared_at H ht (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout] at h
  simp [show ¬7184+p < 1028 by omega, show ¬7184+p < 1032 by omega,
    show ¬7184+p < 1036 by omega, show ¬7184+p < 3084 by omega,
    show ¬7184+p < 5132 by omega, show ¬7184+p < 7180 by omega] at h
  obtain ⟨_,k,n,c,d⟩ := h
  exact ⟨k.symm,c.symm,n.symm,d.symm⟩

open private shared_at layout from Kernels.SpeculativeTree.FinalSharedAccess in
theorem scalar {j q : Nat} (hq : q < 3) (hj : j < 4)
    (h : (S.prog.env t).locate (.sp .shared) 1 (1024+4*q+j) =
      some (some κ,.byte name (some (b,none)) o)) :
    Range t 145 κ b name o := by
  have hv : (S.prog.env t).locate (.sp .shared) 1 (1024+4*q+j) =
      some (some t.1.val,.byte (scalarName q) (some (t.2.1.val,none)) j) := by
    rw [shared_at H ht (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
    interval_cases q <;> interval_cases j <;> rfl
  cases h.symm.trans hv
  exact ⟨rfl,rfl,.inl ⟨rfl,.inr ⟨_,hq,rfl,hj⟩⟩⟩

theorem dyn_word {w : Nat} {a : Src Reg} (hp : p+w ≤ 8192)
    (hc : (finalText.line s.pc).1 = none)
    (hi : footprint (finalText.line s.pc).2 = some (a,w))
    (ha : s.val (S.prog.env t) a = some (7184+p))
    (hl : s.pc < 681)
    (val : Valid (S.prog.env t) s r z)
    (hw : Written r (some κ,.byte name (some (b,none)) o))
    (good : ∀ j < w, History.Possible pc t.2.2.val dynName (p+j)) :
    Range t pc κ b name o := by
  have line := (H.final_text (t:=t) ht).code (Nat.blt_eq.mpr hl)
  obtain ⟨j,hj,h⟩ := position (i:=(finalText.line s.pc).2)
    (by rw [line,←hc]) hi ha val hw
  rw [Nat.add_assoc] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := dynamic H ht (by omega) h
  exact ⟨rfl,rfl,good j hj⟩
end Lachesis.SpeculativeTree.Phase
