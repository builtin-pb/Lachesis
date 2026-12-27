import Kernels.SparseAttention.Identity

/-! # The prologue preserves the routing registers

All branches on lines 8 through 125 remain within this segment.
The first proceeding step after 125 is the CTA's handoff to the body. -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j m : Nat} {r : Rec}

theorem offer_site {l o ins} (hr : (H.runs t)[i]? = some r) (hx : MeetR r l o ins) :
    o.site = (H.st t i).pc := by
  rcases (H.st_tape t).next hr with hv | hf
  · obtain ⟨_,_,_,h⟩ := stepFacts hv
    exact (h.meet _ _ _ hx).2.2.2.1
  generalize H.st t (i+1) = z at hf
  cases hf with
  | error => simp [MeetR,fail_at] at hx
  | unset _ _ _ hv =>
    obtain ⟨_,_,_,h⟩ := stepFacts hv
    simp only [MeetR,fail_at] at hx
    obtain ⟨p,q,hm|hm⟩ := hx
    · exact (h.meet l o ins ⟨p,q,hm⟩).2.2.2.1
    · cases hm.2.2

private def fixed (p : Nat) (l : Flow.Line) : Bool :=
  Nat.blt p 8 || ((Instr.dsts l.2).all (fun x => Nat.blt 11 x) &&
    match l.2 with
    | .bra j => Nat.ble 8 j && Nat.ble j 125
    | _ => true)

private theorem retained : (List.range 126).all (fun p => fixed p (line p)) := by decide +kernel

private theorem reg_le {x v : Nat} (h : (common t).lookup x = some v) : x ≤ 11 := by
  by_contra! hx
  simp [common,startRegs,List.lookup_cons,beq_eq_false_iff_ne.mpr (show x ≠ 0 by omega),
    beq_eq_false_iff_ne.mpr (show x ≠ 1 by omega),beq_eq_false_iff_ne.mpr (show x ≠ 2 by omega),
    beq_eq_false_iff_ne.mpr (show x ≠ 3 by omega),beq_eq_false_iff_ne.mpr (show x ≠ 4 by omega),
    beq_eq_false_iff_ne.mpr (show x ≠ 5 by omega),beq_eq_false_iff_ne.mpr (show x ≠ 6 by omega),
    beq_eq_false_iff_ne.mpr (show x ≠ 7 by omega),beq_eq_false_iff_ne.mpr (show x ≠ 9 by omega),
    beq_eq_false_iff_ne.mpr (show x ≠ 10 by omega),beq_eq_false_iff_ne.mpr (show x ≠ 11 by omega)] at h

theorem retain (start : 8 ≤ i) (prior : ∀ j, 8 ≤ j → j < i → (H.st t j).pc < 126)
    (here : H.Past t i) (len : i ≤ (H.runs t).length) :
    8 ≤ (H.st t i).pc ∧ Knows (H.st t i) (common t) := by
  induction i, start using Nat.le_induction with
  | base =>
    have hs := (H.common_at t).state len here
    exact ⟨hs.pc.ge,hs.kn⟩
  | succ j le ih =>
    obtain ⟨low,know⟩ := ih (fun i hi hj => prior i hi (by omega)) (here.mono (by omega)) (by omega)
    have hj := prior j le (by omega)
    have test := List.all_eq_true.mp retained _ (List.mem_range.mpr hj)
    rw [fixed,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq] at test
    obtain ⟨hd,hb⟩ := test.resolve_left (by omega)
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    obtain ⟨_,kept,move⟩ := Shield.next_goes H.setup ((H.st_tape t).next hr)
    constructor
    · rcases move with e|⟨e,_⟩|⟨j,g,h,e,_⟩
      · omega
      · omega
      · rw [h] at hb
        exact e.symm ▸ Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hb).1
    · intro x v hv
      rw [kept]
      · exact know hv
      · intro h
        have := Nat.blt_eq.mp (List.all_eq_true.mp hd x h)
        have := reg_le hv
        omega

end Lachesis.SparseAttention.History
