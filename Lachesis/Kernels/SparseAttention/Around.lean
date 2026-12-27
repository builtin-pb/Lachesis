import Kernels.SparseAttention.Permit
import Kernels.SparseAttention.FoundBar

/-! # Warp two can reach no other barrier before the CTA joins -/

namespace Lachesis.SparseAttention.History
open Front Lachesis.Flow Warp
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {j n i : Nat} {r : Rec}

theorem edge (lo : 119 ≤ (H.st t i).pc) (hi : (H.st t i).pc < 125)
    (later : i+1 < (H.runs t).length) :
    120 ≤ (H.st t (i+1)).pc ∧ (H.st t (i+1)).pc ≤ 125 := by
  have step := (H.st_tape t).next (List.getElem?_eq_getElem (i := i) (by omega))
  have next := (H.st_tape t).next (List.getElem?_eq_getElem later)
  have h := (Shield.next_goes H.setup next).1
  rcases (Shield.next_goes H.setup step).2.2 with he|⟨he,_⟩|⟨p,g,hp,he,_⟩
  · omega
  · omega
  · have cases' : (H.st t i).pc = 119 ∨ (H.st t i).pc = 120 ∨ (H.st t i).pc = 121 ∨
        (H.st t i).pc = 122 ∨ (H.st t i).pc = 123 ∨ (H.st t i).pc = 124 := by omega
    rcases cases' with e|e|e|e|e|e <;> rw [e] at hp <;>
      cases hp <;> omega

theorem Target.at125 (goal : H.Target t n r) (le : 8 ≤ j) (hj : j ≤ n)
    (pc : (H.st t j).pc = 125) (empty : H.notices t j = [])
    (none : bank t = []) :
    H.InPlace t n r := by
  have len := (List.getElem?_eq_some_iff.mp goal.at_).1
  have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
  have pra := goal.past.mono hj
  have pre (i : Nat) (_ : 8 ≤ i) (lt : i < j) : (H.st t i).pc < 126 := by
    by_contra! lo
    have := later lo lt.le (show j ≤ (H.runs t).length by omega)
    omega
  have kn := (retain le pre pra (by omega)).2
  have lc := H.monotone le (show j ≤ (H.runs t).length by omega)
  have c := ((H.common_at t).state (by omega) (pra.mono le)).mt
  have hm : 2 ≤ (H.st t j).meets := by omega
  obtain ⟨u,e,_,last⟩ := start_meeting hr ⟨pc,rfl,kn,trivial⟩
  rcases at_bar e with ⟨_,e⟩|⟨quiet,bad⟩
  · have ent : H.Entered t j := ⟨_,_,hm,hr.trans (congrArg some e)⟩
    have bound := ent.start_le
    have early := goal.early
    obtain rfl : j = n := by omega
    refine .inr (.inr ⟨_,u,hm,by rw [none,empty]; rfl,?_⟩)
    exact (Option.some.inj (goal.at_.symm.trans hr)).trans e
  · rcases hj.lt_or_eq with lt|rfl
    · have hv := (H.st_tape t).next (List.getElem?_eq_getElem (l := H.runs t) (i := j+1) (by omega))
      have := (Shield.next_goes H.setup hv).1
      have := last bad
      omega
    · rw [← Option.some.inj (goal.at_.symm.trans hr)] at quiet
      exact (goal.hit quiet).elim

theorem Target.tail (goal : H.Target t n r) (none : bank t = []) (le : 8 ≤ j) (hj : j ≤ n)
    (lo : 120 ≤ (H.st t j).pc) (hi : (H.st t j).pc ≤ 125)
    (empty : H.notices t j = []) :
    H.InPlace t n r := by
  generalize e : n - j = gap
  induction gap generalizing j with
  | zero =>
    obtain rfl : j = n := by omega
    rcases hi.lt_or_eq with lt|eq
    · exact .inl (permit_next H.setup lo lt ((H.st_tape t).next goal.at_))
    · exact goal.at125 le hj eq empty none
  | succ gap ih =>
    rcases hi.lt_or_eq with lt|eq
    · have len := (List.getElem?_eq_some_iff.mp goal.at_).1
      have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
      have q := permit_next H.setup lo lt ((H.st_tape t).next hr)
      obtain ⟨hl,hu⟩ := edge (by omega) lt (by omega)
      exact ih (j := j+1) (by omega) (by omega) hl hu ((notices_same hr q).trans empty) (by omega)
    · exact goal.at125 le hj eq empty none

end Lachesis.SparseAttention.History
