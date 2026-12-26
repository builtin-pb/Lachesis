import Kernels.TopkMask.LaneMarks

/-! # Every non-increment store of the counter follows a winning mark -/

namespace Lachesis.TopkMask.History.FinalMarks
open Front Exec
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw fp : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    (M : H.FinalMarks κ g T F A phase cta N)

include M in
theorem reset (clean : ¬H.X.Failed) (releases : H.Releases κ g T F A) (small : 3*N ≤ 318)
    (source : raw = (List.range 4).map fun b => (some κ.val,.heap 0 (3104*g+3080+b)))
    (address : fp = (List.range 4).map fun b => (none,.heap 0 (3104*g+3080+b))) :
    ∀ w l, Store H.X κ.val w l → l ∈ fp → w ∉ A →
      (∃ t : S.Thread, t.1 = κ ∧ ∃ q i, H.X.ev w =
        .own t q i (.acc ⟨raw,.write (.strong .release .gpu) 0⟩)) ∧
      ∃ a ∈ A, H.X.Cause a w ∧
        ∀ B ⊆ A, Counter H.X fp B → a ∈ B → H.X.rv a = .num (3*N-1) := by
  intro w l st hl nw
  rw [address] at hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  obtain ⟨t,ht,wr⟩ := H.layout.word (κ := κ) (a := 0) (o := 3104*g+3080)
    (by decide) (by omega) (List.mem_range.mp hi) st
  obtain ⟨hg,lead,clear,he⟩ := releases t w ht wr nw
  obtain ⟨a,mem,ha,_,ticket⟩ := M.elected clean small ht hg rfl rfl lead he
    (by rw [(F t).flagPos_eq,ite_eq_left lead]; decide) clear
  refine ⟨⟨t,ht,(t,(T t).path.pos ((T t).seq.endPos+12)),0,?_⟩,a,mem,?_,fun B _ C h => ticket fp B C h⟩
  · rw [stateWord,hg,congrArg Fin.val ht,←source] at he
    exact he
  · unfold Trace.Finish.markEvent at ha
    exact H.ok.po_acc_cause (H.po ha he (.inl ((T t).path.inc (by omega)))) ha he
      (state_basic ha).2 (state_basic he).2 (by rw [address_own ha,address_own he]; rfl)

end Lachesis.TopkMask.History.FinalMarks
#print axioms Lachesis.TopkMask.History.FinalMarks.reset
