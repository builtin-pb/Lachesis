import Kernels.MoeDispatch.Done.Arrival

/-! # Counting blocks, including partially completed dispatches

The map from increments to blocks is injective even if a lane is
pending elsewhere. It is onto as soon as the count reaches the number
of rows. At a zero-row rank its domain and codomain are both empty.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Exchange Classical Finset
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r : Nat} {e f : H.E} (B : D.Counter) (hr : r < 8)
include B hr

private theorem image_eq (j : Nat) :
    (adds H j r At.done .release).image (fun a => (H.X.ctaOf a).2) ⊆ range (C.rows j r) ∧
    ((adds H j r At.done .release).image (fun a => (H.X.ctaOf a).2)).card =
      (adds H j r At.done .release).card := by
  constructor
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨t,hk,idx,lane,live,at_⟩ := B.from_block hr (mem_adds.mp ha)
    have pos := (arrival (D := D) (hk := hk) hr idx lane live at_).2.2
    have bound := (H.kernel_dims t hk).1
    rw [show t.1.val/48 = j by unfold Dispatch.launch at idx; omega,
      show t.1.val%8 = r by unfold Dispatch.launch at idx; omega] at bound
    rw [pos,mem_range]
    dsimp only
    omega
  apply card_image_of_injOn
  intro e he f hf eq
  obtain ⟨t,hk,idx,lane,live,at_⟩ := B.from_block hr (mem_adds.mp he)
  obtain ⟨u,ok,iu,first,_,step⟩ := B.from_block hr (mem_adds.mp hf)
  change (H.X.ctaOf e).2 = (H.X.ctaOf f).2 at eq
  rw [(arrival (D := D) (hk := hk) hr idx lane live at_).2.2,
    (arrival (D := D) (hk := ok) hr iu first live step).2.2] at eq
  obtain rfl : t = u := thread_ext (idx.trans iu.symm) eq (lane.trans first.symm)
  have alive : C.rows (t.1.val/48) (t.1.val%8) ≠ 0 := by
    rw [show t.1.val/48 = j by unfold Dispatch.launch at idx; omega,
      show t.1.val%8 = r by unfold Dispatch.launch at idx; omega]
    exact live
  have word := Finish.done_at (D.plan t hk).post.path lane alive
  exact at_.once step (D.aligned t hk)
    (x := .acc ⟨heapBytes t.1.val (t.1.val%8) At.done 4,
      .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4)
        (some .ret) ((D.plan t hk).last.bid.done.told.own 0)⟩) (by rw [Send.Plan.triggerAt,word]; rfl)

theorem size (j : Nat) : (adds H j r At.done .release).card ≤ C.rows j r := by
  obtain ⟨sub,eq⟩ := B.image_eq hr j
  simpa only [eq,card_range] using card_le_card sub

theorem for_all (hj : j < C.count)
    (all : ∀ t hk, t.1.val = Dispatch.launch j 1 r → t.2.2.val = 0 →
      C.rows j r ≠ 0 → D.Arrived t hk) :
    (adds H j r At.done .release).card = C.rows j r := by
  obtain ⟨sub,eq⟩ := B.image_eq hr j
  have cover : range (C.rows j r) ⊆
      (adds H j r At.done .release).image (fun e => (H.X.ctaOf e).2) := by
    intro x h
    have hx := mem_range.mp h
    obtain ⟨t,idx,block,lane⟩ := H.contract.lane hj (s := 1) (by decide) hr (x := x) (u := 0)
      (by change x < max (C.rows j r) 1; omega) (by change 0 < 256; decide)
    have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
    obtain ⟨e,he⟩ := all t hk idx lane (by omega)
    obtain ⟨inc,_,cta⟩ := arrival (D := D) (hk := hk) hr idx lane (by omega) he
    exact mem_image.mpr ⟨e,mem_adds.mpr inc,by rw [cta]; exact block⟩
  rw [← eq,Subset.antisymm sub cover,card_range]

theorem represented {z : Nat} (hz : z < C.rows j r)
    (full : (adds H j r At.done .release).card = C.rows j r) :
    ∃ t : S.Thread, ∃ hk, t.1.val = Dispatch.launch j 1 r ∧ t.2.1.val = z ∧
      t.2.2.val = 0 ∧ D.Arrived t hk := by
  obtain ⟨sub,eq⟩ := B.image_eq hr j
  have same := eq_of_subset_of_card_le sub (by rw [eq,full,card_range])
  obtain ⟨e,he,cta⟩ := mem_image.mp (same.symm ▸ mem_range.mpr hz :
    z ∈ (adds H j r At.done .release).image (fun e => (H.X.ctaOf e).2))
  obtain ⟨t,hk,idx,lane,live,step⟩ := B.from_block hr (mem_adds.mp he)
  rw [(arrival (D := D) (hk := hk) hr idx lane live step).2.2] at cta
  exact ⟨t,hk,idx,cta,lane,e,step⟩

theorem done_leaves (hj : j < C.count)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 0 r → ∃ q k e, H.X.ev e = .own t q k .exit)
    (all : ∀ t hk, t.1.val = Dispatch.launch j 1 r → t.2.2.val = 0 →
      C.rows j r ≠ 0 → D.Arrived t hk) :
    leaves H.X j r At.done (C.rows j r) := by
  have cap := (H.contract.valid.step j hj).2
  have small := (cap.2.1 r hr).trans (cap.1.trans H.contract.valid.room)
  have final := (B.doneWord hr).leaves hj exits
  rwa [B.for_all hr hj all,Nat.mod_eq_of_lt (show C.rows j r < 2^32 by omega)] at final

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.done_leaves
