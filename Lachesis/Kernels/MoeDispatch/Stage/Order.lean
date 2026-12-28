import Kernels.MoeDispatch.Stage.Unique

/-! # Ordering every conflicting access to a return byte -/

namespace Lachesis.Dispatch.RowWrites
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {q z : Nat} {e f : H.E}
    (W : RowWrites F) (hq : q < 8)
    (lo : At.contributions C.capacity ≤ z) (hi : z < At.size C.capacity)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte q z))
include W hq lo hi wr ni hit

/-- Private to a rank, and a single owner in each call. -/
theorem output_le (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte q z))
    (le : H.X.launchAt e/48 ≤ H.X.launchAt f/48) :
    e = f ∨ (e ≠ f ∧ H.X.Cause e f) := by
  rcases le.eq_or_lt with eq|lt
  · have a := W.producer hq lo hi wr ni hit
    rw [eq] at a
    exact .inl (a.once hq (W.producer hq lo hi wf nf hf))
  obtain ⟨t,_,_,_,_,he,rt,_⟩ := W.output hq lo hi wr ni hit
  obtain ⟨u,_,_,_,_,ev,ru,_⟩ := W.output hq lo hi wf nf hf
  rw [H.own_launch he,H.own_launch ev] at lt
  have th : H.X.thOf e = some t := by simp [thOf,he]
  have uh : H.X.thOf f = some u := by simp [thOf,ev]
  have before : t.1.val < u.1.val := by omega
  exact .inr ⟨H.prior_ne th uh before,H.stream_cause th uh before (rt.trans ru.symm)
    (.inl lt) (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev)⟩

theorem output_order (wf : H.X.Writes f) (nf : ¬H.X.IsInit f) (hf : H.X.In f (byte q z))
    (ne : e ≠ f) : H.X.Cause e f ∨ H.X.Cause f e := by
  rcases le_total (H.X.launchAt e/48) (H.X.launchAt f/48) with le|le
  · exact .inl (((W.output_le hq lo hi wr ni hit wf nf hf le).resolve_left ne).2)
  exact .inr (((W.output_le hq lo hi wf nf hf wr ni hit le).resolve_left ne.symm).2)

theorem output_read {j r i k} {t : S.Thread} {fp v}
    (U : Fences F)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hr : r < 8) (idx : t.1.val = launch j 5 r)
    (ev : H.X.ev f = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩))
    (heard : Heard F (2*j+1) q r f) :
    (H.X.launchAt e/48 ≤ j → e ≠ f ∧ H.X.Cause e f) ∧
    (j < H.X.launchAt e/48 → H.X.Cause f e) := by
  obtain ⟨u,_,_,_,_,he,ru,stage⟩ := W.output hq lo hi wr ni hit
  rw [H.own_launch he]
  have tu : H.X.thOf e = some u := by simp [thOf,he]
  have tt : H.X.thOf f = some t := by simp [thOf,ev]
  have plain : H.X.Plain f := by simp [Plain,tcgen05,issueOf,ev]
  have uk : u.1.val/8%6 = 3 ∨ u.1.val/8%6 = 4 := stage.imp And.left And.left
  have rt : t.1.val%8 = r := by unfold launch at idx; omega
  constructor
  · intro le
    have ne := H.prior_ne tu tt (by unfold launch at idx; omega)
    refine ⟨ne,.inl ?_⟩
    rcases le.eq_or_lt with eq|lt
    · refine F.returned plansT hq hr he ?_ heard (proxy_own ev) ne
      rcases stage with ⟨hk,_⟩|⟨hk,act⟩
      · left; unfold launch; omega
      exact .inr ⟨by unfold launch; omega,act⟩
    exact U.reuse (j := u.1.val/48) hq hr tu ru (by unfold launch; omega) tt rt
      (by unfold launch at idx ⊢; omega) plain (proxy_own he) (proxy_own ev) ne
  intro lt
  exact .inl (U.reuse_return (j := u.1.val/48) hr hq tt rt
    (by unfold launch at idx; omega) tu ru (by unfold launch; omega)
    (by simp [Plain,tcgen05,issueOf,he]) (proxy_own ev) (proxy_own he)
    (H.prior_ne tt tu (by unfold launch at idx; omega)))

end Lachesis.Dispatch.RowWrites

#print axioms Lachesis.Dispatch.RowWrites.output_order
