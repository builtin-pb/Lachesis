import Kernels.MoeDispatch.Exchange.Flags

/-! # A poll takes one four-byte announcement, or all initial bytes -/

namespace Lachesis.Dispatch.Exchange.Flags
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H)
  {i j s r : Nat} {w e : H.E} {l : Option Nat × Loc}

theorem origin (hs : s < 8) (hr : r < 8) (he : F.poll i s r e)
    (rf : H.X.rf w l e) (ni : ¬H.X.IsInit w) :
    ∃ j, j%2 = i%2 ∧ F.sent j s r w := by
  obtain ⟨wr,_,wl,el⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,F.poll_fp hr he] at el
  exact F.writes hs hr el wr ni wl

theorem whole (hs : s < 8) (hr : r < 8) (he : F.poll i s r e)
    (hw : F.sent j s r w) (par : j%2 = i%2) (rf : H.X.rf w l e) :
    H.X.ReadsFrom w e ∧ tag C.before j = tag C.before i := by
  have src : H.X.ReadsFrom w e := by
    refine H.ok.readsFrom rf (F.strong hr hw he par).atomic ?_
    intro z b hz
    by_cases ini : H.X.IsInit z
    · exact .inl ini
    obtain ⟨k,hk,posted⟩ := F.origin hs hr he hz ini
    exact .inr (.inl (F.strong hr posted he hk).atomic)
  have fp := F.post_fp hr hw
  rw [same par] at fp
  have fr := F.poll_fp hr he
  have rv := H.ok.rv_eq (F.read he).1 src.2 (fp.trans fr.symm)
    (.inr ⟨_,8,(F.post hw).2.2, by rw [fr]; exact AllReduce.globalBytes.eight H.graph, by
      rw [fr,AllReduce.globalBytes.length]; exact tag_lt _ _⟩)
  exact ⟨src,F.value he (tag_lt _ _) (rv.trans (F.post hw).2.2)⟩

theorem source (hs : s < 8) (hr : r < 8) (he : F.poll i s r e) :
    (2 ≤ i ∧ ∀ w l, H.X.rf w l e → H.X.IsInit w) ∨
    ∃ j w, j%2 = i%2 ∧ F.sent j s r w ∧ H.X.ReadsFrom w e ∧ tag C.before j = tag C.before i := by
  by_cases init : ∀ w l, H.X.rf w l e → H.X.IsInit w
  · refine .inl ⟨le_of_not_gt fun first => ?_,init⟩
    have eq : S.init = C.init := by rw [H.contract.program]; rfl
    have rv := read_first eq H.graph H.ok hr hs (F.read he).1 (F.poll_fp hr he) init
    exact initial_ne first (F.value he (by unfold initially; split <;> apply Nat.mod_lt <;> decide) rv)
  push Not at init
  obtain ⟨w,l,rf,ni⟩ := init
  obtain ⟨j,par,hw⟩ := F.origin hs hr he rf ni
  exact .inr ⟨j,w,par,hw,F.whole hs hr he hw par rf⟩

end Lachesis.Dispatch.Exchange.Flags
