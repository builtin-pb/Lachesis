import Kernels.MoeDispatch.Meet.Early
import Kernels.MoeDispatch.Combine.Select

/-! # Through the output pointer

The exchange and empty-rank test precede every collective. Thus a
refused meeting cannot truncate the projection through selection. -/

namespace Lachesis.Dispatch.History
open Front Meet Combine

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

theorem through_selection (present : H.Present t) (hc : t.1.val/8%6 = 5)
    (P : H.Prefix t (fun _ => True)) :
    ∀ i < checkAt t.2.1.val t.2.2.val (entry t.1.val+14) + 5,
      i < (H.runs t).length → i < P.cut := by
  intro i hi issued
  by_contra! le
  have short := le.trans_lt issued
  obtain ⟨live,l,o,a,off⟩ := cut_offer (P := P) present short
  apply Nat.not_lt_zero (P.state P.cut).meets
  obtain ⟨p⟩ := prelude P (fun _ _ _ _ => trivial) hc
  have h := H.combine_text t hc
  by_cases hn : C.rows (t.1.val/48) (t.1.val%8) = 0
  · have start := p.front.resume
    rw [hn] at start
    have q := empty h start
    have w := p.front.join q
    apply below w _ off
    rcases (P.upper w).lt_or_eq with h|h
    · exact h
    apply False.elim
    apply live
    rw [Exited,h,w.here.pc,List.getElem?_eq_none (by omega)]
  have q := Combine.select H h (fun _ _ _ _ => trivial)
    hc rfl rfl hn (H.combine_dims t hc).2 p.front.resume
  exact below (p.front.join q) (le.trans_lt hi) off

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.through_selection
