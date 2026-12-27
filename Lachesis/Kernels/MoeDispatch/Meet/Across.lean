import Kernels.MoeDispatch.Meet.Early
import Kernels.MoeDispatch.Combine.Select

/-! # Before reading the maps

Combine's first CTA barrier has a fixed position in the meeting
sequence regardless of how long its lanes take to reach it. Project
the prefix through the output-pointer load before using any fact
about what later loads read. -/

namespace Lachesis.Dispatch.History
open Front Meet Combine

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

private theorem initial_bar (P : H.Prefix t (fun _ => True)) (hc : t.1.val/8%6 = 5) :
    Scheduled (fun _ _ _ => Site.combineBar) (· < 1) P := by
  obtain ⟨p⟩ := prelude P (fun _ _ _ _ => trivial) hc
  obtain ⟨y,w⟩ := p.front.resume.barSync (H.combine_text t hc) rfl rfl (fun _ _ _ _ _ _ => trivial)
  apply segment (p.front.join w)
  intro j hj
  obtain rfl : j = 0 := by omega
  have eq := (w.path.record (List.mem_singleton_self _)).2.2
  exact ⟨_,Nat.lt_succ_self _,barrier_slot eq rfl⟩

theorem across_bar (present : ∀ t, H.Present t) (t : S.Thread) (hc : t.1.val/8%6 = 5)
    (P : H.Prefix t (fun _ => True)) :
    ∀ i < barAt t.2.1.val t.2.2.val (entry t.1.val+14) + 5,
      i < (H.runs t).length → i < P.cut := by
  intro i hi issued
  by_contra! le
  have short := le.trans_lt issued
  obtain ⟨live,l,o,a,off⟩ := cut_offer (P := P) (present t) short
  apply short.ne
  apply unrestricted present P (sites := fun _ _ _ => Site.combineBar)
    (cap := (· < 1)) (fun _ _ => Nat.lt_of_le_of_lt)
    (fun _ h Q => initial_bar Q (by rw [h]; exact hc))
  obtain ⟨p⟩ := prelude P (fun _ _ _ _ => trivial) hc
  have h := H.combine_text t hc
  by_cases hn : C.rows (t.1.val/48) (t.1.val%8) = 0
  · have start := p.front.resume
    rw [hn] at start
    obtain ⟨_,q⟩ := empty h (fun _ _ _ _ _ _ => trivial) start
    have w := p.front.join q
    apply below w _ off
    rcases (P.upper w).lt_or_eq with h|h
    · exact h
    apply False.elim
    apply live
    rw [Exited,h,w.here.pc,List.getElem?_eq_none (by omega)]
  obtain ⟨_,q⟩ := Combine.select H h (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    hc rfl rfl hn (H.combine_dims t hc).2 p.front.resume
  exact below (p.front.join q) (le.trans_lt hi) off

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.across_bar
