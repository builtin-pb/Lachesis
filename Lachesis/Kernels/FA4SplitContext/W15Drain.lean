import Kernels.FA4SplitContext.W15All

/-! # Accounting for all 512 arrivals at the empty word -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a}

theorem returned_all (F : Frame H) (D : Domains H) (G : Setup H)
    (R : Returns H) (ht : t.1.val = 1) :
    (arrivals H t.2.1.val true).card = 512 ↔
      ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = t.2.1.val → ∃ e, Return H u e := by
  rw [(empty_count F D G R t.2.1.val).2]
  constructor
  · intro all u hu ux
    obtain ⟨s,hs,sx,sid,ret⟩ := all _ (Tile.limits H hu).2
    exact (AllReduce.thread_ext (hs.trans hu.symm) (sx.trans ux.symm) sid) ▸ ret
  intro all l small
  obtain ⟨u,hu,ux,uid⟩ := at_lane H ht small
  exact ⟨u,hu,ux,uid,all u hu ux⟩

theorem drained (D : Domains σ.H) (G : Setup σ.H) (R : Returns σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (warp : t.2.2.val/32 = 15) (ready : Adjusting σ t)
    (all : t.2.1.val < c.tickets c.batch →
      ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = t.2.1.val → u.2.2.val/32 ≠ 15 →
      ∃ e, Return σ.H u e) : σ.Finished t := by

  refine (settled D G R rnd ht warp ready).2 ?_
  intro work
  refine (returned_all σ.frame D G R ht).mpr ?_
  intro u hu ux
  by_cases uw : u.2.2.val/32 = 15
  · exact ((settled D G R rnd hu uw (ready.of_same ht warp hu ux uw)).1 (ux.symm ▸ work)).2
  exact all work u hu ux uw

theorem after_peers (D : Domains σ.H) (G : Setup σ.H) (R : Returns σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (warp : t.2.2.val/32 = 15) (ready : Adjusting σ t)
    (all : t.2.1.val < c.tickets c.batch →
      ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = t.2.1.val → u.2.2.val/32 ≠ 15 →
      σ.Finished u) : σ.Finished t := by
  refine drained D G R rnd ht warp ready ?_
  intro work u hu ux uw
  exact R.issued u hu uw (ux.symm ▸ work) (all work u hu ux uw)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.after_peers
