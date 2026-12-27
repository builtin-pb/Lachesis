import Kernels.DeepSeekRouter.Cluster.FinalScan
import Kernels.DeepSeekRouter.Cluster.Tiles
import Kernels.DeepSeekRouter.Cluster.Loose
import Kernels.DeepSeekRouter.Cluster.Positions

/-! # Precise passage through the tile loop

Given the actual histogram, shuffle and shared vector replies, the loop
finishes and its writes have exactly the tile and padding ranges. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {d : Contribution} {s : Sheet} {V : Values A.ℓ}

theorem tileAt_bound (t : S.Thread) (k : KLaunch) (d : Contribution) :
    tileAt t k d ≤ 512 := by
  have h : readAt t k d ≤ 88 := by
    unfold readAt Contribution.arrived Contribution.afterAtom
    split_ifs <;> omega
  have := (peer_bounds k (readAt t k d) 8).2
  unfold tileAt vectorAt warpGate totalAt shufflesAt releaseAt
  split <;> omega

theorem preciseTiles (H : History g S A B) (ht : t.1.val = 1)
    (ok : s.Exact t V) (good : s.Good t A.ℓ allow)
    (p : Segment T (tileAt t A.ℓ d) (tileAt t A.ℓ d) 1070 11 3
      ((830,rank t)::s.regs t A.ℓ d) []) :
    ∃ j ys, TileFacts t A.ℓ (upTo A.ℓ V.expert (tid t)) (count A.ℓ V.expert (tid t)) ys ∧ j+128 ≤ 2^26 ∧
      Segment T (tileAt t A.ℓ d) j 1532 11 3 (s.regs t A.ℓ d) ys := by
  have e := (limits H ht).2
  have hc : partialSum (s.hist A.ℓ) 8 ≤ 2048 := by
    rw [ok.count H ht]
    have := V.count_bound (tid t)
    have := H.contract.tokens
    omega
  have fits : s.start t A.ℓ + rounded A.ℓ (partialSum (s.hist A.ℓ) 8) ≤ capacity A.ℓ := by
    rw [ok.start H ht good,ok.count H ht,rounded_exact H.contract,← V.up_succ]
    exact V.up_bound e
  obtain ⟨j,ys,done,time,q⟩ := tiles H ht hc fits p
  rw [ok.start H ht good,ok.count H ht] at done
  exact ⟨j,ys,done,by have := tileAt_bound t A.ℓ d; omega,q⟩

theorem strong (H : History g S A B) (ht : t.1.val = 1)
    (ad : Meetings (S := S) t allow) (ok : s.Exact t V) (good : s.Good t A.ℓ allow)
    (p : Segment T (d.arrived t A.ℓ) (tileAt t A.ℓ d) 1070 11 3
      ((830,rank t)::s.regs t A.ℓ d) (s.events t A.ℓ d)) :
    ∃ (j : Nat) (ys : Events) (z : Suffix), TileFacts t A.ℓ (upTo A.ℓ V.expert (tid t))
      (count A.ℓ V.expert (tid t)) ys ∧ j+128 ≤ 2^26 ∧
      z.Good t A.ℓ d allow ∧
      Segment T (tileAt t A.ℓ d) j 1532 11 3 (s.regs t A.ℓ d) ys ∧
      T.Walk j (endAt t A.ℓ d j) (S.prog.env t).code.length (counterMeet t + 3) []
        (z.events t A.ℓ d s j) := by
  obtain ⟨j,ys,done,time,q⟩ := preciseTiles H ht ok good p.resume
  obtain ⟨z,hz,w⟩ := suffix H ht ad.toGates ad.election d s q.resume
  exact ⟨j,ys,z,done,time,hz,q,w⟩

end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.strong
