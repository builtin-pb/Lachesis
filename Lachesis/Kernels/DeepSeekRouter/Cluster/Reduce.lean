import Kernels.DeepSeekRouter.Cluster.SurveyData
import Kernels.DeepSeekRouter.Cluster.Peers
import Kernels.DeepSeekRouter.Cluster.Values

/-! # Prefix by rank and full count

These sums also describe the loose path. A bad reply can wrap an addition.
With the histogram values, the sum of all counts for an expert is at most
2048 and the register sum is exact. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

theorem rankEq {x y : Nat} (hx : x < 8) (hy : y < 8) :
    AluOp.apply (.setp .eq 32 true) [x,y] = ind (x = y) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small (x := x) (by omega),
    toInt_small (x := y) (by omega),ind]

theorem selectRank (h : Nat → Nat) (x n : Nat) :
    AluOp.apply .selp
      [partialSum h (n+1),partialSum h (if x ≤ n then x else 0),ind (x = n+1)] =
        partialSum h (if x ≤ n+1 then x else 0) := by
  rw [a_sel_ind]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem lastRank (h : Nat → Nat) {x : Nat} (hx : x < 8) :
    AluOp.apply .selp [partialSum h 7,partialSum h (if x ≤ 6 then x else 0),ind (x = 7)] =
      partialSum h x := by
  have hs := selectRank h x 6
  rw [ite_eq_left (show x ≤ 6+1 by omega)] at hs
  exact hs

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem reduceRanks (H : History g S A B) (ht : t.1.val = 1)
    (d : Contribution) (u : Nat → Word) (p : Segment T i i 978 4 2 (peersRegs A.ℓ t d u 8) []) :
    Segment T i (i+22) 1000 4 2 (totals t A.ℓ d (histograms A.ℓ u)) [] := by
  have hw := text H ht
  have hr := (limits H ht).1
  let h := histograms A.ℓ u
  have p := p.alu (ns := [rank t]) (w := rank t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,1]) (w := ind (rank t = 1)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 1,0,ind (rank t = 1)])
    (w := partialSum h (if rank t ≤ 1 then rank t else 0)) hw rfl rfl rfl rfl rfl (by have h0 := selectRank h (rank t) 0; rw [show (if rank t ≤ 0 then rank t else 0) = 0 by split <;> omega] at h0; exact h0)
  have p := p.alu (ns := [h 1,partialSum h 1]) (w := partialSum h 2) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,2]) (w := ind (rank t = 2)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 2,partialSum h (if rank t ≤ 1 then rank t else 0),ind (rank t = 2)])
    (w := partialSum h (if rank t ≤ 2 then rank t else 0)) hw rfl rfl rfl rfl rfl (selectRank h (rank t) 1)
  have p := p.alu (ns := [h 2,partialSum h 2]) (w := partialSum h 3) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,3]) (w := ind (rank t = 3)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 3,partialSum h (if rank t ≤ 2 then rank t else 0),ind (rank t = 3)])
    (w := partialSum h (if rank t ≤ 3 then rank t else 0)) hw rfl rfl rfl rfl rfl (selectRank h (rank t) 2)
  have p := p.alu (ns := [h 3,partialSum h 3]) (w := partialSum h 4) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,4]) (w := ind (rank t = 4)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 4,partialSum h (if rank t ≤ 3 then rank t else 0),ind (rank t = 4)])
    (w := partialSum h (if rank t ≤ 4 then rank t else 0)) hw rfl rfl rfl rfl rfl (selectRank h (rank t) 3)
  have p := p.alu (ns := [h 4,partialSum h 4]) (w := partialSum h 5) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,5]) (w := ind (rank t = 5)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 5,partialSum h (if rank t ≤ 4 then rank t else 0),ind (rank t = 5)])
    (w := partialSum h (if rank t ≤ 5 then rank t else 0)) hw rfl rfl rfl rfl rfl (selectRank h (rank t) 4)
  have p := p.alu (ns := [h 5,partialSum h 5]) (w := partialSum h 6) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,6]) (w := ind (rank t = 6)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 6,partialSum h (if rank t ≤ 5 then rank t else 0),ind (rank t = 6)])
    (w := partialSum h (if rank t ≤ 6 then rank t else 0)) hw rfl rfl rfl rfl rfl (selectRank h (rank t) 5)
  have p := p.alu (ns := [h 6,partialSum h 6]) (w := partialSum h 7) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,7]) (w := ind (rank t = 7)) hw rfl rfl rfl rfl rfl
    (rankEq hr (by decide))
  have p := p.alu (ns := [partialSum h 7,partialSum h (if rank t ≤ 6 then rank t else 0),ind (rank t = 7)])
    (w := partialSum h (rank t)) hw rfl rfl rfl rfl rfl (lastRank h hr)
  have p := p.alu (ns := [h 7,partialSum h 7]) (w := partialSum h 8) hw rfl rfl rfl rfl rfl rfl
  refine p.keep _ ?_
  by_cases act : slot t < 8*rows A.ℓ <;>
    simp only [totals,peersRegs,Contribution.retained,act,↓reduceIte] <;>
    repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
