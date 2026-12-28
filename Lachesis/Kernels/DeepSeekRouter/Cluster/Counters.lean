import Kernels.DeepSeekRouter.Cluster.MapEvents
import Kernels.DeepSeekRouter.Cluster.Offsets
import Kernels.DeepSeekRouter.Cluster.Elect
import Kernels.DeepSeekRouter.Cluster.Global

/-! # Stores of the tile count and the padded length -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {d : Contribution} {h : Nat → Nat} {a n : Nat}

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem storeCounters (H : History g S A B) (ht : t.1.val = 1)
    (ha : allow (Dispatch.ballot (S := S) t 11 1571 0 (offers 1571 0)))
    (p : Segment T i i 1563 11 3 (tileRegs t A.ℓ d h a n) []) :
    ∃ u, Segment T i (afterCounters t i) 1581 (counterMeet t) 3 ((1148,rank t)::d.retained t A.ℓ)
      (counters t A.ℓ i n u) := by
  have hw := text H ht
  obtain ⟨hr,hu⟩ := limits H ht
  have hx : warp t < 8 := by unfold warp; omega
  have p := p.alu (ns := [rank t]) (w := rank t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [rank t,0]) (w := ind (rank t ≠ 0))
    hw rfl rfl rfl rfl rfl (smallNe hr (by decide))
  have p := p.alu (ns := [warp t,7]) (w := ind (warp t ≠ 7))
    hw rfl rfl rfl rfl rfl (smallNe hx (by decide))
  have p := p.alu (ns := [ind (rank t ≠ 0),ind (warp t ≠ 7)]) (w := ind (¬ lastWarp t))
    hw rfl rfl rfl rfl rfl (by rw [ind_or]; unfold ind lastWarp; split_ifs <;> first | rfl | omega)
  by_cases last : lastWarp t
  · have p := p.next hw rfl rfl (congrArg some (ind_zero (not_not.mpr last)))
    have p := p.alu (ns := [full]) (w := full) hw rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [0]) (w := 0) hw rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [0]) (w := 0) hw rfl rfl rfl rfl rfl rfl
    obtain ⟨u,p⟩ := p.elect H ht rfl rfl rfl ha
    refine ⟨u,?_⟩
    rw [afterCounters,counterMeet,counters,ite_eq_left last,ite_eq_left last,ite_eq_left last]
    by_cases yes : chosen t
    · rw [ite_eq_left yes,ite_eq_left yes]
      rw [ind_one yes] at p
      have p := p.enabled (ns := [1]) (w := 1) (v := 1) hw rfl rfl rfl rfl rfl rfl rfl rfl
      have p := p.alu (ns := [(leader t).val]) (w := (leader t).val) hw rfl rfl rfl rfl rfl rfl
      have p := p.alu (ns := [1,0]) (w := 0) hw rfl rfl rfl rfl rfl rfl
      have p := p.next hw rfl rfl rfl
      let padded := n * tile A.ℓ % 2^32
      have p := p.alu (ns := [n,field A.ℓ 104 4]) (w := padded)
        hw rfl rfl rfl rfl rfl (shift H.contract)
      have p := p.alu (ns := [n,tile A.ℓ]) (w := padded) hw rfl rfl rfl rfl rfl rfl
      have p := p.alu (ns := [padded,padded,0]) (w := padded) hw rfl rfl rfl rfl rfl rfl
      have p := p.array H ht .padded 0 padded rfl rfl (.inl rfl) rfl Nat.zero_lt_one rfl rfl
      have p := p.array H ht .tiles 0 n rfl rfl (.inl rfl) rfl Nat.zero_lt_one rfl rfl
      refine p.keep _ ?_
      simp only [tileRegs,scanIn,totals,Contribution.retained]
      split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial
    · rw [ite_eq_right yes,ite_eq_right yes]
      rw [ind_zero yes] at p
      have p := p.next hw rfl rfl rfl
      have p := p.alu (ns := [(leader t).val]) (w := (leader t).val) hw rfl rfl rfl rfl rfl rfl
      have p := p.alu (ns := [0,0]) (w := 1) hw rfl rfl rfl rfl rfl rfl
      have p := p.branch hw rfl rfl rfl
      refine p.keep _ ?_
      simp only [tileRegs,scanIn,totals,Contribution.retained]
      split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial
  · have p := p.branch hw rfl rfl (congrArg some (ind_one last))
    refine ⟨.all,?_⟩
    rw [afterCounters,counterMeet,counters,ite_eq_right last,ite_eq_right last,ite_eq_right last]
    refine p.keep _ ?_
    simp only [tileRegs,scanIn,totals,Contribution.retained]
    split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
