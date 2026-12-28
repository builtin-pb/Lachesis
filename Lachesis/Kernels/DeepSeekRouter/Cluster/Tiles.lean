import Kernels.DeepSeekRouter.Cluster.TileLoop
import Kernels.DeepSeekRouter.Cluster.SurveyData

/-! # The precise tile walk

Its two numeric preconditions concern the expert represented by this
thread. The total number of active slots bounds this expert's count.
The prefix through this expert fits in the allocated tile arrays. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {d : Contribution} {h : Nat → Nat} {a n : Nat}

private theorem unchanged {x : Nat} (hx : x < 256) :
    AluOp.apply (.shr 32 true) [x,0] = x := by
  change ofInt 32 (toInt 32 x / 1) = x
  rw [toInt_small (by omega),Int.ediv_one]
  exact ofInt_nat (by omega)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem tiles (H : History g S A B) (ht : t.1.val = 1)
    (hc : partialSum h 8 ≤ 2048)
    (fits : a + rounded A.ℓ (partialSum h 8) ≤ capacity A.ℓ)
    (p : Segment T i i 1086 11 3 ((851,rank t)::tileRegs t A.ℓ d h a n) []) :
    ∃ j ys, TileFacts t A.ℓ a (partialSum h 8) ys ∧ j ≤ i+2100000 ∧
      Segment T i j 1554 11 3 (tileRegs t A.ℓ d h a n) ys := by
  have hw := text H ht
  obtain ⟨hr,hu⟩ := limits H ht
  let c := partialSum h 8
  let x := rounded A.ℓ c
  have xh : x < 2^31 := by
    have := room H.contract
    change a+x ≤ capacity A.ℓ at fits
    omega
  have low := saved t A.ℓ d h a n
  have p := p.alu (ns := [rank t,x]) (w := ind (x ≤ rank t)) hw rfl rfl rfl rfl rfl
    (padGe (by omega) xh)
  by_cases empty : x ≤ rank t
  · have p := p.branch hw rfl rfl (congrArg some (ind_one empty))
    refine ⟨i+2,[],⟨[],rfl,Covers.empty ?_⟩,by omega,p.frame [] 2 low rfl rfl trivial⟩
    change ∀ j, ¬(j%8 = rank t ∧ j < x)
    omega
  have top := allSafe H.contract (z := a) (by omega) hc
  have p := p.next hw rfl rfl (congrArg some (ind_zero empty))
  have p := p.alu (ns := [tid t]) (w := tid t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t,0]) (w := tid t) hw rfl rfl rfl rfl rfl
    (a_sub_nat (Nat.zero_le _) (by omega))
  have p := p.alu (ns := [tid t,0]) (w := tid t) hw rfl rfl rfl rfl rfl (unchanged hu)
  have p := p.alu (ns := [a,field A.ℓ 104 4]) (w := a*tile A.ℓ) hw rfl rfl rfl rfl rfl
    ((shift H.contract).trans (Nat.mod_eq_of_lt (by omega)))
  have p := p.alu (ns := [Arr.tokenAt.addr A.ℓ,0]) (w := 1) hw rfl rfl rfl rfl rfl
    (nonzero64 (H.contract.arrays .tokenAt).1 (address_lt _ _))
  have p := p.branch hw rfl rfl rfl
  have p := p.next hw rfl rfl rfl
  have p := p.alu (ns := [a*tile A.ℓ,c]) (w := a*tile A.ℓ+c) hw rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by unfold c; omega))
  have p := p.frame [(851,rank t),(968,a*tile A.ℓ+c),(855,tid t)] 8 low rfl rfl ⟨rfl,rfl,rfl,trivial⟩
  have frame : LoopFrame t A.ℓ a c (tileRegs t A.ℓ d h a n) :=
    ⟨low,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨k,zs,cover,time,q⟩ := tileLoop H ht a c frame hc fits (rank t) (lt_of_not_ge empty) p.resume
  have owns : remaining x (rank t) = fun j => j%8 = rank t ∧ j < x := by
    funext j
    apply propext
    unfold remaining
    omega
  rw [owns] at cover
  have := room H.contract
  exact ⟨k,_,⟨zs,rfl,cover⟩,by unfold c at time; omega,p.join q⟩

end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.tiles
