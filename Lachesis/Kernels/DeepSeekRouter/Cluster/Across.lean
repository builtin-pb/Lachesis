import Kernels.DeepSeekRouter.Cluster.WarpWords

/-! # Addition across warps

The first selector defaults to the total for warp zero. Instruction
1070 replaces that default with zero for the lanes of warp zero. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

def selected (x : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => h 0
  | n+2 => if x = n+2 then partialSum h (n+2) else selected x h (n+1)

theorem warpSelect (x : Nat) (h : Nat → Nat) (n : Nat) :
    AluOp.apply .selp [partialSum h (n+2),selected x h (n+1),ind (x = n+2)] =
      selected x h (n+2) := by rw [a_sel_ind,selected]

theorem warpSum (h : Nat → Nat) (n : Nat) :
    AluOp.apply (.add 32) [partialSum h (n+1),h (n+1)] =
      partialSum h (n+2) := by rw [a_add,Nat.add_comm,partialSum]

theorem toWarp {x : Nat} (h : Nat → Nat) (hx : x < 256) :
    AluOp.apply .selp [0,selected (x/32) h 7,ind (x < 32)] =
      partialSum h (x/32) := by
  rw [a_sel_ind]
  by_cases hl : x < 32
  · rw [ite_eq_left hl,Nat.div_eq_of_lt hl]; rfl
  rw [ite_eq_right hl]
  have lo : 1 ≤ x/32 := by omega
  have hi : x/32 < 8 := by omega
  generalize x/32 = v at *
  interval_cases v <;> rfl

theorem laneZero (x : Nat) : AluOp.apply (.setp .eq 32 true) [x%32,0] = ind (x%32 = 0) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small (x := x%32) (by omega),
    toInt_small (x := 0) (by decide),ind]
  split_ifs <;> omega

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem across (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow)
    (d : Contribution) (h : Nat → Nat) (z : Nat)
    (p : Segment T i i 1044 10 3 (sweepRegs t A.ℓ d h z) []) :
    let x := rounded A.ℓ (partialSum h 8)
    ∃ (q : Told) (u v : VectorRead),
      PreferredVec t (Follows (S := S) t.1 allow) 0 u ∧
      PreferredVec t (Follows (S := S) t.1 allow) 4 v ∧
      Segment T i (i+31) 1075 11 3 (tileRegs t A.ℓ d h (firstTile t x z (warpSums u v))
        (partialSum (warpSums u v) 8)) (vectorEvents t (i+2) q u v) := by
  have hw := text H ht
  have hu := (limits H ht).2
  have hx : warp t < 8 := by unfold warp; omega
  have p := p.alu (ns := [tid t]) (w := tid t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [tid t,256]) (w := 0) hw rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)])
  obtain ⟨q,p⟩ := p.barSync hw rfl rfl (ad.gate _ _)
  obtain ⟨u,gu,p⟩ := p.readWarp (o := 0) H ht rfl rfl (Or.inl rfl)
  let y := warpSums u u
  have p := p.alu (ns := [tid t,5]) (w := warp t) hw rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P := 32) rfl,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [y 1,partialSum y 1]) (w := partialSum y 2) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [warp t,2]) (w := ind (warp t = 2)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 2,selected (warp t) y 1,ind (warp t = 2)])
    (w := selected (warp t) y 2) hw rfl rfl rfl rfl rfl (warpSelect _ y 0)
  have p := p.alu (ns := [partialSum y 2,y 2]) (w := partialSum y 3) hw rfl rfl rfl rfl rfl (warpSum y 1)
  have p := p.alu (ns := [warp t,3]) (w := ind (warp t = 3)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 3,selected (warp t) y 2,ind (warp t = 3)])
    (w := selected (warp t) y 3) hw rfl rfl rfl rfl rfl (warpSelect _ y 1)
  have p := p.alu (ns := [partialSum y 3,y 3]) (w := partialSum y 4) hw rfl rfl rfl rfl rfl (warpSum y 2)
  have p := p.alu (ns := [warp t,4]) (w := ind (warp t = 4)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 4,selected (warp t) y 3,ind (warp t = 4)])
    (w := selected (warp t) y 4) hw rfl rfl rfl rfl rfl (warpSelect _ y 2)
  obtain ⟨v,gv,p⟩ := p.readWarp (o := 4) H ht rfl rfl (Or.inr rfl)
  let y := warpSums u v
  have p := p.alu (ns := [partialSum y 4,y 4]) (w := partialSum y 5) hw rfl rfl rfl rfl rfl (warpSum y 3)
  have p := p.alu (ns := [warp t,5]) (w := ind (warp t = 5)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 5,selected (warp t) y 4,ind (warp t = 5)])
    (w := selected (warp t) y 5) hw rfl rfl rfl rfl rfl (warpSelect _ y 3)
  have p := p.alu (ns := [partialSum y 5,y 5]) (w := partialSum y 6) hw rfl rfl rfl rfl rfl (warpSum y 4)
  have p := p.alu (ns := [warp t,6]) (w := ind (warp t = 6)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 6,selected (warp t) y 5,ind (warp t = 6)])
    (w := selected (warp t) y 6) hw rfl rfl rfl rfl rfl (warpSelect _ y 4)
  have p := p.alu (ns := [partialSum y 6,y 6]) (w := partialSum y 7) hw rfl rfl rfl rfl rfl (warpSum y 5)
  have p := p.alu (ns := [warp t,7]) (w := ind (warp t = 7)) hw rfl rfl rfl rfl rfl
    (rankEq hx (by decide))
  have p := p.alu (ns := [partialSum y 7,selected (warp t) y 6,ind (warp t = 7)])
    (w := selected (warp t) y 7) hw rfl rfl rfl rfl rfl (warpSelect _ y 5)
  have p := p.alu (ns := [partialSum y 7,y 7]) (w := partialSum y 8) hw rfl rfl rfl rfl rfl (warpSum y 6)
  have p := p.alu (ns := [tid t,32]) (w := ind (tid t < 32)) hw rfl rfl rfl rfl rfl
    (by rw [a_ltu,Nat.mod_eq_of_lt (by omega)]; rfl)
  have p := p.alu (ns := [0,selected (warp t) y 7,ind (tid t < 32)]) (w := partialSum y (warp t))
    hw rfl rfl rfl rfl rfl (toWarp y hu)
  have p := p.alu (ns := [tid t%32,0]) (w := ind (tid t%32 = 0)) hw rfl rfl rfl rfl rfl (laneZero _)
  let x := rounded A.ℓ (partialSum h 8)
  have p := p.alu (ns := [z,x]) (w := ofInt 32 (↑z - x)) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,ofInt 32 (↑z - x),ind (tid t%32 = 0)]) (w := others t x z)
    hw rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns := [partialSum y (warp t),others t x z]) (w := firstTile t x z y)
    hw rfl rfl rfl rfl rfl rfl
  refine ⟨q,u,v,gu,gv,p.keep _ ?_⟩
  by_cases act : slot t < 8*rows A.ℓ <;>
    simp only [tileRegs,sweepRegs,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
    repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
