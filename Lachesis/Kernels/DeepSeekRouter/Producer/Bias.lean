import Kernels.DeepSeekRouter.Producer.Cuts

/-! # Thread and group numbers, argument fields and correction bias

Both kernels enter the non-null FP32 bias path. The discarded negative
infinity and the loaded bias are converted by two distinct instructions.
The group number is the value offered by lane zero of this warp. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
  {T : LaneTrack (S := S) t}

private theorem positive_test {x y : Nat} (h : x < y) (hy : y < 2^31) :
    AluOp.apply (.setp .lt 32 true) [x,y] = 1 := by
  rw [a_lts,ind_one]
  unfold toInt
  split_ifs <;> omega

private theorem launch (H : History g S a b) (ht : t.1.val = 0)
    (start : T.state 0 = (S.prog.env t).start) :
    ∃ u : Told, (∃ o, u.ins 0 = some o ∧ o.arg = group t) ∧ W T g 0 22 22 1
      ((2,256)::(3,rows a.ℓ)::(8,tid t)::(25,256*row t)::routeRegs t)
      [(7,warp (S := S) g t 0 7 (group t) u),
       (10,param (S := S) g t 192 4 32),
       (12,param (S := S) g t 188 4 8),
       (19,param (S := S) g t 100 4 256)] := by
  obtain ⟨hr,hi⟩ := limits H ht
  have hn := H.contract.tokens.2
  have hg := H.contract.selectArgs.groups
  have p := beginAt H ht start
  producer_alu p 6
  have p := p.pin (w := lane t) (a_low (k:=5) rfl (by decide))
  producer_alu p 1
  have p := p.pin (w := group t) (by
    rw [a_shr_div (P:=32) rfl,a_mov,Nat.mod_eq_of_lt (by omega : tid t < 2^32)])
  obtain ⟨u,hu,p⟩ := p.copyGroup rfl hi
  producer_alu p 1
  obtain ⟨_,_,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  have p := p.get H ht 192 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide) hg.2.1
  producer_alu p 1
  have p := p.pin (w := tid t) (by rw [a_mad]; unfold group lane; omega)
  have p := p.get H ht 188 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide) hg.1
  producer_alu p 1
  have p := p.pin (positive_test (show group t < 8 by unfold group; omega) (by decide))
  producer_alu p 1
  have p := p.pin (positive_test (show lane t < 32 by unfold lane; omega) (by decide))
  producer_alu p 4
  have p := p.pin (w := row t) (by rw [a_cvt,a_mov]; omega)
  have p := p.get H ht 100 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.shape.2
  producer_alu p 2
  have p := p.pin (w := 256*row t) (by
    change (256 * row t) % 2^64 = 256 * row t
    omega)
  exact ⟨u,hu,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

set_option maxHeartbeats 1200000 in
theorem correction (H : History g S a b) (ht : t.1.val = 0)
    (start : T.state 0 = (S.prog.env t).start) :
    ∃ (u : Told) (v : Val) (x c : Nat), (∃ o, u.ins 0 = some o ∧ o.arg = group t) ∧ Loaded 4 v x ∧ Narrow x c ∧
      W T g 0 39 46 1 (inputs t (rows a.ℓ) c) (head (S := S) g a.ℓ t u v) := by
  have hi := (limits H ht).2
  have hal : 4 ∣ Arr.bias.addr a.ℓ := (H.contract.arrays .bias).2.1
  obtain ⟨mem,hw⟩ := H.array_bytes .bias t (.inr rfl)
    (off:=4*tid t) (by decide : 0<4)
    (Nat.mod_eq_zero_of_dvd (dvd_add hal (dvd_mul_right _ _)))
    (by change _ ≤ 4*256; omega)
  obtain ⟨u,hu,p⟩ := launch H ht start
  have p := p.get H ht 176 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (rfl : field a.ℓ 176 8 = Arr.bias.addr a.ℓ)
  producer_alu p 1
  have p := p.pin (pointer_ne H .bias)
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.get H ht 184 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.biasType
  producer_alu p 2
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 2
  obtain ⟨v,x,hl,_,p⟩ := p.load rfl site_ok (by
    exact congrArg some (show ofInt 64 ((AluOp.apply (.add 64) [Arr.bias.addr a.ℓ,
        AluOp.apply (.mulWide 32 true) [tid t,4]] : Nat) + (0 : Int)) =
        Arr.bias.addr a.ℓ + 4 * tid t by
      rw [mulWide32 true (by omega) (by decide),Nat.mul_comm (tid t) 4,a_add,
        Nat.mod_eq_of_lt hw,disp_zero hw])) mem
  have p := p.jump rfl site_ok
  obtain ⟨c,hc,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  have p := p.jump rfl site_ok
  exact ⟨u,v,x,c,hu,hl,hc,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

#print axioms correction
end Lachesis.Router.Producer
