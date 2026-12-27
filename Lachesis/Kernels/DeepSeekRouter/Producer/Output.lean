import Kernels.DeepSeekRouter.Producer.Cuts

/-! # Two halfwords per packed row and one copy of its weight

Only the first eight lanes store anything. The virtual shared expert
and separate expert-ID outputs are dormant in this parameter image. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S:=S) t} {i j x w : Nat} {rs : Acts}

def packedRegs (t : S.Thread) (k : KLaunch) (w : Nat) : Regs :=
  (516,Arr.packed.addr k)::(513,8)::(512,out t)::(510,w)::routeRegs t

def weightRegs (t : S.Thread) (k : KLaunch) : Regs :=
  (534,Arr.weight.addr k)::(522,0)::(513,8)::routeRegs t

private theorem ge8 (t : S.Thread) :
    AluOp.apply (.setp .ge 32 true) [lane t,8] = if lane t < 8 then 0 else 1 := by
  rw [a_ges,toInt_small (by decide),toInt_small (by unfold lane; omega)]
  unfold ind; split_ifs <;> omega

private theorem ge0 (t : S.Thread) :
    AluOp.apply (.setp .ge 32 true) [lane t,0] = 1 := by
  rw [a_ges,toInt_small (by decide),toInt_small (by unfold lane; omega),ind_one (by omega)]

private theorem out_address {ptr width id : Nat} (hl : id < 2^32) (hw : width < 2^32)
    (h : ptr + width*id < 2^64) :
    AluOp.apply (.add 64) [ptr,AluOp.apply (.mulWide 32 false) [id,width]] =
      ptr + width*id := by
  rw [a_wide hl hw,Nat.mul_comm id width,a_add,Nat.mod_eq_of_lt h]

set_option maxHeartbeats 1800000 in
theorem packed (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 645 36 (scaleRegs t x w) rs) :
    W T g i (weightAt t j) 659 36 (packedRegs t a.ℓ w)
      (rs ++ packEvents (S:=S) g a.ℓ t j x w) := by
  have hr := (limits H ht).1
  have hn := H.contract.tokens.2
  have ho : out t < 2^32 := by unfold out lane; omega
  have p := p.get H ht 136 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.slots.1
  producer_alu p 1
  have p := p.pin (w:=out t) (by rw [a_mad]; exact Nat.mod_eq_of_lt ho)
  have p := p.get H ht 200 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.divide.1
  producer_alu p 2
  have p := p.pin (ge8 t)
  have p := p.get H ht 168 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (rfl : field a.ℓ 168 8 = Arr.packed.addr a.ℓ)
  producer_alu p 1
  have p := p.pin (pointer_ne H .packed)
  by_cases h : lane t < 8
  · rw [ite_eq_left h] at p
    producer_alu p 1
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have ha : 4 ∣ Arr.packed.addr a.ℓ := (H.contract.arrays .packed).2.1
    obtain ⟨mem,hw⟩ := H.array_bytes .packed t (.inr rfl)
      (off:=4*out t) (by decide : 0 < 2) (by omega)
      (by change _ ≤ 4*(8*rows a.ℓ); unfold out; omega)
    obtain ⟨mem',hw'⟩ := H.array_bytes .packed t (.inr rfl)
      (off:=4*out t+2) (by decide : 0 < 2) (by omega)
      (by change _ ≤ 4*(8*rows a.ℓ); unfold out; omega)
    have p := p.pin (out_address ho (by decide) hw)
    have p := p.store rfl site_ok (congrArg some (disp_zero hw)) rfl mem
    have h2 : ofInt 64 ((Arr.packed.addr a.ℓ+4*out t : Nat)+(2:Int)) =
        Arr.packed.addr a.ℓ+(4*out t+2) := by
      rw [← Nat.add_assoc] at hw' ⊢
      exact ofInt_nat hw'
    have p := p.store rfl site_ok (congrArg some h2) rfl mem'
    rw [weightAt,ite_eq_left h,packEvents,packedStore,ite_eq_left h]
    simp only [List.append_assoc] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 1
    have p := p.branch rfl site_ok rfl
    rw [weightAt,ite_eq_right h,packEvents,packedStore,ite_eq_right h]
    simp only [List.append_assoc] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


set_option maxHeartbeats 1600000 in
theorem weight (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 659 36 (packedRegs t a.ℓ w) rs) :
    W T g i (nullableAt t j) 685 36 (weightRegs t a.ℓ)
      (rs ++ weightEvents (S:=S) g a.ℓ t j w) := by
  have hr := (limits H ht).1
  have hn := H.contract.tokens.2
  have ho : out t < 2^32 := by unfold out lane; omega
  have p := p.get H ht 124 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.sharedExperts.1
  producer_alu p 1
  have p := p.pin (ge0 t)
  producer_alu p 1
  have p := p.pin (pointer_ne H .packed)
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.pin (ge8 t)
  have p := p.get H ht 72 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (rfl : field a.ℓ 72 8 = Arr.weight.addr a.ℓ)
  producer_alu p 1
  have p := p.pin (pointer_ne H .weight)
  producer_alu p 1
  have p := p.get H ht 80 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (H.contract.selectArgs.absent _ (by simp))
  producer_alu p 2
  by_cases h : lane t < 8
  · rw [ite_eq_left h] at p
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have ha : 2 ∣ Arr.weight.addr a.ℓ := (H.contract.arrays .weight).2.1
    obtain ⟨mem,hw⟩ := H.array_bytes .weight t (.inr rfl)
      (off:=2*out t) (by decide : 0 < 2) (by omega)
      (by change _ ≤ 2*(8*rows a.ℓ); unfold out; omega)
    have p := p.pin (out_address ho (by decide) hw)
    have p := p.store rfl site_ok (congrArg some (disp_zero hw)) rfl mem
    rw [nullableAt,ite_eq_left h,weightEvents,weightStore,ite_eq_left h]
    simp only [List.append_assoc] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    have p := p.branch rfl site_ok rfl
    rw [nullableAt,ite_eq_right h,weightEvents,weightStore,ite_eq_right h]
    simp only [List.append_assoc] at p
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem nullable (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 685 36 (weightRegs t a.ℓ) rs) :
    W T g i (j+10) 705 36 (routeRegs t)
      (rs ++ [(j+5,param (S:=S) g t 144 8 0)]) := by
  producer_alu p 1
  have p := p.pin (ge0 t)
  producer_alu p 1
  have p := p.pin (pointer_ne H .weight)
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  producer_alu p 1
  have p := p.get H ht 144 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    (H.contract.selectArgs.absent _ (by simp))
  producer_alu p 2
  have p := p.pin (ge8 t)
  by_cases h : lane t < 8
  · rw [ite_eq_left h] at p
    producer_alu p 1
    have p := p.branch rfl site_ok rfl
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 1
    have p := p.branch rfl site_ok rfl
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem finish (H : History g S a b) (ht : t.1.val = 0) {m : Nat}
    (p : W T g i j 705 m (routeRegs t) rs) :
    ∃ first, T.Walk i (j+5) (S.prog.env t).code.length m []
      (rs ++ tailEvents (S:=S) g t j first) := by
  have p := p.get H ht 0 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.flags.1
  producer_alu p 1
  have p := p.branch rfl site_ok rfl
  have l : Site 708 (fun _ => (none,.launchDependents)) := site_ok
  have can : Can (S.prog.env t) (T.state (j+3)) .launchDependents :=
    ⟨.all,.all,_,_,rfl⟩
  obtain ⟨u,c,h⟩ := T.took (p.run.here.fetch p.text (l.bound g) (l.real g)) can
  change some (launchDependents (c.num 0 != 0),(T.state (j+3)).adv) = _ at h
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj h)
  have q : W T g i (j+4) 709 m [] ((rs ++ [(j,param (S:=S) g t 0 1 1)]) ++
      [(j+3,launchDependents (c.num 0 != 0))]) := by
    refine ⟨p.text,p.run.path.act (p.run.live p.text (l.bound g)) hr.symm,?_⟩
    rw [← hz,show pos g 709 = pos g 708 + 1 from l.next g]
    exact ⟨p.run.here.next.pc,p.run.here.next.mt,by simp [bank,Knows],trivial⟩
  have e : Site 709 (fun _ => (none,.exit)) := site_ok
  refine ⟨c.num 0 != 0,?_⟩
  have r := q.run.exit q.text (e.bound g) (e.real g)
  simp only [List.append_assoc] at r
  exact r

end Lachesis.Router.Producer
