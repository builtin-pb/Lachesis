import Kernels.DeepSeekRouter.Producer.Cuts
import Kernels.DeepSeekRouter.Producer.Approx
import Mathlib.Tactic.IntervalCases

/-! # Normalization over the warp

The scale and denominator use the two real parameter fields. Track
the five butterfly sums with the word received from the partner.
Input and output may be arbitrary FP32 values at each arithmetic
instruction. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j x v : Nat} {rs : Acts}

theorem shfl_partner (t : S.Thread) (k : Nat) :
    shflSrc .bfly (S.prog.env t).lane (16 >>> k) 31 = ((partner t k).val,true) := by
  have hmax : 16 >>> k < 32 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self ..) (by decide)
  have h := partner_lt t k
  simp [partner,shflSrc,lane_eq,Nat.mod_eq_of_lt hmax,Nat.mod_eq_of_lt h,
    show lane t ^^^ (16 >>> k) ≤ 31 by omega]

def sumRegs (t : S.Thread) (x v : Nat) : Regs :=
  (476,v)::(402,x)::routeRegs t

theorem sigmoid (H : History g S a b) (ht : t.1.val = 0) (hx : x < 288)
    (p : W T g i j 613 31 ((402,x)::(255,8)::routeRegs t) rs) :
    ∃ y v, (if lane t < 8 then Loaded 4 y v else v = 0) ∧
      W T g i (sumAt t j) 620 31 (sumRegs t x v)
        (rs ++ sigEvents (S:=S) t j x y) := by
  producer_alu p 1
  have p := p.pin (w := if lane t < 8 then 0 else 1) (by
    rw [a_ges,toInt_small (by decide),toInt_small (by unfold lane; omega)]
    unfold ind; split_ifs <;> omega)
  producer_alu p 1
  by_cases h : lane t < 8
  · rw [ite_eq_left h] at p
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have e := shared_address (base:=0) (p:=x) (by omega)
    rw [Nat.zero_add] at e
    obtain ⟨y,v,hv,_,p⟩ := p.load rfl site_ok (congrArg some e) (shared_bytes H ht (by omega))
    refine ⟨y,v,by rw [ite_eq_left h]; exact hv,?_⟩
    rw [sigEvents,ite_eq_left h,sumAt,ite_eq_left h]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    have p := p.branch rfl site_ok rfl
    refine ⟨.leftover,0,by rw [ite_eq_right h],?_⟩
    rw [sigEvents,ite_eq_right h,sumAt,ite_eq_right h,List.append_nil]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


set_option maxHeartbeats 1700000 in
theorem butterfly (p : W T g i j 620 31 (sumRegs t x v) rs) :
    ∃ d : Sum t, d.stage 0 = v ∧ W T g i (j+20) 640 36
      ((504,d.stage 5)::sumRegs t x v) (rs ++ d.events g j) := by
  producer_alu p 1
  obtain ⟨u0,o0,ho0,_,p⟩ := p.shuffle rfl site_ok rfl _ (shfl_partner t 0)
  producer_alu p 1
  obtain ⟨a1,ha1,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  producer_alu p 1
  obtain ⟨u1,o1,ho1,_,p⟩ := p.shuffle rfl site_ok rfl _ (shfl_partner t 1)
  producer_alu p 1
  obtain ⟨a2,ha2,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  producer_alu p 1
  obtain ⟨u2,o2,ho2,_,p⟩ := p.shuffle rfl site_ok rfl _ (shfl_partner t 2)
  producer_alu p 1
  obtain ⟨a3,ha3,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  producer_alu p 1
  obtain ⟨u3,o3,ho3,_,p⟩ := p.shuffle rfl site_ok rfl _ (shfl_partner t 3)
  producer_alu p 1
  obtain ⟨a4,ha4,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  producer_alu p 1
  obtain ⟨u4,o4,ho4,_,p⟩ := p.shuffle rfl site_ok rfl _ (shfl_partner t 4)
  producer_alu p 1
  obtain ⟨a5,ha5,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  let d : Sum t :=
    ⟨fun k => [v,a1,a2,a3,a4,a5].getD k 0, fun k => [u0,u1,u2,u3,u4].getD k .all, by
      intro k hk
      interval_cases k
      · exact ⟨o0,ho0,ha1⟩
      · exact ⟨o1,ho1,ha2⟩
      · exact ⟨o2,ho2,ha3⟩
      · exact ⟨o3,ho3,ha4⟩
      · exact ⟨o4,ho4,ha5⟩⟩
  refine ⟨d,rfl,?_⟩
  simp only [List.append_assoc] at p
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem normalized (H : History g S a b) (ht : t.1.val = 0) {s : Nat}
    (p : W T g i j 640 36 ((504,s)::sumRegs t x v) rs) :
    ∃ w, Quotient g v s w ∧ W T g i (j+5) 645 36 (scaleRegs t x w)
      (rs ++ [(j,pairParam (S:=S) g t 216 4 g.scale 0x1e3ce508)]) := by
  have p := p.getPair H ht 216 rfl site_ok rfl (by decide) (by decide)
    H.contract.selectArgs.normalize.1 H.contract.selectArgs.normalize.2
  obtain ⟨z,hz,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  obtain ⟨q,hq,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  obtain ⟨r,hr,p⟩ := p.approx rfl site_ok rfl rfl
  obtain ⟨w,hw,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  exact ⟨w,⟨z,q,r,hz,hq,hr,hw⟩,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Lachesis.Router.Producer
