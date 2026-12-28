import Kernels.TopK.L6
import Kernels.TopK.R9
import Kernels.TopK.S10

/-! # The step back to the staged scores, on every block -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **The listed way where some block's lists are not whole**: from the flags to the counts sent round. -/
theorem back_row {L F B N n pv rm : Nat} {f : Nat → Nat} {E A sb : Nat → Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 4 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hf : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmR (4 * j) (f j)) (hf2 : ∀ j < 8, f j < 2 ^ 32) (h0 : ∃ j < 8, f j = 0)
    (hpv : pv < 2 ^ 32) (hrm : rm ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047)
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((ls0 (tb h hρ r q) F (ln L r) (sg L r) ⟨st L r, obase k (tb h hρ r q), sb r q, rm, E r q, A r q, pv⟩).next []).next [])
    (next : ∀ M' Ts', En k d h hρ L pv rm M' → (∀ r < 8, ∀ q < 1024, Ts' r q = ((T15759 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r)).next []).next []) → Row h hρ (N + 4) (B + 348) false n M' Ts') :
    Row h hρ (N + 4) (B + 348) false (n + 1) M Ts := by
  have nn := namesK
  simp only [List.nodup_cons, List.mem_cons, not_or] at nn
  have hKS : nmK ≠ srVar.name := nn.1.2.2.2.2.2.2.2.2.1
  have hKO : nmK ≠ nmO := nn.1.2.2.2.1
  refine on_row h hρ (nm := nmK) hKS hKO (G := fun _ => G5 false) (fun r M' T' => Sn k d h hρ L r pv rm M' ∧ ∀ q < 1024, T' q = T15759 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r))
    (fun r hr q hq => by rw [hT r hr q hq]; exact list2_stay h hρ hr hq _ _ _ _ _ _ _) (fun r hr => ?_) (fun r hr M' T' hF => ⟨8892, fun q hq => by rw [hF.2 q hq]; exact arrX⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · refine Cta.wayback h hρ (B := B) (N := N) hF hr hL2 (hM.s3 h hρ hr) (fun j hj => ⟨hf r hr j hj, hf2 j hj⟩) h0 hpv hrm ?_ (fun q _ => ⟨rfl, rfl, rfl⟩) (hM.on h hρ hKS hr) (fun o ho => ⟨.inl ⟨o, ho, rfl⟩, rdn_own h hρ hr hKS.symm o⟩) (fun R hR l hl => .inr (.inr ⟨R, hR, hl⟩))
      (fun l hl => ⟨.inr (.inl hl), by obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact rdn_own h hρ hr hKO.symm _⟩) (fun j hj l hl => by obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact rdn_own h hρ hr (fun e => nn.1.2.2.1 e.symm) _) (hT r hr) fun M' T' hp hS hT' => ⟨hp, hS, hT'⟩
    have : nA k d ρ L pv r ≤ pre (nA k d ρ L pv) 8 := by have h1 := pre_succ (f := nA k d ρ L pv) (n := r); have := pre_mono (f := nA k d ρ L pv) (show r + 1 ≤ 8 by omega); omega
    exact Nat.le_trans this htot
  · exact next M' Ts'' (sn_en h hρ (fun r hr => (hFn r hr).1) (fun r hr l hl => (h1 r hr l (hl.imp id .inr)).2) fun l hl => glued h1 h2 (hM.last h hρ l hl)) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.back_row
