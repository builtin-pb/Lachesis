import Kernels.SparseAttention.ShieldClock
import Kernels.SparseAttention.ShieldGiven

/-! # Only the elected lane of warp eight can read the response -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

def Vote (t : Thread k) (s : State) : Prop :=
  (s.pc = 2429 → s.regs 2697 = some 0) ∧
  (s.pc = 2430 → s.regs 2697 = some 0) ∧
  (s.pc = 2431 → s.regs 2697 = some 0 ∧ s.regs 2700 = some (if elected t then 1 else 0)) ∧
  (s.pc = 2432 → ¬ elected t → s.regs 2697 = some 0) ∧
  (s.pc = 2433 → ¬ elected t → s.regs 2697 = some 0) ∧
  (s.pc = 2434 → ¬ elected t → s.regs 2701 = some 1) ∧
  (2435 ≤ s.pc → s.pc < 2827 → elected t)

private theorem skip_2431 (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hp : s.pc = 2431) (hv : s.regs 2700 = some 0) : z = s.adv := by
  have hl : line s.pc = (some (2700,true),.alu .mov 2697 [.imm 1]) := by rw [hp]; rfl
  have h0 := skip (hn.code h hl) (by simp [Guard.eval,TState.val,hv])
  rcases hn.1 with hg | hg
  · exact (h0.2 _ _ hg).2
  · exact (hg.noStep.2 _ _ h0.1).elim

set_option maxHeartbeats 500000 in
theorem Vote.next (h : Setup k d) (hn : Out (env k d t) t s r z)
    (hs : Vote t s) (hc : voteTo s.pc z.pc = true) : Vote t z := by
  obtain ⟨_,hf,hg⟩ := next_goes h hn.1.1
  simp only [voteTo, inRange, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.ble_eq,Nat.blt_eq,nbeq] at hc
  obtain ⟨h29,h30,h31,h32,h33,h34,he⟩ := hs
  refine ⟨fun hp => ?_,fun hp => ?_,fun hp => ?_,fun hp hne => ?_,fun hp hne => ?_,
    fun hp hne => ?_,fun h1 h2 => ?_⟩
  · have h0 : s.pc = 2428 := by omega
    have hl : line s.pc = (none,.alu .mov 2697 [.imm 0]) := by rw [h0]; rfl
    rw [hn.1.alu h (ns := [0]) hl rfl rfl rfl]
    rfl
  · have h0 : s.pc = 2429 := by omega
    exact (hf 2697 (by rw [h0]; decide +kernel)).trans (h29 h0)
  · have h0 : s.pc = 2430 := by omega
    exact ⟨(hf 2697 (by rw [h0]; decide +kernel)).trans (h30 h0),hn.2 h0⟩
  · have h0 : s.pc = 2431 := by omega
    obtain ⟨hv,hp⟩ := h31 h0
    rw [ite_eq_right hne] at hp
    rw [skip_2431 h hn.1 h0 hp]
    exact hv
  · have h0 : s.pc = 2432 := by omega
    exact (hf 2697 (by rw [h0]; decide +kernel)).trans (h32 h0 hne)
  · have h0 : s.pc = 2433 := by omega
    have hl : line s.pc = (none,.alu (.setp .eq 32 false) 2701 [.reg 2697,.imm 0]) := by
      rw [h0]; rfl
    rw [hn.1.alu h (ns := [0,0]) hl (by simp [List.mapM_cons,TState.val,h33 h0 hne]) rfl rfl]
    rfl
  · by_cases hp : z.pc = 2435
    · have h0 : s.pc = 2434 := by omega
      have hl : line s.pc = (some (2701,true),.bra 2998) := by rw [h0]; rfl
      by_contra hne
      rcases hg with hg | ⟨_,_,hg⟩ | ⟨_,_,hg,ha,_⟩
      · omega
      · obtain ⟨a,b,ha,hb⟩ := hg _ _ hl
        cases ha
        cases hb 1 (h34 h0 hne)
      · rw [hl] at hg
        cases hg
        omega
    · exact he (by omega) (by omega)

end Lachesis.SparseAttention.Shield
