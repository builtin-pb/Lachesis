import Kernels.MoeGemmSecond.Loads
import Proofs.Kit.AluTotal

/-! # What the walks need of the plan -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem toBf_gives (xs : List Nat) : ∃ v, toBf.gives xs v := AluOp.exists_result _ (by decide) xs
theorem ld_ld (c : Nat) : ld (ld c) = ld c := by unfold ld; omega
theorem ld_even {c : Nat} (h : c % 2 = 0) : ld c = c := by unfold ld; omega
theorem rowAt_lt {w q : Nat} (hq : q < 32) : rowAt w q + 16 ≤ 4096 ∧ rowAt w q % 16 = 0 := by
  have : ((4 * (w % 2) + q / 8) ^^^ (q % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold rowAt; omega
theorem stmat_ok {w e : Nat} (he : e % 16 = 0) (hb : e + 4096 ≤ 213820) : ∀ q < 32, e + rowAt w q + 16 ≤ smBytes ∧ (e + rowAt w q) % 16 = 0 := by
  intro q hq
  have := rowAt_lt (w := w) hq
  unfold smBytes; omega

theorem Within.cast {a : Mat} {x y x' y' : Nat} (hw : Within k a x y) (e : x' = x) (e' : y' = y) : Within k a x' y' := by subst e e'; exact hw
/-- The host wrote what the tile's copy reads. -/
abbrev Srcs (k : KLaunch) (a : Mat) (x y : Nat) : Prop :=
  ∀ q1 < a.box.2.1, ∀ q0 < a.box.1, ∀ e < a.elem, ∃ p w, k.Written p w ∧ p ≤ (a.plane k).from_ x y q0 q1 e ∧ (a.plane k).from_ x y q0 q1 e < p + w
theorem Srcs.cast {a : Mat} {x y x' y' : Nat} (hw : Srcs k a x y) (e : x' = x) (e' : y' = y) : Srcs k a x' y' := by subst e e'; exact hw

/-- Where the pointer is not 0, two lines without a record, and the trap. -/
theorem ptr_dead (h : Setup k d) (v : Nat) (hv : v % 2 ^ 32 ≠ 0) : Flow.Go (env k d t) (fun _ _ => True) (script k d t) (Rest cl) (n + 3) (1050 + 1) m ((837, v) :: b) none := by
  refine Go.alu (pc := 1051) (ns := [v, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1052) (w := 0) (h.text t) rfl rfl rfl rfl fun s hs => .inl ⟨hs.fetch (h.text t) (l := (none, .trap)) rfl rfl, fun r z hv => ?_⟩
  obtain ⟨_, _, hc⟩ := took (hs.fetch (h.text t) (l := (none, .trap)) rfl rfl) rfl hv
  cases hc

theorem arg_lt (h : Setup k d) : k.arg 0 + 128 ≤ 2 ^ 64 := by
  obtain ⟨A, hA, -, hb, -⟩ := h.host.counts.2
  have := (h.admits.below A hA)
  omega
end
end Lachesis.MoeGemmSecond
