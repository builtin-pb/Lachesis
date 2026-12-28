import Kernels.MoeGemmSecond.Loads
import Proofs.Kit.AluTotal

/-! # What the walks need of the plan -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem toBf_gives (xs : List Nat) : ∃ v, toBf.gives xs v := AluOp.exists_result _ (by decide) xs
theorem ld_ld (c : Nat) : ld (ld c) = ld c := by unfold ld; omega
theorem rowAt_lt {w q : Nat} (hq : q < 32) : rowAt w q + 16 ≤ 4096 ∧ rowAt w q % 16 = 0 := by
  have : ((4 * (w % 2) + q / 8) ^^^ (q % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold rowAt; omega
theorem stmat_ok {w e : Nat} (he : e % 16 = 0) (hb : e + 4096 ≤ 213820) : ∀ q < 32, e + rowAt w q + 16 ≤ smBytes ∧ (e + rowAt w q) % 16 = 0 := by
  intro q hq
  have := rowAt_lt (w := w) hq
  unfold smBytes; omega

theorem Within.cast {a : Mat} {x y x' y' : Nat} (hw : Within k a x y) (e : x' = x) (e' : y' = y) : Within k a x' y' := by subst e e'; exact hw

/-- Where the pointer is not 0, two lines without a record, and the trap. -/
theorem ptr_dead (h : Setup k d) (v : Nat) (hv : v % 2 ^ 32 ≠ 0) : Flow.Go (env k d t) (fun _ _ => True) (script k d t) (Rest cl) (n + 3) (1214 + 1) m ((1010, v) :: b) none := by
  refine Go.alu (pc := 1215) (ns := [v, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1216) (w := 0) (h.text t) rfl rfl rfl rfl fun s hs => .inl ⟨hs.fetch (h.text t) (l := (none, .trap)) rfl rfl, fun r z hv => ?_⟩
  obtain ⟨_, _, hc⟩ := took (hs.fetch (h.text t) (l := (none, .trap)) rfl rfl) rfl hv
  cases hc

/-! The 32 counts, read once into registers 86 to 117, and the choice of one by the five bits of an expert's number. -/

def cnts (k : KLaunch) : Regs := [(86, MoeGemmSecond.count k 0), (87, MoeGemmSecond.count k 1), (88, MoeGemmSecond.count k 2), (89, MoeGemmSecond.count k 3), (90, MoeGemmSecond.count k 4), (91, MoeGemmSecond.count k 5), (92, MoeGemmSecond.count k 6), (93, MoeGemmSecond.count k 7), (94, MoeGemmSecond.count k 8), (95, MoeGemmSecond.count k 9), (96, MoeGemmSecond.count k 10), (97, MoeGemmSecond.count k 11), (98, MoeGemmSecond.count k 12), (99, MoeGemmSecond.count k 13), (100, MoeGemmSecond.count k 14), (101, MoeGemmSecond.count k 15), (102, MoeGemmSecond.count k 16), (103, MoeGemmSecond.count k 17), (104, MoeGemmSecond.count k 18), (105, MoeGemmSecond.count k 19), (106, MoeGemmSecond.count k 20), (107, MoeGemmSecond.count k 21), (108, MoeGemmSecond.count k 22), (109, MoeGemmSecond.count k 23), (110, MoeGemmSecond.count k 24), (111, MoeGemmSecond.count k 25), (112, MoeGemmSecond.count k 26), (113, MoeGemmSecond.count k 27), (114, MoeGemmSecond.count k 28), (115, MoeGemmSecond.count k 29), (116, MoeGemmSecond.count k 30), (117, MoeGemmSecond.count k 31)]
theorem cnts_kept (h : (b.take (b.length - 32)).all (fun z => Nat.blt z.1 86 || Nat.blt 117 z.1) = true) (e : b.drop (b.length - 32) = cnts k) : Keeps b (cnts k) := by
  rw [← List.take_append_drop (b.length - 32) b, e]
  generalize b.take (b.length - 32) = l at h
  have key : ∀ x, 86 ≤ x → x ≤ 117 → (l ++ cnts k).lookup x = (cnts k).lookup x := fun x h1 h2 => by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      have hz : (x == z.1) = false := beq_false_of_ne fun e => by have := h.1; simp only [Bool.or_eq_true, Nat.blt_eq] at this; omega
      rw [List.cons_append, List.lookup_cons, hz]; exact ih h.2
  unfold Keeps cnts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> exact (key _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans rfl

theorem bit_ne {G : Nat} : AluOp.apply (.setp .ne 32 false) [G / 2 ^ 0 % 2 * 2 ^ 0, 0] = G % 2 := by
  rw [a_ne]; unfold ind; split <;> omega
theorem bit_eq {G i : Nat} (hi : i < 32 := by decide) : AluOp.apply (.setp .eq 32 false) [G / 2 ^ i % 2 * 2 ^ i, 0] = 1 - G / 2 ^ i % 2 := by
  have h2 : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hi
  have h1 := Nat.two_pow_pos i
  rw [a_eq]; unfold ind
  rcases Nat.mod_two_eq_zero_or_one (G / 2 ^ i) with h | h <;> rw [h]
  · simp
  · rw [Nat.one_mul, Nat.mod_eq_of_lt h2]; exact ite_eq_right (by omega)
theorem pick_low {G b : Nat} {f : Nat → Nat} : AluOp.apply .selp [f (b + 1), f b, G % 2] = f (b + G % 2) := by
  rcases Nat.mod_two_eq_zero_or_one G with h | h <;> rw [h] <;> rfl
theorem pick_bit {G b i : Nat} {f : Nat → Nat} : AluOp.apply .selp [f (b + G % 2 ^ i), f (b + 2 ^ i + G % 2 ^ i), 1 - G / 2 ^ i % 2] = f (b + G % 2 ^ (i + 1)) := by
  have e : G % 2 ^ (i + 1) = G % 2 ^ i + 2 ^ i * (G / 2 ^ i % 2) := by rw [Nat.pow_succ, Nat.mod_mul]
  rcases Nat.mod_two_eq_zero_or_one (G / 2 ^ i) with h | h <;> rw [e, h]
  · rw [Nat.mul_zero, Nat.add_zero]; rfl
  · rw [Nat.mul_one, Nat.add_assoc, Nat.add_comm (2 ^ i)]; rfl

theorem arg_lt (h : Setup k d) : k.arg 0 + 128 ≤ 2 ^ 64 := by
  obtain ⟨A, hA, -, hb, -⟩ := h.host.counts.2
  have := (h.admits.below A hA)
  omega
end
end Lachesis.MoeGemmSecond
