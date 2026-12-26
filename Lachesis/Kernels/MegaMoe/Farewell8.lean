import Kernels.MegaMoe.Farewell3
import Kernels.MegaMoe.Plain6

/-! # Which lines use the buffer's first 28 bytes

Ten: the two meetings' atoms and polls, and the four by which one thread counts the launches. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- An address as the buffer's, so many times, and what is added: its least and its most. -/
def over : Term → Option (Nat × Nat × Nat)
  | .var 1036 => some (1, 0, 0)
  | .lit n => some (0, n, n)
  | .binary (.and 64) _ (.lit c) => some (0, 0, c)
  | .binary (.add 64) x y => (over x).bind fun a => (over y).map fun b => (Nat.add a.1 b.1, Nat.add a.2.1 b.2.1, Nat.add a.2.2 b.2.2)
  | .disp x 64 (.ofNat o) => (over x).map fun a => (a.1, Nat.add a.2.1 o, Nat.add a.2.2 o)
  | .binary (.shl 64) x (.lit 3) => (top x).map fun n => (0, 0, Nat.mul n 8)
  | t => (top t).map fun n => (0, 0, n)

theorem over_ok (ρ : Valuation) : ∀ {t : Term} {a l h : Nat}, over t = some (a, l, h) → ∃ z, l ≤ z ∧ z ≤ h ∧ t.eval ρ % 2 ^ 64 = (a * ρ 1036 + z) % 2 ^ 64 := by
  intro t
  fun_induction over t with
  | case1 => intro a l h e; cases e; exact ⟨0, le_rfl, le_rfl, by simp [Term.eval]⟩
  | case2 n => intro a l h e; cases e; exact ⟨n, le_rfl, le_rfl, by simp [Term.eval]⟩
  | case3 x c =>
    intro a l h e; cases e
    exact ⟨(x.eval ρ &&& c) % 2 ^ 64, Nat.zero_le _, (Nat.mod_le _ _).trans (Nat.and_le_right (n := x.eval ρ)), by simp only [Term.eval, op_and, Nat.zero_mul, Nat.zero_add]⟩
  | case4 x y ih1 ih2 =>
    intro a l h e
    obtain ⟨⟨a1, l1, h1⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨a2, l2, h2⟩, e2, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨z1, b1, b2, b3⟩ := ih1 e1
    obtain ⟨z2, c1, c2, c3⟩ := ih2 e2
    refine ⟨z1 + z2, Nat.add_le_add b1 c1, Nat.add_le_add b2 c2, ?_⟩
    simp only [Term.eval, op_add, Nat.mod_mod]
    rw [Nat.add_mod, b3, c3, ← Nat.add_mod]
    congr 1
    change _ = (a1 + a2) * _ + _
    rw [Nat.add_mul]; omega
  | case5 x o ih =>
    intro a l h e
    obtain ⟨⟨a1, l1, h1⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨z1, b1, b2, b3⟩ := ih e1
    refine ⟨z1 + o, Nat.add_le_add_right b1 _, Nat.add_le_add_right b2 _, ?_⟩
    rw [show (Int.ofNat o) = ((o : Nat) : Int) from rfl, disp_eval, Nat.mod_mod, Nat.add_mod, b3, ← Nat.add_mod]
    congr 1
    change _ = a1 * _ + _
    omega
  | case6 x =>
    intro a l h e
    obtain ⟨n, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have := top_ok ρ e1
    refine ⟨x.eval ρ * 8 % 2 ^ 64, Nat.zero_le _, (Nat.mod_le _ _).trans (Nat.mul_le_mul_right 8 this), ?_⟩
    simp only [Term.eval, op_shl _ _ _ (show 3 ≤ 64 by decide) (show 3 < 2 ^ 32 by decide), Nat.zero_mul, Nat.zero_add]; rfl
  | case7 t =>
    intro a l h e
    obtain ⟨n, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨_, Nat.zero_le _, top_ok ρ e1, by rw [Nat.zero_mul, Nat.zero_add]⟩

/-- An address past the buffer's first 28 bytes, whatever its numbers. -/
def pastT (t : Term) : Bool := (over (strip t)).any fun x => Nat.beq x.1 1 && Nat.ble 28 x.2.1 && Nat.ble x.2.2 (2 ^ 62)
theorem past_num {v b z j o : Nat} (h : v % 2 ^ 64 = (b + z) % 2 ^ 64) (h1 : 28 ≤ z) (h2 : z ≤ 2 ^ 62) (hj : j < 2 ^ 32) (ho : o < 28) (h64 : b + 371311872 ≤ 2 ^ 64) : v + j ≠ b + o := by omega
theorem past_ok {t : Term} (h : pastT t = true) {ρ : Valuation} {b : Nat} (hb : ρ 1036 = b) (h64 : b + 371311872 ≤ 2 ^ 64) : ∀ v, v % 2 ^ 64 = t.eval ρ % 2 ^ 64 → ∀ j < 2 ^ 32, ∀ o < 28, v + j ≠ b + o := by
  intro v hv j hj o ho
  obtain ⟨⟨a, l, m⟩, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
  obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
  obtain ⟨z, z1, z2, z3⟩ := over_ok ρ h1
  rw [strip_eval, Nat.one_mul, hb] at z3
  exact past_num (hv.trans z3) (h3.trans z1) (z2.trans h4) hj ho h64

/-- The lines that use the first 28 bytes. -/
def firstU : List (Nat × Nat × Nat) := [(1132, 0, 4), (1135, 0, 4), (1137, 0, 4), (1144, 16, 20), (1155, 20, 28), (1163, 16, 20), (1165, 20, 28), (5411, 4, 8), (5414, 4, 8), (5416, 4, 8)]
def pastRead (p : Nat) : Bool := gwr (line p).2 || (gtaps (line p).2).isEmpty || deadW p || inTab p 28 371311872 || Nat.ble 118 p && ((gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any pastT) || firstU.any fun x => Nat.beq x.1 p && inTab p x.2.1 x.2.2
theorem pastReads : ((List.range len).all pastRead) = true := by decide +kernel

namespace World
/-- **Who uses one of the buffer's first 28 bytes**: a thread itself, at one of ten lines, by a word that the line names. -/
theorem first_use {N : Nat → Nat} (TN : Totals W N) {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (h28 : o < 28) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ ∃ x ∈ firstU, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2 := by
  obtain rfl := Option.some.inj (ho.symm.trans (W.set.arr_loc .buffer (show o < 371311872 by omega)))
  rcases dev_use TN hl hi with ⟨t, i, j, b, rc, hev, hr, hv, hp, -, -, -, -, y, g1, v, j', g4, g5, -, g7⟩ | ⟨-, ⟨o', h1, -, h2⟩ | ⟨-, ⟨o', h1, -, h2⟩ | ⟨y, hy, m, hm, h2⟩⟩⟩
  · refine ⟨t, i, j, b, rc, hev, hr, hv, hp, ?_⟩
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have g8 : v + j' = bufA k + o := KLaunch.allocLoc_inj g7 ho
    have sub : ∀ x ∈ headL, x ∈ firstU := by decide
    have hok := List.all_eq_true.1 pastReads _ (List.mem_range.2 (W.nx hr).lt)
    change pastRead (W.pc t i) = true at hok
    unfold pastRead at hok
    rw [not_dead hil hp] at hok
    simp only [Bool.or_eq_true, Bool.or_false] at hok
    rcases hok with (((hok | hok) | hok) | hok) | hok
    · obtain ⟨x, h5, h6⟩ := put_low hil hp hok g1 g4 g5 g8 h28
      exact ⟨x, sub x h5, h6⟩
    · rw [List.isEmpty_iff.1 hok] at g1; cases g1
    · have := (table_at hil hp hok g1 g4 g5 g8).1; omega
    · exfalso
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
      have h5 := List.all_eq_true.1 hok.2 y g1
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h5
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h5.2
      have N := W.nx hr
      have h8 := rd_ok N.win N.lt32 N.on.2 h6
      rw [g4] at h8
      exact past_ok h7 (buf hil.le hp hok.1 N.lt) (buf_room W).2.1 v (by rw [Option.some.inj h8]) j' (by omega) o h28 g8
    · obtain ⟨x, h5, h6⟩ := List.any_eq_true.1 hok
      rw [Bool.and_eq_true, Nat.beq_eq] at h6
      exact ⟨x, h5, h6.1, table_at hil hp h6.2 g1 g4 g5 g8⟩
  · have := KLaunch.allocLoc_inj h2 ho; omega
  · have := KLaunch.allocLoc_inj h2 ho; omega
  · rw [W.set.arr_loc y hm] at h2
    have h2 := (Loc.heap.inj (Option.some.inj h2)).1
    cases y <;> first | exact absurd hy (by decide) | cases h2
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.first_use
