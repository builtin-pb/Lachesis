import Kernels.MegaMoeEightGpus.Out
import Kernels.MegaMoeEightGpus.OwnCome
import Kernels.MegaMoeEightGpus.Say

/-!
# The last loop: tables, and the numbers of its ballot

A warp adds up the results of its half row, copy by copy. A ballot of its lanes says which copies the row has: bit 6 always, the shared expert's, and bit `p` where the row has an expert at place `p`. It takes copy 6 first, then the others by their places. In each round but the last it asks for the next copy, into the other of two slots, before it waits for this one. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-! ## The ballot's numbers -/

/-- The copy that a warp asks for when `r` is left of its ballot, and what is left then: as lines 5863 to 5866 and 5895 to 5897 reckon them, and 6020 to 6023 and 6050 to 6052. -/
def sel (r : Nat) : Nat := AluOp.apply .selp [AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [r]], 6, AluOp.apply (.setp .lt 32 false) [r, 64]]
def drop (r : Nat) : Nat := AluOp.apply (.xor 32) [AluOp.apply (.shl 32) [1, sel r], r]
/-- What is left of `m` after `j` copies; and the places that are in it. -/
def rest (m : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => drop (rest m j)
def places (m : Nat) : List Nat := (List.range 6).filter fun p => m.testBit p

theorem sel_all : ∀ m < 64, sel (64 + m) = 6 ∧ drop (64 + m) = m := by decide +kernel
theorem rest_all : ∀ m < 64, ∀ j < 7, (rest m j = 0 ↔ (places m).length ≤ j) ∧ (∀ q < (places m).length, q = j → (places m)[q]? = some (sel (rest m j))) ∧ rest m j < 64 := by decide +kernel
theorem places_le (m : Nat) : (places m).length ≤ 6 := (List.length_filter_le _ _).trans (by simp)
theorem mem_places {m p : Nat} : p ∈ places m ↔ p < 6 ∧ m.testBit p = true := by simp [places]
theorem drop_zero : drop 0 = 0 := by decide +kernel
theorem rest_zero {m j : Nat} (hm : m < 64) (hj : j ≤ (places m).length) : rest m j = 0 ↔ j = (places m).length := by
  have := places_le m
  rw [(rest_all m hm j (by omega)).1]; omega
theorem rest_sel {m j : Nat} (hm : m < 64) (hj : j < (places m).length) : (places m)[j]? = some (sel (rest m j)) :=
  (rest_all m hm j (by have := places_le m; omega)).2.1 j hj rfl

theorem xor_turn : ∀ m < 4, AluOp.apply (.xor 32) [m / 2, m % 2] = (m + 1) / 2 % 2 ∧ AluOp.apply (.xor 32) [m % 2, 1] = (m + 1) % 2 := by decide +kernel
theorem xor_turn' (n : Nat) : AluOp.apply (.xor 32) [n / 2 % 2, n % 2] = (n + 1) / 2 % 2 ∧ AluOp.apply (.xor 32) [n % 2, 1] = (n + 1) % 2 := by
  obtain ⟨h1, h2⟩ := xor_turn (n % 4) (Nat.mod_lt _ (by decide))
  rw [show n % 4 / 2 = n / 2 % 2 by omega, show n % 4 % 2 = n % 2 by omega] at h1
  rw [show n % 4 % 2 = n % 2 by omega] at h2
  exact ⟨h1.trans (by omega), h2.trans (by omega)⟩

/-- A ballot of 32 lanes of which lane 6 says yes and the later ones no. -/
theorem ballot_bits (ins : Offers) (h6 : (ins 6).any (·.arg != 0) = true) (h7 : ∀ q : Fin 32, 7 ≤ q.val → (ins q).any (·.arg != 0) = false) :
    ∃ m < 64, voteOf .ballot ins = 64 + m ∧ ∀ q : Fin 32, q.val < 6 → m.testBit q.val = (ins q).any (·.arg != 0) := by
  have key : ∀ f : Fin 32 → Bool, f 6 = true → (∀ q : Fin 32, 7 ≤ q.val → f q = false) → ∃ m < 64, ((List.finRange 32).filter f).foldl (fun a k => a + 2 ^ k.val) 0 = 64 + m ∧ ∀ q : Fin 32, q.val < 6 → m.testBit q.val = f q := by
    intro f h6 h7
    have e : f = fun q => if q.val < 7 then (if q = 0 then f 0 else if q = 1 then f 1 else if q = 2 then f 2 else if q = 3 then f 3 else if q = 4 then f 4 else if q = 5 then f 5 else true) else false := by
      funext q
      split
      · rename_i h
        obtain ⟨q, hq⟩ := q
        have h : q < 7 := h
        interval_cases q <;> first | rfl | exact h6
      · rename_i h; exact h7 q (by omega)
    rw [e]
    generalize f 0 = b0; generalize f 1 = b1; generalize f 2 = b2; generalize f 3 = b3; generalize f 4 = b4; generalize f 5 = b5
    clear e h6 h7
    revert b0 b1 b2 b3 b4 b5
    decide +kernel
  exact key (fun q => (ins q).any (·.arg != 0)) h6 h7

/-! ## The loop's lines -/

/-- Jumps in the loop. -/
def lateJ : List (Nat × Nat) := [(5838, 5843), (5856, 5858), (5862, 5898), (5874, 5894), (6011, 6367), (6019, 6053), (6031, 6049), (6365, 6367), (6366, 6016), (6481, 5835)]
/-- Each line of the loop is reached from the one before it, or by a jump. -/
theorem late_from : ((List.range 648).all fun j => let q := 5835 + j; (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => (Nat.ble 5834 p && Nat.blt p 6483 && Nat.beq q (p + 1) && !([6366, 6482].any (Nat.beq p))) || lateJ.any fun x => Nat.beq x.1 p && Nat.beq x.2 q) = true := by decide +kernel
/-- The loop's numbers: slot and phase at its head; what is left; slot, phase and what is left in a round; what will be left; the next slot and phase. -/
def lateV : List (Nat × Nat) := [(164001, 5835), (164002, 5835), (165024, 5898), (165392, 6016), (165393, 6016), (165394, 6016), (165792, 6053), (166048, 6367), (166161, 6367)]
theorem lateV_ok : (lateV.all fun (v, H) => (List.range len).all fun p => !ownBy p v || Nat.beq p H) = true := by decide +kernel
/-- What is left after a choice, as the lines reckon it from `v`. -/
def leftT8 (v : Nat) : Term := .binary (.xor 32) (.binary (.shl 32) (.lit 1) (.ternary .selp (.unary (.bfind 32 false true) (.unary (.brev 32) (.var v))) (.lit 6) (.binary (.setp .lt 32 false) (.var v) (.lit 64)))) (.var v)
theorem late_edgeA : ((164001, some (Term.lit 0)) ∈ edge 5834 5835 ∧ (164002, some (Term.lit 0)) ∈ edge 5834 5835) ∧ (164001, some (Term.var 166048)) ∈ edge 6481 5835 ∧ (164002, some (Term.var 166161)) ∈ edge 6481 5835 := by decide +kernel
theorem late_edgeB : (165024, some (leftT8 46868)) ∈ edge 5897 5898 ∧ (165792, some (Term.lit 0)) ∈ edge 6019 6053 ∧ (165792, some (leftT8 165394)) ∈ edge 6052 6053 := by decide +kernel
theorem late_edgeC : (165392, some (Term.unary .mov (.var 164001))) ∈ edge 6015 6016 ∧ (165393, some (Term.var 164002)) ∈ edge 6015 6016 ∧ (165394, some (Term.var 165024)) ∈ edge 6015 6016 := by decide +kernel
theorem late_edgeD : (165392, some (Term.unary .mov (.binary (.xor 32) (.var 165392) (.lit 1)))) ∈ edge 6366 6016 ∧ (165393, some (Term.binary (.xor 32) (.var 165393) (.var 165392))) ∈ edge 6366 6016 ∧ (165394, some (Term.unary .mov (.var 165792))) ∈ edge 6366 6016 := by decide +kernel
theorem late_edgeE : (166048, some (Term.binary (.xor 32) (.var 165392) (.lit 1))) ∈ edge 6365 6367 ∧ (166161, some (Term.binary (.xor 32) (.var 165393) (.var 165392))) ∈ edge 6365 6367 := by decide +kernel
theorem late_br : (line 5862 = (some (5208, true), .bra 5898) ∧ look (bankAt 5862) 5208 = some (.binary (.setp .eq 32 false) (.var 46868) (.lit 0))) ∧ (line 6011 = (some (5239, true), .bra 6367) ∧ look (bankAt 6011) 5239 = some (.binary (.setp .eq 32 false) (.var 46868) (.lit 0))) ∧
    (line 6019 = (some (5355, true), .bra 6053) ∧ look (bankAt 6019) 5355 = some (.binary (.setp .eq 32 false) (.var 165394) (.lit 0))) ∧ line 6365 = (some (5384, true), .bra 6367) ∧ look (bankAt 6365) 5384 = some (.binary (.setp .eq 32 false) (.var 165394) (.lit 0)) := by decide +kernel
theorem lz5870 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5835, 0), (6492, 6502, 0)]) [(5870, 1)] q = true := tab_ok (by decide +kernel)
theorem lz6361 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5835, 0), (6492, 6502, 0)]) [(6361, 1)] q = true := tab_ok (by decide +kernel)
theorem lz6027 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5835, 0), (6492, 6502, 0)]) [(6027, 1)] q = true := tab_ok (by decide +kernel)

/-! ## The places in the block's shared memory -/

/-- Where a warp's row lies in slot `s`. -/
def lastAt (w s : Nat) : Nat := 7168 * (8 * s + (w - 8))
/-- The barrier of slot `s` of warp `w`. -/
def lastMb (w s : Nat) : Nat := 229600 + 8 * (2 * (w - 8) + s)
/-- The loads of a round, with where in its row each begins. -/
def lastLd : List (Nat × Nat) := (List.range 14).map fun n => (6066 + 21 * n, 512 * n)
theorem lastMb_ok {w s : Nat} (hw : w < 16) (h8 : 8 ≤ w) (hs : s < 2) : lastMb w s + 8 ≤ smBytes ∧ lastMb w s % 8 = 0 ∧ 229600 ≤ lastMb w s ∧ lastMb w s + 8 ≤ 229728 := by unfold lastMb smBytes; omega
theorem lastAt_ok {w s : Nat} (hw : w < 16) (h8 : 8 ≤ w) (hs : s < 2) : lastAt w s + 7168 ≤ 114688 ∧ lastAt w s % 512 = 0 := by unfold lastAt; omega
end Lachesis.MegaMoeEightGpus
