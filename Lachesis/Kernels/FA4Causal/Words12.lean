import Kernels.FA4Causal.Lead

/-! # Warp 12's words: descriptors, and products under a guard -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

/-! ## Descriptors -/

/-- The lower half of the queries' `i`-th descriptor, and the whole; the keys' and the values' in stage `st`. -/
def dLo (u i : Nat) : Nat := descK (qAt u) + nudge i
def dQ (u i : Nat) : Nat := descK (qAt u) + nudge i + 2 ^ 32 * hiDesc
def dK (st i : Nat) : Nat := descK (kAt st) + nudge i + 2 ^ 32 * hiDesc
def dV (st i : Nat) : Nat := descV (kAt st) + 128 * i + 2 ^ 32 * hiDesc

theorem descQ_eq : descK (qAt 0) = 69888 ∧ descK (qAt 1) = 71936 := by unfold descK; rw [adr_eq, adr_eq]; decide
theorem descKV_lt {st : Nat} (h : st < 3) : descK (kAt st) < 2 ^ 27 ∧ descV (kAt st) < 2 ^ 27 := by
  unfold descK descV; rw [adr_eq]; interval_cases st <;> decide

theorem pack_hi {x : Nat} (h : x < 2 ^ 32) : AluOp.apply (.pack 32) [x, hiDesc] = x + 2 ^ 32 * hiDesc := by
  change x % 2 ^ 32 + 2 ^ 32 * (hiDesc % 2 ^ 32) = _
  rw [Nat.mod_eq_of_lt h]; rfl

section
variable {i : Nat}
theorem nudge_lt (h : i < 8) : nudge i < 2 ^ 11 := by unfold nudge; omega
theorem dQ_lo {u : Nat} (hu : u < 2) (h : i < 8) : bits (dQ u i) 0 32 = dLo u i ∧ bits (dQ u i) 32 32 = hiDesc := by
  obtain ⟨h0, h1⟩ := descQ_eq
  interval_cases u <;> unfold dQ dLo <;> simp only [h0, h1] <;> interval_cases i <;> decide
theorem dQ_down (h : i < 8) : AluOp.apply (.add 32) [dLo 1 i, 4294965248] = dLo 0 i := by
  obtain ⟨h0, h1⟩ := descQ_eq; have := nudge_lt h; rw [a_add]; unfold dLo; omega
theorem dQ_up (h : i < 8) : AluOp.apply (.add 32) [dLo 0 i, 2048] = dLo 1 i := by
  obtain ⟨h0, h1⟩ := descQ_eq; have := nudge_lt h; rw [a_add]; unfold dLo; omega
theorem dQ_pack {u : Nat} (hu : u < 2) (h : i < 8) : AluOp.apply (.pack 32) [dLo u i, hiDesc] = dQ u i :=
  pack_hi (by obtain ⟨h0, h1⟩ := descQ_eq; have := nudge_lt h; unfold dLo; interval_cases u <;> omega)
theorem dQ_first (h : i < 8) : AluOp.apply (.add 32) [descK (qAt 1), nudge i] = dLo 1 i := by
  obtain ⟨h0, h1⟩ := descQ_eq; have := nudge_lt h; rw [a_add]; unfold dLo; omega
theorem dQ_first0 : AluOp.apply (.pack 32) [descK (qAt 1), hiDesc] = dQ 1 0 := pack_hi (by rw [descQ_eq.2]; decide)
theorem dK_add {st : Nat} (hs : st < 3) (h : i < 8) : AluOp.apply (.add 32) [descK (kAt st), nudge i] = descK (kAt st) + nudge i := by
  have := (descKV_lt hs).1; have := nudge_lt h; rw [a_add]; omega
theorem dK_pack {st : Nat} (hs : st < 3) (h : i < 8) : AluOp.apply (.pack 32) [descK (kAt st) + nudge i, hiDesc] = dK st i :=
  pack_hi (by have := (descKV_lt hs).1; have := nudge_lt h; omega)
theorem dK_pack0 {st : Nat} (hs : st < 3) : AluOp.apply (.pack 32) [descK (kAt st), hiDesc] = dK st 0 := dK_pack (i := 0) hs (by decide)
theorem dV_pack0 {st : Nat} (hs : st < 3) : AluOp.apply (.pack 32) [descV (kAt st), hiDesc] = dV st 0 :=
  pack_hi (by have := (descKV_lt hs).2; omega)
theorem dV_add {st : Nat} (hs : st < 3) (h : i < 8) : AluOp.apply (.add 32) [descV (kAt st), 128 * i] = descV (kAt st) + 128 * i := by
  have := (descKV_lt hs).2; rw [a_add]; omega
theorem dV_step {st : Nat} (hs : st < 3) (h : i < 7) : AluOp.apply (.add 32) [descV (kAt st) + 128 * i, 128] = descV (kAt st) + 128 * (i + 1) := by
  have := (descKV_lt hs).2; rw [a_add]; omega
theorem dV_pack {st : Nat} (hs : st < 3) (h : i < 8) : AluOp.apply (.pack 32) [descV (kAt st) + 128 * i, hiDesc] = dV st i :=
  pack_hi (by have := (descKV_lt hs).2; omega)
end

/-- From a tile's address to its descriptor: three lines (as at 840-842, 988-990). -/
theorem desc1 {o : Nat} (h : o < 2 ^ 30) : AluOp.apply (.shr 32 false) [adr o, 4] = adr o / 16 := by
  rw [a_shr_div (P := 16) (by decide), Nat.mod_eq_of_lt (by rw [adr_eq]; omega)]
theorem desc2 (x : Nat) : AluOp.apply (.and 32) [x, 32704] = x &&& 32704 := a_and (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
theorem desc3 (o : Nat) : AluOp.apply (.or 32) [adr o / 16 &&& 32704, 65536] = descK o :=
  Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide))
theorem desc3' (o : Nat) : AluOp.apply (.or 32) [adr o / 16 &&& 32704, 67108864] = descV o :=
  Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide))
theorem st_kAtA (i : Nat) : AluOp.apply (.add 32) [adr (32768 * (i % 3)), 134144] = adr (kAt (i % 3)) := by rw [adr_add32 (by omega), kAt, Nat.add_comm]
theorem kAt_lt (i : Nat) : kAt (i % 3) < 2 ^ 30 := by unfold kAt; omega

/-- The parity of the reader: it waits for one phase more than the loader. -/
theorem st_next6 (i : Nat) : AluOp.apply (.xor 32) [i / 3 % 2, ind (i % 3 = 2)] = (i + 1) / 3 % 2 := by
  by_cases e : i % 3 = 2
  · rw [ind_one e, a_flip (Nat.mod_lt _ (by decide)) (by decide)]; omega
  · rw [ind_zero e, a_xor_zero (by omega)]; omega
theorem st_odd1 (i : Nat) : Phase.odd .parity (i / 3 % 2) = odd (i / 3 + 1) := par_odd (by omega)

/-! ## Steps -/

theorem Go.unpk (h : Setup k d q) {x y v lo hi : Nat} {a : Src Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .unpack 32 [x, y] a)) (ha : opd 0 b a = some v) (e : bits v 0 32 = lo ∧ bits v 32 32 = hi)
    (cont : Go k d q t n (pc + 1) m ((y, hi) :: (x, lo) :: b) F) : Go k d q t (n + 1) pc m b F := by
  obtain ⟨rfl, rfl⟩ := e
  exact Flow.Go.unpack (h.text t) hp hc ha cont

/-- A product of queries and keys, by the elected lane `x` alone. -/
theorem Go.score (h : Setup k d q) {u st i g x : Nat} {A B a dsc en : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .mma .f16 a 0 A none B dsc [] none en)) (hg : b.lookup g = some (ind (ln t = x)))
    (hu : u < 2) (hst : st < 3) (hi : i < 8) (ha : opd 0 b a = some (128 * u)) (hA : opd 0 b A = some (dQ u i)) (hB : opd 0 b B = some (dK st i)) (hd : opd 0 b dsc = some 136316048) (hen : opd 0 b en = some (if i = 0 then 0 else 1))
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (only (ln t = x) [⟨tt, j, s, .scores u st i⟩] ++ F) := by
  by_cases e : ln t = x
  · rw [show ∀ X, only (ln t = x) X = X from fun X => ite_eq_left e]
    exact Go.scores h hp hc hg (by rw [ind_one e]; decide) hu hst hi ha hA hB hd hen rfl rfl cont
  · rw [show ∀ X, only (ln t = x) X = [] from fun X => ite_eq_right e]
    exact Go.no h hp hc (by rw [hg, ind_zero e]) cont
/-- One of probabilities and values. -/
theorem Go.sum1 (h : Setup k d q) {u st i g x ve : Nat} {acc : Bool} {A B a dsc en : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .mma .f16 a 0 A (some (8 * i)) B dsc [] none en)) (hg : b.lookup g = some (ind (ln t = x)))
    (hu : u < 2) (hst : st < 3) (hi : i < 8) (ha : opd 0 b a = some (256 + 128 * u)) (hA : opd 0 b A = some (64 + 128 * u)) (hB : opd 0 b B = some (dV st i)) (hd : opd 0 b dsc = some 136381584) (hen : opd 0 b en = some ve) (hacc : (ve ≠ 0) ↔ acc = true)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (only (ln t = x) [⟨tt, j, s, .sums u st i acc⟩] ++ F) := by
  by_cases e : ln t = x
  · rw [show ∀ X, only (ln t = x) X = X from fun X => ite_eq_left e]
    exact Go.sums h hp hc hg (by rw [ind_one e]; decide) hu hst hi ha hA hB hd hen hacc rfl rfl cont
  · rw [show ∀ X, only (ln t = x) X = [] from fun X => ite_eq_right e]
    exact Go.no h hp hc (by rw [hg, ind_zero e]) cont


theorem eight_eq (w l t j s u st : Nat) (F : List Entry) : eight W w l t j s u st ++ F = only (l = W.lead w) [⟨t + 1, j, s + 0, .scores u st 0⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 1, .scores u st 1⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 2, .scores u st 2⟩] ++
    (only (l = W.lead w) [⟨t + 1, j, s + 3, .scores u st 3⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 4, .scores u st 4⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 5, .scores u st 5⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 6, .scores u st 6⟩] ++
      (only (l = W.lead w) [⟨t + 1, j, s + 7, .scores u st 7⟩] ++ F))))))) := by
  change only (l = W.lead w) [_, _, _, _, _, _, _, _] ++ F = _
  by_cases e : l = W.lead w
  · simp only [show ∀ X, only (l = W.lead w) X = X from fun X => ite_eq_left e]; rfl
  · simp only [show ∀ X, only (l = W.lead w) X = [] from fun X => ite_eq_right e]; rfl
theorem six_eq (w l t j s u st : Nat) (acc : Bool) (F : List Entry) : six W w l t j s u st 0 6 acc ++ F = only (l = W.lead w) [⟨t + 1, j, s + 0, .sums u st 0 acc⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 1, .sums u st 1 true⟩] ++
    (only (l = W.lead w) [⟨t + 1, j, s + 2, .sums u st 2 true⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 3, .sums u st 3 true⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 4, .sums u st 4 true⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 5, .sums u st 5 true⟩] ++ F))))) := by
  change only (l = W.lead w) [_, _, _, _, _, _] ++ F = _
  by_cases e : l = W.lead w
  · simp only [show ∀ X, only (l = W.lead w) X = X from fun X => ite_eq_left e]; rfl
  · simp only [show ∀ X, only (l = W.lead w) X = [] from fun X => ite_eq_right e]; rfl
theorem two_eq (w l t j s u st : Nat) (acc : Bool) (F : List Entry) : six W w l t j s u st 6 8 acc ++ F = only (l = W.lead w) [⟨t + 1, j, s + 0, .sums u st 6 true⟩] ++ (only (l = W.lead w) [⟨t + 1, j, s + 1, .sums u st 7 true⟩] ++ F) := by
  change only (l = W.lead w) [_, _] ++ F = _
  by_cases e : l = W.lead w
  · simp only [show ∀ X, only (l = W.lead w) X = X from fun X => ite_eq_left e]; rfl
  · simp only [show ∀ X, only (l = W.lead w) X = [] from fun X => ite_eq_right e]; rfl
theorem flag_acc (b : Bool) : (b.toNat ≠ 0) ↔ b = true := by cases b <;> simp
end Lachesis.FA4Causal
