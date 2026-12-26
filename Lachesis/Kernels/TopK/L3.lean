import Kernels.TopK.K4
import Kernels.TopK.L2

/-! # SINGLE1's ending: its trees in the normal forms -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k}
theorem a_shl2 {x : Nat} : (AluOp.shl 32).apply [x, 2] = 4 * x % 2 ^ 32 := by rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
/-- An address from an index, and the one that is stepped. -/
theorem ixA {z i off p : Nat} (hp : p = (z + 4 * i + off) % 2 ^ 32) : dis 32 ((AluOp.add 32).apply [z, (AluOp.shl 32).apply [i, 2]]) off = dis 32 p 0 := by
  have o (x j : Nat) : dis 32 x (j : Nat) = (x + j) % 2 ^ 32 := by unfold dis ofInt; omega
  have := o p 0
  rw [show ((0 : Nat) : Int) = 0 from rfl] at this
  rw [this, o, a_add, a_shl2]; omega
set_option maxRecDepth 100000 in
/-- SINGLE1's loop over the chosen counts its rounds, and has its addresses from the index. -/
theorem chY {F s tot rm na ne lo hi cn : Nat} (hc : cn < 3072) : ∀ {m i c ptr g c' : Nat}, ptr = (win k t + 1280 + 4 * i + 148096) % 2 ^ 32 → g = (AluOp.add 32).apply [i, lo] → c' = (c + (2 ^ 32 - (cn / 1024 + 1) % 4)) % 2 ^ 32 →
    T12762 (t := t) F m s tot rm na ne lo hi cn i c = chT (v41 k t) s (T12820 (t := t) F s tot rm ne hi) m ptr g c'
  | 0, _, _, _, _, _, _, _, _ => rfl
  | m + 1, i, c, ptr, g, c', h1, h2, h4 => by
    have e4 : (AluOp.and 32).apply [(AluOp.add 32).apply [(AluOp.shr 32 false).apply [cn, 10], 1], 3] = (cn / 1024 + 1) % 4 := by
      rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow, a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have Y : T12769 (t := t) F (T12762 (t := t) F m) s tot rm na ne lo hi cn i c = br ((AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [c', 1], 0]) (T12820 (t := t) F s tot rm ne hi) (chT (v41 k t) s (T12820 (t := t) F s tot rm ne hi) m ((AluOp.add 32).apply [ptr, 4096]) ((AluOp.add 32).apply [g, 1024]) ((AluOp.add 32).apply [c', 1])) := by
      unfold T12769
      rw [e4, a_ne, a_ne]
      by_cases hx : (c + 1) % 2 ^ 32 = (cn / 1024 + 1) % 4
      · rw [br_not (by rw [a_add]; omega), br_not (by rw [a_add]; omega)]
        unfold T12774; rw [a_ltu, br_yes (by omega)]
      · rw [br_yes (by rw [a_add]; omega), br_yes (by rw [a_add]; omega)]
        exact chY hc (by rw [h1, a_add, a_add]; omega) (by rw [h2]; simp only [a_add]; omega) (by rw [h4, a_add, a_add]; omega)
    rw [chT_eq, ← Y, h2, ← ixA (off := 148096) h1]; rfl
set_option maxRecDepth 100000 in
theorem midY {F s tot rm na ne lo hi cn i : Nat} (hc : cn < 3072) : T12774 (t := t) F s tot rm na ne lo hi cn i = T12820 (t := t) F s tot rm ne hi := by
  unfold T12774; rw [a_ltu, br_yes (by omega)]
set_option maxRecDepth 100000 in
theorem tiY {F s lim tt : Nat} : ∀ {m q ptr g : Nat}, ptr = (win k t + 1280 + 4 * q + 528) % 2 ^ 32 → g = (AluOp.add 32).apply [tt, q] → T12829 (t := t) F m s q lim tt = tiT (v41 k t) s lim .done m q ptr g
  | 0, _, _, _, _, _ => rfl
  | m + 1, q, ptr, g, h1, h2 => by
    rw [tiT_eq, ← tiY (tt := tt) (q := (AluOp.add 32).apply [q, 1024]) (by rw [h1, a_add, a_add]; omega) (by rw [h2]; simp only [a_add]; omega), h2, ← ixA (off := 528) h1]; rfl
set_option maxRecDepth 100000 in
theorem tyY {F s rm ne hi tot : Nat} : T12820 (t := t) F s tot rm ne hi = tyN F (v41 k t) s rm (v2 k t) ((AluOp.add 32).apply [v10822 k t, 528]) ne hi tot .done := by
  unfold T12820 tyN
  rw [tiY (ptr := (AluOp.add 32).apply [v10822 k t, 528]) (g := (AluOp.add 32).apply [(AluOp.add 32).apply [v2 k t, tot], hi])]
  · rfl
  · rw [v10822, v54, a_shl2, a_add, a_add, show v50 k t = win k t + 1280 from rfl]; omega
  · simp only [a_add]; omega
set_option maxRecDepth 100000 in
theorem emY {F s rm na ne : Nat} (hv : v2 k t < 1024) (hna : na ≤ 2047) : (T12738 (t := t) F s rm na ne).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 1060)) fun a1 =>
    emN F (v41 k t) s na (v2 k t) ((AluOp.add 32).apply [v10822 k t, 148096]) ((AluOp.and 32).apply [a.getD 0 0, 65535]) (fun _ => tyN F (v41 k t) s rm (v2 k t) ((AluOp.add 32).apply [v10822 k t, 528]) ne ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done)
      (tyN F (v41 k t) s rm (v2 k t) ((AluOp.add 32).apply [v10822 k t, 528]) ne ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done) := by
  refine congrArg (Tree.act _) (funext fun a => congrArg (Tree.act _) (funext fun a1 => ?_))
  unfold emN
  rw [← tyY]
  have hv' : (↑t.2 : Nat) < 1024 := hv
  have hg : (AluOp.setp Cmp.ge 32 false).apply [v2 k t, na] = ind (na ≤ v2 k t) := by rw [a_geu]; exact ind_iff (by omega)
  have hn : v2152 k t = 2 ^ 32 - 1 - v2 k t % 2 ^ 32 := rfl
  have hn' : (AluOp.not 32).apply [v2 k t] = v2152 k t := rfl
  rw [hn']
  by_cases hq : na ≤ v2 k t
  · rw [hg, br_pos (ind_ne.2 hq)]; dsimp only; exact (br_pos (ind_ne.2 hq) _ _).symm
  · have hc : (AluOp.add 32).apply [na, v2152 k t] < 3072 := by rw [a_add, hn]; omega
    refine congrArg₂ (br _) (congrArg₂ (br _) ?_ (midY hc)) rfl
    refine chY hc ?_ rfl ?_
    · rw [v10822, v54, a_shl2, a_add, a_add, show v50 k t = win k t + 1280 from rfl]; omega
    · generalize (AluOp.add 32).apply [na, v2152 k t] = cn at *
      rw [a_shr, show Nat.min (10 % 2 ^ 32) 32 = 10 from rfl, Nat.shiftRight_eq_div_pow, a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [show (cn % 2 ^ 32 / 2 ^ 10 + 1) % 2 ^ 32 % 2 ^ 2 % 2 ^ 32 = (cn / 1024 + 1) % 4 by omega]
      have h4 : (cn / 1024 + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize (cn / 1024 + 1) % 4 = x at *
      interval_cases x <;> rfl
set_option maxRecDepth 100000 in
theorem pfY {F s rm na ne : Nat} : ((T12662 (t := t) F s rm na ne).next []).next [] = br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (pfN (win k t) (v0 k t) (T12738 (t := t) F s rm na ne)) (T12738 (t := t) F s rm na ne) := rfl
set_option maxRecDepth 100000 in
theorem snY {F s rm : Nat} : (T12648 (t := t) F s rm).next [] = snN (win k t) (v2 k t) (v0 k t) rm fun na ne => T12662 (t := t) F s rm na ne := rfl
theorem arrY {F s rm na ne : Nat} : ∃ K K', T12662 (t := t) F s rm na ne = .act (.arr 5910) K ∧ K [] = .act (.await (5910 + 1)) K' := ⟨_, _, rfl, rfl⟩
theorem barY {F s rm na ne : Nat} : ∃ K, T12738 (t := t) F s rm na ne = .act (.bar 5985) K := ⟨_, rfl⟩
/-- The least, or the greatest, of the eight blocks' words. -/
def w8 (f : AluOp) (a b : List Nat) : Nat := f.apply [f.apply [f.apply [f.apply [f.apply [f.apply [f.apply [a.getD 0 0, a.getD 1 0], a.getD 2 0], a.getD 3 0], b.getD 0 0], b.getD 1 0], b.getD 2 0], b.getD 3 0]
/-- One key, or the rounds: `x` the least key, `y` the greatest. -/
def sgG (t : Thread k) (F : Nat) (a : SgA) (x y : Nat) : Tree :=
  br ((AluOp.setp Cmp.ne 32 false).apply [x, y])
    (br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (.act (.st (.sp .shared) 4 (win k t + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1536) [0]) fun _ => T12184 (t := t) F a.s a.n x a.ab a.g)
      (T12184 (t := t) F a.s a.n x a.ab a.g)) (T12855 (t := t) F a.s a.n a.b0 a.bz a.pb a.i a.p a.rm a.g a.nl a.bs)
set_option maxRecDepth 100000 in
/-- What follows the cluster's barrier. -/
theorem T12156_next {F : Nat} {a : SgA} : ((a.on (T12156 (t := t) F)).next []).next [] =
    .act (.ld (.sp .shared) 4 4 (win k t + (1280 + 148352))) fun a0 => .act (.ld (.sp .shared) 4 4 (win k t + (1280 + 148384))) fun a1 => .act (.ld (.sp .shared) 4 4 (win k t + (1280 + 148368))) fun a2 => .act (.ld (.sp .shared) 4 4 (win k t + (1280 + 148400))) fun a3 =>
      sgG t F a (w8 (.min 32 false) a0 a2) (w8 (.max 32 false) a1 a3) := rfl
set_option maxRecDepth 100000 in
theorem T12184_next {F s n pv rm g : Nat} : (T12184 (t := t) F s n pv rm g).next [] = br ((AluOp.setp Cmp.eq 32 false).apply [g, 0]) (T12204 (t := t) F F s n pv rm g 0) (T12648 (t := t) F s rm) := by
  unfold T12184 Tree.next
  with_reducible rfl
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.T12184_next
#print axioms Lachesis.TopK.T12156_next
#print axioms Lachesis.TopK.emY
