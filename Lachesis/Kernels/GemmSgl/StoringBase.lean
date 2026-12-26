import Kernels.GemmSgl.MultBase
import Proofs.Kit.AluTotal

/-! # Small facts for the storing warps -/

namespace Lachesis.GemmSgl
open Front Flow

variable {x y p q r u b l n c v w o o' z : Nat}

theorem own_row {k : KLaunch} {c : Nat} {a : Nat → Nat} : ownRow k c a v % 128 = 0 ∧ ownRow k c a v < 4294967296 := by unfold ownRow; omega
/-- The places of a row's four parts. -/
theorem xors (l : Nat) : l / 2 % 4 ^^^ 0 = l / 2 % 4 ∧ l / 2 % 4 ^^^ 1 = l / 2 % 4 + 1 - 2 * (l / 2 % 2) ∧ l / 2 % 4 ^^^ 2 = l / 2 % 4 + 2 - 4 * (l / 4 % 2) ∧ l / 2 % 4 ^^^ 3 = l / 2 % 4 + 3 - 2 * (l / 2 % 2) - 4 * (l / 4 % 2) := by
  have e1 : l / 2 % 2 = l / 2 % 4 % 2 := by omega
  have e2 : l / 4 % 2 = l / 2 % 4 / 2 := by omega
  rw [e1, e2]
  have := Nat.mod_lt (l / 2) (show 4 > 0 by decide)
  generalize l / 2 % 4 = x at *
  obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  all_goals decide

/-- A fact about the 128 lanes of these warps, one by one. -/
theorem lanes {P : Nat → Prop} (h : ∀ l : Fin 128, P l.val) (hl : l < 128) : P l := h ⟨l, hl⟩

/-- The comparisons with a sign. -/
theorem leLow (hx : x < 2 ^ 32) (hn : n < 2 ^ 31) : AluOp.apply (.setp .le 32 true) [n, x] = ind (¬Low x n) :=
  (a_les ..).trans (ind_congr (by unfold Low toInt; omega))
theorem geLow2 (hx : x < 128) (hn : n < 2 ^ 32) : AluOp.apply (.setp .ge 32 true) [x, n] = ind (¬Low2 x n) :=
  (a_ges ..).trans (ind_congr (by unfold Low2 toInt; omega))
/-- The text's one test for both: the smaller of two differences is below 1. -/
theorem minUp (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.setp .lt 32 true) [AluOp.apply (.min 32 true) [x, y], 1] = ind (¬((0 < x ∧ x < 2 ^ 31) ∧ 0 < y ∧ y < 2 ^ 31)) := by
  refine (a_lts ..).trans (ind_congr ?_)
  change toInt 32 (if decide (toInt 32 y < toInt 32 x) = true then y % 2 ^ 32 else x % 2 ^ 32) < toInt 32 1 ↔ _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [decide_eq_true_eq]
  split <;> simp only [toInt] at * <;> omega
theorem subWrap (hx : x < 2 ^ 31) (hy : y < 2 ^ 32) : ofInt 32 ((x : Int) - y) = (x + (2 ^ 32 - y)) % 2 ^ 32 := by unfold ofInt; omega
theorem orNot {p q : Prop} [Decidable p] [Decidable q] : AluOp.apply (.or 1) [ind (¬p), ind (¬q)] = ind (¬(p ∧ q)) := ind_or.trans (ind_congr (by tauto))

/-- An address behind another. -/
theorem sBack (hr : r < 4) (ho : o < 2 ^ 20) (hx : x = (2 ^ 32 - y) % 2 ^ 32) (h : o' + y = o) : AluOp.apply (.add 32) [adr r o, x] = adr r o' := by
  subst hx; refine (a_add ..).trans ?_; rw [adr_eq, adr_eq]; omega
theorem sWrap (hr : r < 4) (ho : o' < 2 ^ 20) (h : (o + x) % 2 ^ 32 = o' ∧ o < 2 ^ 20 ∧ x < 2 ^ 32) : AluOp.apply (.add 32) [adr r o, x] = adr r o' := by
  refine (a_add ..).trans ?_; rw [adr_eq, adr_eq]; omega
/-- A scale's address: of the first of 128 rows or columns, from the square's name with its sign, and the lane's beside it. -/
theorem scaleAddr (h1 : (AluOp.cvt 64 32 true).gives [x] p) (h2 : (AluOp.or 64).gives [p, l] q) (h3 : (AluOp.shl 64).gives [q, 2] r) (h4 : (AluOp.add 64).gives [b, r] u) (hx : x % 128 = 0) (hl : l < 128) (hs : x < 2 ^ 31) : u = (b + 4 * (x + l)) % 2 ^ 64 := by
  have e1 : p = x := by
    rw [(gives_apply rfl).1 h1]; change ofInt 64 (toInt 32 x) = x
    rw [toInt_small hs]; exact ofInt_nat (by omega)
  subst e1
  have e2 : q = p + l := by
    rw [(gives_apply rfl).1 h2]; change (p ||| l) % 2 ^ 64 = _
    have := below (j := 7) hx hl rfl (show p + l < 2 ^ 32 by omega)
    change (p ||| l) % 2 ^ 32 = _ at this
    have h7 : p ||| l < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
    rw [Nat.mod_eq_of_lt h7] at this; rw [this]; omega
  have e3 : r = 4 * q := by rw [(gives_apply rfl).1 h3]; exact (a_shl (P := 4) (by decide)).trans (by omega)
  rw [(gives_apply rfl).1 h4, e3, e2]; exact a_add ..
theorem add64_lt (h : (AluOp.add 64).gives [b, r] u) : u < 2 ^ 64 := by rw [(gives_apply rfl).1 h]; exact Nat.mod_lt _ (by decide)
theorem fresh {ds : List Reg} {b : Regs} (h : (ds.all fun x => (b.lookup x).isNone) = true) : ∀ x e, b.lookup x = some e → x ∉ ds := fun x e hx hm => by
  have := List.all_eq_true.1 h x hm; rw [hx] at this; cases this

/-- The two float operations give something, whatever their operands. -/
theorem mul_total (xs : List Nat) : ∃ v, (AluOp.flt .mul Lachesis.Float.f32 1 .rn false false).gives xs v := AluOp.exists_result _ (by decide +kernel) xs
theorem cvt_total (xs : List Nat) : ∃ v, (AluOp.fcvt (.flt Lachesis.Float.f32) Lachesis.Float.bf16 2 1 .rn false false false).gives xs v := AluOp.exists_result _ (by decide +kernel) xs

theorem two {x0 x1 a b0 b1 p0 q0 p1 q1 v : Nat} (h1 : (AluOp.flt .mul Lachesis.Float.f32 1 .rn false false).gives [b0, x0] p0) (h2 : (AluOp.flt .mul Lachesis.Float.f32 1 .rn false false).gives [a, p0] q0) (h3 : (AluOp.flt .mul Lachesis.Float.f32 1 .rn false false).gives [b1, x1] p1) (h4 : (AluOp.flt .mul Lachesis.Float.f32 1 .rn false false).gives [a, p1] q1)
    (h5 : (AluOp.fcvt (.flt Lachesis.Float.f32) Lachesis.Float.bf16 2 1 .rn false false false).gives [q1, q0] v) : Two x0 x1 a b0 b1 v := ⟨_, _, _, _, h1, h2, h3, h4, h5⟩

/-- `V` holds the 32 scaled sums at hand, two in a word; `r` is the row's scale. -/
def Ready (q : St) (r : Nat) (V : Nat → Nat) : Prop := ∀ i < 16, Two (q.sums (2 * i)) (q.sums (2 * i + 1)) r (q.col (2 * i)) (q.col (2 * i + 1)) (V i)
theorem upto16 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ i < 16, P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12 | 13, _ => h13 | 14, _ => h14 | 15, _ => h15
  | _ + 16, h => absurd h (by omega)

/-- Four of the scales at hand replaced. -/
def four (f : Nat → Nat) (i x0 x1 x2 x3 : Nat) (j : Nat) : Nat := if j / 4 = i then (if j % 4 = 0 then x0 else if j % 4 = 1 then x1 else if j % 4 = 2 then x2 else x3) else f j

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry} {v j i mm : Nat}

theorem Go.cols4 (h : Setup k d) {c i' x0 x1 x2 x3 : Nat} {y : Src Reg} (hp : Nat.blt pc 1783 = true) (hc : text.line pc = (none, .ld .weak (.sp .shared) 4 [x0, x1, x2, x3] y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b y = some (adr (rk k t.1) (scaleAt (4 * c)))) (hc' : c < 32) (hi' : c % 8 = i')
    (cont : ∀ e0 e1 e2 e3, Go k d t a n (pc + 1) m cl { q with col := four q.col i' e0 e1 e2 e3 } ((x3, e3) :: (x2, e2) :: (x1, e1) :: (x0, e0) :: b) F) :
    Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .cols c, false⟩ :: F) := by
  refine .cols h hp hc hi hm ha hc' fun f hf => ?_
  have e : f = four q.col i' (f (4 * i')) (f (4 * i' + 1)) (f (4 * i' + 2)) (f (4 * i' + 3)) := by
    subst hi'; funext j; unfold four
    split
    · have : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp only [h] <;> congr 1 <;> omega
    · exact hf j (by assumption)
  have := cont (f (4 * i')) (f (4 * i' + 1)) (f (4 * i' + 2)) (f (4 * i' + 3))
  rw [← e, ← hi'] at this; exact this

/-- The scales at hand are known by the thread's state alone. -/
theorem Go.forget {s : St} {p r : Nat} (B : (Nat → Nat) → Regs) (e : b = B s.col) (hp : s.ptr = p) (hr : s.row = r) (H : ∀ q1 : St, q1.ptr = p → q1.row = r → Go k d t a n pc m cl q1 (B q1.col) F) : Go k d t a n pc m cl s b F := by
  subst e; exact H s hp hr

theorem Setup.top (h : Setup k d) {A : Arr} (hA : A ≠ .out) : A.addr k + A.size k ≤ 2 ^ 64 := by
  obtain ⟨B, hB, h1, h2⟩ := KLaunch.Written.buffer (h.host.written A hA)
  have := (h.admits.below B hB).le; omega
theorem Setup.scaleTop (h : Setup k d) : (0 < Arr.tokenScale.addr k ∧ Arr.tokenScale.addr k < 2 ^ 64) ∧ 0 < Arr.weightScale.addr k ∧ Arr.weightScale.addr k < 2 ^ 64 := by
  have h1 := h.top (A := .tokenScale) nofun; have h2 := h.top (A := .weightScale) nofun; have := h.host.rows; have := h.host.columns
  have h3 := h.host.aligned.2 .tokenScale (by simp); have h4 := h.host.aligned.2 .weightScale (by simp)
  simp only [Arr.size] at h1 h2
  omega
/-- An address some way behind one read from a register. -/
theorem dAt {b : Regs} {x r o o' c : Nat} (h : b.lookup x = some (adr r o)) (hr : r < 4) (ho : o + c < 2 ^ 20) (e : o + c = o') : opd (win t) b (.disp x 32 c) = some (adr r o') := by
  subst e
  have := adr_lt hr ho
  rw [← adr_add] at this ⊢
  simp only [opd, h, Option.map_some]
  exact congrArg some (ofInt_nat (by omega))
/-- The scales that a square's lanes load. -/
theorem eachRow (h : Setup k d) {c l u v : Nat} (hR : Real k a v → ownRow k c a v < 2 ^ 31) (e : ownRow k c a v < 2 ^ 31 → u = (Arr.tokenScale.addr k + 4 * (ownRow k c a v + l)) % 2 ^ 64) (hl : l < 128) (hL : Up (ownRow k c a v + l) (M k)) :
    (ownRow k c a v + l < M k ∧ u = Arr.tokenScale.addr k + 4 * (ownRow k c a v + l)) ∨ 0 < v + 1 ∧ ¬Real k a (v + 1 - 1) := by
  by_cases hr : Real k a v
  · have hx := hR hr
    have ht := h.top (A := .tokenScale) nofun
    have hn := h.sizes
    simp only [Arr.size] at ht
    have hm : ownRow k c a v % 128 = 0 := own_row.1
    have : ownRow k c a v + l < M k := by unfold Up at hL; omega
    exact .inl ⟨this, by rw [e hx]; omega⟩
  · exact .inr ⟨Nat.succ_pos _, hr⟩
theorem eachCol (h : Setup k d) {c l u v : Nat} (hR : Real k a v → firstCol k c a v < 2 ^ 31) (e : firstCol k c a v < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * (firstCol k c a v + l)) % 2 ^ 64) (hL : Low2 l ((N k + (2 ^ 32 - firstCol k c a v)) % 2 ^ 32)) :
    (firstCol k c a v + l < N k ∧ u = Arr.weightScale.addr k + 4 * (firstCol k c a v + l)) ∨ 0 < v + 1 ∧ ¬Real k a (v + 1 - 1) := by
  by_cases hr : Real k a v
  · have hx := hR hr
    have ht := h.top (A := .weightScale) nofun
    have hn := h.sizes
    simp only [Arr.size] at ht
    have : firstCol k c a v + l < N k := by unfold Low2 at hL; omega
    exact .inl ⟨this, by rw [e hx]; omega⟩
  · exact .inr ⟨Nat.succ_pos _, hr⟩
/-- A square of the grid lies below 2 ^ 31 both ways. -/
theorem real_small (h : Setup k d) (hr : Real k a v) : ownRow k t.1 a v < 2 ^ 31 ∧ firstCol k t.1 a v < 2 ^ 31 := by
  have key : ∀ X Y, X < k.grid.1 → Y < k.grid.2.1 → X % 2 = 0 → Y % 2 = 0 → corner k t.1 a v = (X, Y, (corner k t.1 a v).2.2) → ownRow k t.1 a v < 2 ^ 31 ∧ firstCol k t.1 a v < 2 ^ 31 := fun X Y hX hY h2 h3 e => by
    have hg := h.host.grid; have hs := h.sizes
    unfold ownRow firstCol down2 across2; rw [e]
    by_cases ht : turned k <;> simp only [ht, ite_true, ite_false] at hg ⊢ <;> rw [hg] at hX hY <;> simp only [down, across] at hX hY <;> omega
  have hp := h.place t.1.isLt
  cases v with
  | zero => exact key _ _ (by omega) (by omega) (by omega) (by omega) rfl
  | succ v =>
    obtain hr | ⟨p, hp'⟩ := hr
    · cases hr
    simp only [Nat.add_sub_cancel, clcAnswer] at hp'
    split at hp'
    · cases hp'
    split at hp'
    · cases hp'
    split at hp'
    · rename_i hx
      change bits (a v) 0 32 < _ ∧ bits (a v) 32 16 < _ ∧ bits (a v) 48 16 < _ ∧ k.clusters.clu (linearIndex k.grid (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16)) = linearIndex k.grid (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16) at hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have hc := linearIndex_lt (e := k.grid) (p := (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16)) h1 h2 h3
      have hq := h.place hc
      rw [pos_linearIndex h1 h2] at hq
      obtain ⟨e, -, -, hq⟩ := hq
      have h0 := h.rk_bl hc (r := 0) (by decide)
      rw [← h.clu_eq, h4, hq] at h0
      have e1 := (Prod.mk.inj e).1; have e2 := (Prod.mk.inj (Prod.mk.inj e).2).1
      rw [← e1, ← e2] at h0
      exact key _ _ h1 h2 (by omega) (by omega) rfl
    · cases hp'

theorem scaleOpd {o : Nat} (h : 1024 + 16896 + 4 * c = o) : opd (win t) b (.shared o) = some (adr (rk k t.1) (scaleAt c)) := by
  rw [adr_eq]; subst h; change some (rk k t.1 * 2 ^ 24 + _) = _; exact congrArg some (by unfold scaleAt; omega)
end

end Lachesis.GemmSgl
