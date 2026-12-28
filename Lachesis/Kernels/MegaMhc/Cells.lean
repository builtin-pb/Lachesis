import Kernels.MegaMhc.Uses

/-! # Who touches which cell of the Tensor Memory

From the first column `B` that the allocation gave its block, a thread uses 256 columns: A's 128, that are four slots of 32, and D's two slots of 24 from column 128 on. A warp's rows are the sixteen from `32 * (warp % 4)`; the products have those of the 64 lines of a tile, `rowAt v`. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- **What a leg `t` of the thread `u` does with the cell of its block's Tensor Memory in row `r` and column `j`.** -/
inductive CellUse (u : Who) (t : Tag) (p : Place) (wr : Bool) (r j : Nat) : Prop
  /-- Warp 3 allocates, and lane 0 of it frees. -/
  | alloc {el : Bool} {b i : Nat} (ht : t = .first 3 el) (hp : p = .alloc) (hw : wr = true) (hb : b + 8 ≤ 16) (hr : r < 128) (hi : i < 256) (hj : j = 32 * b + i)
  | free {i : Nat} (ht : t = .out3) (hp : p = .dealloc) (hw : wr = true) (hl : u.l = 0) (hr : r < 128) (hi : i < 256) (hj : j = u.base + i)
  /-- A lane of Post's group `g` stores, in a turn of parity `c`, sixteen words to slot `2 * c + g` of A. -/
  | store {g q k c i : Nat} {el : Bool} (ht : t = .postK g el q k) (hc : c < 2) (hp : p = .tcSt (2 * c + g)) (hw : wr = true) (hi : i < 16) (hr : r = 32 * (u.w % 4) + (u.l / 4 + 8 * (i % 4 / 2))) (hj : j = u.base + 32 * (2 * c + g) + (8 * (i / 4) + 2 * (u.l % 4) + i % 2))
  /-- Warp 2's elected lane multiplies: it reads eight columns of A, those of positions `8 * i` of stream `s`' part. -/
  | mulA {q k o x i s v z : Nat} {acc : Bool} (ht : t = .mulK true q k) (hk : k < 4 ∧ i < 4 ∧ s < 4) (hp : p = .mma q (4 * i + s) o x acc) (hw : wr = false) (hv : v < 64) (hz : z < 8) (hr : r = rowAt v) (hj : j = u.base + 8 * (4 * i + s) + z)
  /-- And it adds the product to slot `q` of D, that it reads unless the product is the first. -/
  | mulD {q k n o x v z : Nat} {acc : Bool} (ht : t = .mulK true q k) (hp : p = .mma q n o x acc) (hw : wr = true ∨ acc = true) (hv : v < 64) (hz : z < 24) (hr : r = rowAt v) (hj : j = u.base + 128 + 24 * q + z)
  /-- A lane of a draining warp loads its two rows of slot `q % 2` of D: eight words of the first sixteen columns, four of the other eight. -/
  | load {w12 el h last more : Bool} {q i : Nat} (ht : t = .drain w12 el q h last) (hp : p = .tcLd (q % 2) more) (hw : wr = false) (hi : i < if more then 4 else 8) (hr : r = 32 * (u.w % 4) + (u.l / 4 + 8 * (i % 4 / 2)))
      (hj : j = u.base + 128 + 24 * (q % 2) + (if more then 16 else 0) + (8 * (i / 4) + 2 * (u.l % 4) + i % 2))

/-- The check: which places in the Tensor Memory a leg may have. -/
def cellsOk : Tag → Place → Bool
  | .first 3 _, .alloc => true
  | .out3, .dealloc => true
  | .postK g _ _ _, .tcSt m => decide (m % 2 = g ∧ m < 4)
  | .mulK true q k, .mma q' r _ _ _ => decide (q' = q ∧ k < 4 ∧ r < 16)
  | .drain _ _ q _ _, .tcLd q' _ => decide (q' = q % 2)
  | _, .quiet | _, .sm .. | _, .gl .. | _, .scale | _, .fill .. | _, .save .. => true
  | _, _ => false
set_option maxRecDepth 100000 in
theorem cells_ok : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some p => cellsOk t p | none => false) = true := by decide +kernel

theorem cell_use {u : Who} {t : Tag} {p : Place} (h : cellsOk t p = true) {k : Job} {ρ : Valuation} {c d r j : Nat} {wr : Bool} (H : p.Hits k ρ c u.w u.l d u.base wr (cl k c r j)) : CellUse u t p wr r j := by
  have cl_eq : ∀ {r j r' j' : Nat}, cl k c r j = cl k c r' j' → r = r' ∧ j = j' := by simp
  have ne_gl : ∀ {b r j o'}, cl k c r j ≠ gl k b o' := by simp [gl]
  have ne_sm : ∀ {o r j}, cl k c r j ≠ sm k c o := by simp [sm]
  have ne_plain : ∀ {r j}, ¬Plain k (cl k c r j) := fun h => have ⟨_, e, _, h, _⟩ := h.apart; h _ _ _ (Prod.mk.inj e).2.symm
  unfold cellsOk at h
  split at h <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain h | ⟨hw, ⟨_, _, e⟩ | ⟨q, hq, b, i, hi, hb, e⟩⟩ := H
    · exact (ne_plain h).elim
    · exact (ne_sm e).elim
    · obtain ⟨rfl, e'⟩ := cl_eq e; clear e; exact .alloc rfl rfl hw hb hq hi e'
  · obtain h | ⟨hw, hl, q, hq, i, hi, e⟩ := H
    · exact (ne_plain h).elim
    · obtain ⟨rfl, e'⟩ := cl_eq e; clear e; exact .free rfl rfl hw hl hq hi e'
  · rename_i g el q k' m
    obtain h' | ⟨hw, i, hi, e⟩ := H
    · exact (ne_plain h').elim
    · obtain ⟨e1, e2⟩ := cl_eq e
      have em : m = 2 * (m / 2) + g := by omega
      exact .store (c := m / 2) rfl (by omega) (by rw [← em]) hw hi e1 (by rw [← em]; exact e2)
  · rename_i q k' q' n o x acc
    obtain ⟨rfl, hk, hn⟩ := h
    have en : n = 4 * (n / 4) + n % 4 := by omega
    obtain ⟨v, hv, ⟨hw, z, hz, e⟩ | ⟨-, _, -, _, -, e⟩ | ⟨hw, z, hz, e⟩⟩ := H
    · obtain ⟨e1, e2⟩ := cl_eq e
      exact .mulA (i := n / 4) (s := n % 4) rfl ⟨hk, by omega, by omega⟩ (by rw [← en]) hw hv hz e1 (by rw [← en]; exact e2)
    · exact (ne_sm e).elim
    · obtain ⟨e1, e2⟩ := cl_eq e
      exact .mulD rfl rfl hw hv hz e1 e2
  · subst h
    obtain h' | ⟨hw, i, hi, e⟩ := H
    · exact (ne_plain h').elim
    · obtain ⟨e1, e2⟩ := cl_eq e
      exact .load rfl rfl hw hi e1 e2
  · obtain h' | ⟨_, _, _, e⟩ := H; exacts [(ne_plain h').elim, nomatch (Prod.mk.inj e).2]
  · obtain ⟨-, _, -, e⟩ := H; exact (ne_sm e).elim
  · obtain ⟨-, _, -, _, _, -, -, e⟩ := H; exact (ne_gl e).elim
  · obtain ⟨-, _, -, e⟩ := H; exact (ne_gl e).elim
  · obtain ⟨-, ⟨_, -, e⟩ | ⟨_, -, e⟩⟩ | ⟨-, _, -, _, -, e⟩ := H
    exacts [(ne_sm e).elim, (ne_sm e).elim, (ne_gl e).elim]
  · obtain ⟨_, -, _, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := H
    exacts [(ne_sm e).elim, (ne_gl e).elim]

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- **Who touches the cell in row `r` and column `j` of block `c` of launch `κ`**, and what for. -/
theorem Ways.cells_all {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c r j : Nat} (hl : X.H.In e (cl ⟨S, κ⟩ c r j)) :
    ∃ (t : Thread ⟨S, κ⟩) (n : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ n x it p wr ∧ CellUse (W.who ⟨κ, t⟩) x.1 p wr r j ∧
      ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ n) t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base wr l' := by
  obtain ⟨⟨κ', t⟩, n, x, it, p, wr, U, h⟩ := W.touches hi hm
  obtain ⟨l', h1, h2⟩ := h _ hl
  obtain ⟨rfl, rfl, rfl⟩ := cl_of X h2 h1
  refine ⟨t, n, x, it, p, wr, rfl, U, ?_, h⟩
  have hp := List.all_eq_true.1 (List.all_eq_true.1 cells_ok x.1 (Tag.mem_all _ (Who.okay (W.fits _) U.tag))) it U.item
  rw [U.place] at hp
  rw [← W.isW, ← W.isL] at h2
  exact cell_use hp h2
theorem Ways.cells {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c r j : Nat} (hl : X.H.In e (cl ⟨S, κ⟩ c r j)) :
    ∃ (t : Thread ⟨S, κ⟩) (n : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use e ⟨κ, t⟩ n x it p wr ∧ CellUse (W.who ⟨κ, t⟩) x.1 p wr r j :=
  let ⟨t, n, x, it, p, wr, h1, h2, h3, _⟩ := W.cells_all hi hm hl; ⟨t, n, x, it, p, wr, h1, h2, h3⟩
end
end Lachesis.MegaMhc
