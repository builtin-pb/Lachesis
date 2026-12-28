import Kernels.GemmListener.TmemAlloc

/-! # What is done to a cell, and in which order -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
/-- What an access of block `c`'s cell in column `q` is: the grant, the giving back, a product's access to its accumulator (`v` its square), a load. -/
inductive Cel {E : Type} (W : World k d E) (c q : Nat) (e : E) : Prop
  | grant {t i} {b : Nat} {o : Val} (D : W.Do t i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b 16) none o⟩) e) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = fst k c)
  | free {t i x} {o : Val} (D : W.Do t i x 2 (.acc ⟨cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none o⟩) e) (hx : x.act = .dealloc) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = c)
  | sum {t i x rc b0 i0 b1 s q0 v} {acc : Bool} (U : W.Unit t i x rc (rk k c % 2) (.mma (128 * (v % 4)) (256, 128)) b0 i0 e b1) (hx : x.act = .mma s (v % 4) acc q0) (hc : t.1.val = fst k c) (hv : x.v = v + 1) (hq : 128 * (v % 4) ≤ q ∧ q < 128 * (v % 4) + 128)
      (hop : (∃ n, b1.op = .write .weak n) ∨ ¬(x.j = 1 ∧ x.i = 938) ∧ ∃ o, b1.op = .read .weak (.feed .acc) o)
  | load {t i x rc n b0 i0 b1 v n0} {o : Val} (U : W.Unit t i x rc n .tcLd b0 i0 e b1) (hx : x.act = .tcld n0) (hc : t.1.val = c) (hv : x.v = v + 1) (hq : 128 * (v % 4) ≤ q ∧ q < 128 * (v % 4) + 128) (hop : b1.op = .read .weak (.feed .tmem) o)

variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c r q v v' : Nat} {x x' : Entry} {y : Ev Loc} {e a b i0 : E}

theorem cel_at (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e (.cell c r q)) : r < 128 ∧ q < 512 ∧ W.Cel c q e := by
  have h1 : ∀ c' o, Loc.cell c r q ≠ sm c' o := fun _ _ h => by unfold sm at h; cases h
  rcases touch R hi hl .cell with ⟨t, i, x, j, b, D, hT, hl⟩ | ⟨t, i, x, rc, n, c', b0, i0, b1, U, hU, hl⟩
  · generalize hx : x.act = a at hT
    cases hT
    case cells h0 hr =>
      obtain ⟨hw, rfl⟩ := alloc_at R D hx
      rw [← oth_even W.set t.1.isLt hr] at D hl
      have he := fst_even W.set t.1.isLt hr
      rcases List.mem_append.1 hl with h | h <;> obtain ⟨r', hr', q', hq', h⟩ := mem_cells.1 h <;> cases h
      · exact ⟨hr', hq', .grant (by rw [he]; exact D) hw h0 he.symm⟩
      · have e2 : fst k (oth k t.1) = t.1 := (fst_oth W.set t.1.isLt).trans he
        exact ⟨hr', hq', .grant (by rw [e2]; exact D) hw h0 e2.symm⟩
    case freeCells h0 =>
      obtain ⟨r', hr', q', hq', h⟩ := mem_cells.1 hl; cases h
      exact ⟨hr', hq', .free D hx (at_dealloc (R.mem D).1 hx).1 h0 rfl⟩
    case ptrE | ptrO | ptr => exact (not_bytes h1 hl).elim
    all_goals cases List.mem_singleton.1 hl
  · have hm := (R.mem U.doo).1
    generalize hx : x.act = a at hU
    have acc_ {s a q0 n : Nat} {b : Bool} (hu : n < 2) (hx : x.act = .mma s a b q0) (hl : Loc.cell c r q ∈ accFp (bl k t.1 (lead (rk k t.1) + n)) a) : r < 128 ∧ q < 512 ∧ ∃ v, a = v % 4 ∧ n = rk k c % 2 ∧ t.1.val = fst k c ∧ x.v = v + 1 ∧ (128 * (v % 4) ≤ q ∧ q < 128 * (v % 4) + 128) ∧ (b = true → ¬(x.j = 1 ∧ x.i = 938)) := by
      obtain ⟨-, hr, -, v, hv, j, hj, hq, hp, rfl, hb⟩ := at_mma hm hx
      obtain ⟨r', hr', q', hq', h⟩ := mem_acc.1 hl
      have hrt := W.set.rk_lt t.1
      have hlt : lead (rk k t.1) + n < 4 := by unfold lead; omega
      cases h
      have e1 := W.set.rk_bl t.1.isLt hlt
      refine ⟨hr', by omega, v, rfl, by rw [e1]; unfold lead; omega, ?_, hp.1, by omega, fun h => ?_⟩
      · have e2 : lead (lead (rk k t.1) + n) = rk k t.1 := by unfold lead; omega
        unfold fst
        rw [e1, e2, W.set.bl_bl t.1.isLt hlt hrt, W.set.bl_rk t.1.isLt]
      · rw [hb, decide_eq_true_eq] at h; omega
    cases hU with
    | tcld hj =>
      obtain ⟨hw, v, hv, q0, hq0, hp, rfl⟩ := at_tcld hm hx
      have h := List.mem_singleton.1 hl
      have hw8 := W.set.wp_lt t; have hl32 := ln_lt t
      simp only [Loc.cell.injEq] at h
      obtain ⟨rfl, h2, h3⟩ := h
      exact ⟨by omega, by omega, .load U hx rfl hp.1 (by omega) (U.read rfl)⟩
    | write hu =>
      obtain ⟨h1, h2, v, rfl, rfl, h5, h6, h7, -⟩ := acc_ hu hx hl
      exact ⟨h1, h2, .sum U hx h5 h6 h7 (.inl ⟨_, U.write rfl⟩)⟩
    | add hu =>
      obtain ⟨h1, h2, v, rfl, rfl, h5, h6, h7, h8⟩ := acc_ hu hx hl
      exact ⟨h1, h2, .sum U hx h5 h6 h7 (.inr ⟨h8 rfl, _, U.read rfl⟩)⟩

/-- An access by a unit. -/
def IsUnit (W : World k d E) (e : E) : Prop := ∃ i0 b, W.H.ev e = .unit i0 b

theorem Cel.kind (h : W.Cel c q e) : W.IsUnit e ∨ (∃ t i b o, W.Do t i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b 16) none o⟩) e ∧ wp t = 0 ∧ ln t = 0 ∧ t.1.val = fst k c) ∨
    ∃ t i x o, W.Do t i x 2 (.acc ⟨cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none o⟩) e ∧ x.act = .dealloc ∧ wp t = 0 ∧ ln t = 0 ∧ t.1.val = c := by
  cases h with
  | grant D hw h0 hc => exact .inr (.inl ⟨_, _, _, _, D, hw, h0, hc⟩)
  | free D hx hw h0 hc => exact .inr (.inr ⟨_, _, _, _, D, hx, hw, h0, hc⟩)
  | sum U | load U => exact .inl ⟨_, _, U.ev⟩

/-- A unit's access to a cell is data, and what it writes a number. -/
theorem Cel.data (h : W.Cel c q e) (hu : W.IsUnit e) : W.H.Data e ∧ (W.H.Writes e → ∃ n, W.H.wv e = .num n) ∧ W.H.proxy e ≠ .texture ∧ (∀ a, W.H.operand? e ≠ some (.map a)) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have tx : W.H.proxy e ≠ .texture := unit_ne_texture (i := i9) (by simp [issueOf, h9])
  have wr {i0 : E} {b1 : Access Loc E .unit} {n : Nat} (he : W.H.ev e = .unit i0 b1) (h : b1.op = .write .weak n) : W.H.Data e ∧ (W.H.Writes e → ∃ n, W.H.wv e = .num n) ∧ W.H.proxy e ≠ .texture ∧ (∀ a, W.H.operand? e ≠ some (.map a)) := by
    obtain ⟨fp, op⟩ := b1; simp only at h; subst h
    exact ⟨.unit_write he, fun _ => ⟨n, by simp [Exec.wv, acc?, he]⟩, tx, by simp [Exec.operand?, acc?, he, Op.operand?]⟩
  have rd {i0 : E} {b1 : Access Loc E .unit} {o : AsyncOperand} {v : Val} (he : W.H.ev e = .unit i0 b1) (h : b1.op = .read .weak (.feed o) v) (ho : ∀ a, o ≠ .map a) : W.H.Data e ∧ (W.H.Writes e → ∃ n, W.H.wv e = .num n) ∧ W.H.proxy e ≠ .texture ∧ (∀ a, W.H.operand? e ≠ some (.map a)) := by
    obtain ⟨fp, op⟩ := b1; simp only at h; subst h
    exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes], tx, by simpa [Exec.operand?, acc?, he, Op.operand?] using ho⟩
  cases h with
  | grant D | free D => rw [D.ev] at h9; cases h9
  | sum U _ _ _ _ hop =>
    rcases hop with ⟨n, h⟩ | ⟨-, o, h⟩
    · exact wr U.ev h
    · exact rd U.ev h nofun
  | load U _ _ _ _ hop => exact rd U.ev hop nofun
end World
end Lachesis.GemmListener
