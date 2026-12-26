import Kernels.MegaMoeEightGpus.DataFetch

/-! # What a turn's lanes store in the ring beside the row: its scales, its weight and its origin -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c : Nat}

/-- What a turn is for holds in all of it. -/
theorem Turns.back (hji : j ≤ i) (hi : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m ≤ i → 643 ≤ W.pc t m ∧ W.pc t m < 777) (T : Turns W t i q x c) : Turns W t j q x c := by
  obtain ⟨-, -, -, -, f2⟩ := turn_held
  have f1 : heldT 643 777 (.var (ans 623 0)) = true := by decide +kernel
  have e1 := hold_far (W := W) (t := t) (by decide) hji hi h _ f1
  have e2 := hold_far (W := W) (t := t) (by decide) hji hi h _ f2
  exact ⟨e2.symm.trans T.rank, T.low, e1.symm.trans T.word, T.copy, T.row⟩

/-- The lines that store a word that another line of the turn fetched: the store, its register, the fetch, and where that is known. -/
def seedL : List (Nat × Nat × Nat × List (Nat × Nat)) := [(709, 548, 705, [(706, 710)]), (721, 557, 716, [(717, 722)]), (743, 531, 687, [(688, 777)])]
def seedOk (z : Nat × Nat × Nat × List (Nat × Nat)) : Bool := match z with
  | (P, r, L, D) => domOk L D && within D P && D.all (fun e => Nat.ble 643 e.1 && Nat.ble e.2 777) && !within D L && Nat.blt L P && Nat.ble 643 L && (match rd (bankAt P) (.reg r) with | some z => sameT (strip z) (.var (ans L 0)) | none => false) &&
    (match line P with | (none, .st .weak (.sp .global) 4 _ [y]) => decide (y = .reg r) | _ => false) && match line L with | (none, .ld .weak .generic 4 [_] _) => true | _ => false
theorem seeds_ok : (seedL.all seedOk) = true := by decide +kernel

/-- What a store wrote is its register's number. -/
theorem st_reg (hi : i < (W.runs t).length) {a y : Src Nat} {ls : List Loc} {z n : Nat} (hl : line (W.pc t i) = (none, .st .weak (.sp .global) 4 a [y])) (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨ls, .write .weak z⟩]], []⟩) (hv : (W.st t i).val (env k t) y = some n) : z = n % 2 ^ 32 := by
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.took hl (by rfl)
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, List.mapM_cons, List.mapM_nil, hv] at h
  obtain ⟨v, -, l, -, ys, ⟨n', hn, _, rfl, rfl⟩, h, -⟩ := h
  cases hn
  have := congrArg StepOut.own h
  simp only at this
  cases l with
  | nil => simp at this
  | cons b l => cases l <;> simp at this <;> exact this.2.symm

/-- **A store of a scale's word or of the weight** has what its line fetched: a word of the row's rank's own rows. -/
theorem seed_value (F : Finished W) {P r L : Nat} {D : List (Nat × Nat)} (hx : (P, r, L, D) ∈ seedL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = P) (T : Turns W t i q x c) {ls : List Loc} {z : Nat} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨ls, .write .weak z⟩]], []⟩) {o : Nat}
    (ho : o + 4 ≤ At.sharedInner - At.token) (h4 : o % 4 = 0)
    (addr : ∀ {j} {y : Nat} {a : Src Nat}, j < (W.runs t).length → W.Past t j → W.pc t j = L → Turns W t j q x c → line L = (none, .ld .weak .generic 4 [y] a) → (W.st t j).val (env k t) a = some (C.buffer k.r q + (At.token + o))) :
    ∀ b < 4, z / 256 ^ b % 256 = given k.S (MegaMoeEightGpus.source k.j q) (o + b) := by
  have ok := List.all_eq_true.1 seeds_ok _ hx
  unfold seedOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
  have hP : P < 777 := by simp only [seedL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  obtain ⟨j, g1, g2, g3⟩ := (W.way t).since_dom h1 hi.le (by rw [show (W.st t i).pc = P from hpc]; exact h2) (by rw [show (W.st t i).pc = P from hpc]; unfold tlen; omega)
  have g2 : W.pc t j = L := g2
  have inD : ∀ {m}, j < m → m ≤ i → 643 ≤ W.pc t m ∧ W.pc t m < 777 ∧ W.pc t m ≠ L := fun {m} a b => by
    have h := g3 m a b
    refine ⟨?_, ?_, fun e => by rw [show (W.st t m).pc = L from e, h5] at h; cases h⟩ <;>
    · simp only [within, List.any_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
      obtain ⟨e, e1, e2, e3⟩ := h
      have := List.all_eq_true.1 h3 e e1
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
      change _ ≤ W.pc t m at e2; change W.pc t m < _ at e3; omega
  have hjl : j < (W.runs t).length := by omega
  have Tj : Turns W t j q x c := T.back g1.le hi.le fun m a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · have := inD a b; omega
  split at h10
  swap; · cases h10
  rename_i y a hl
  obtain ⟨n, hn, e1, e2⟩ := fetch_word F hjl (hp.mono g1) (by omega) ((congrArg line g2).trans hl) T.low ho h4 (addr hjl (hp.mono g1.le) g2 Tj hl)
  have e3 := (W.way t).gave hjl (k := 0) (r := y) (by rw [show (W.st t j).pc = L from g2, hl]; rfl) (by decide)
  rw [show (W.st t j).pc = L from g2, e1, Option.getD_some] at e3
  have e4 : W.ρ t i (ans L 0) = W.ρ t (j + 1) (ans L 0) := (W.way t).hold_ans (by decide) (by unfold len; omega) (by omega) hi.le fun m a b => (inD (by omega) b.le).2.2
  split at h8
  swap; · cases h8
  rename_i tm htm
  have N := W.nx (List.getElem?_eq_getElem hi)
  have e5 := rd_ok N.win N.lt32 N.on.2 (a := .reg r) (by rw [show (W.st t i).pc = P from hpc]; exact htm)
  rw [← strip_eval, sameT_eq h8] at e5
  change _ = some (W.ρ t i (ans L 0)) at e5
  rw [e4, e3] at e5
  split at h9
  swap; · cases h9
  rename_i a' y' hl'
  obtain rfl := of_decide_eq_true h9
  have := st_reg hi ((congrArg line hpc).trans hl') hr e5
  rw [this, Nat.mod_eq_of_lt hn]; exact e2
end Lachesis.MegaMoeEightGpus
