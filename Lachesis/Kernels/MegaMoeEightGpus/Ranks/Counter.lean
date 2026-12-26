import Kernels.MegaMoeEightGpus.Ranks.Board

/-!
# A count of calls

A word that one add of 1 steps in each call, and that others read by loads: in call `j` whoever reads it before the step finds what it held at first and `j` more.
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **The word `l`, `b` at first**: `step j a`, `a` adds 1 in call `j`; `load j y`, `y` reads it in call `j`, before that. -/
structure Counts (G : Exec I E) (l : List I.Loc) (b : ℕ) (step load : ℕ → E → Prop) : Prop where
  ne : l ≠ []
  bytes : ∀ x ∈ l, (G.space x).bits = 8
  steps : ∀ {j a}, step j a → Adds G .gpu l 1 a
  loads : ∀ {j y}, load j y → G.Reads y ∧ G.fp y = l ∧ ¬G.Writes y
  writes : ∀ {w x}, x ∈ l → G.Writes w → G.In w x → G.IsInit w ∨ ∃ j, step j w
  init : ∀ {w x i}, G.IsInit w → l[i]? = some x → G.In w x → G.wv w = .num (bits b (8 * i) 8)
  /-- The calls come one after the other. -/
  before : ∀ {i j y}, step j y ∨ load j y → i < j → ∃ a, step i a ∧ G.Cause a y
  after : ∀ {i j x y}, step j x ∨ load j x → step i y → j < i ∨ j = i ∧ load j x → G.Cause x y
  one : ∀ {j a a'}, step j a → step j a' → a = a'
  own : ∀ {j j' a}, step j a → step j' a → j = j'

theorem Counts.value {l : List I.Loc} {b : ℕ} {step load : ℕ → E → Prop} (c : Counts G l b step load) (h : G.Admitted) {j : ℕ} {y : E} (hy : step j y ∨ load j y) :
    G.rv y = .num ((b + j) % 2 ^ (8 * l.length)) := by
  have ev {j a} (ha : step j a) : G.Reads a ∧ G.fp a = l ∧ G.Writes a ∧ ¬G.IsInit a := by
    obtain ⟨_, _, _, _, _, _, _, hv, hu, hf⟩ := c.steps ha
    exact ⟨by rcases hu with rfl | rfl <;> simp [Reads, acc?, hv, Op.reads], hf, by simp [Writes, acc?, hv, Op.writes], not_init_own hv⟩
  have facts {j y} (hy : step j y ∨ load j y) : G.Reads y ∧ G.fp y = l := hy.elim (fun q => ⟨(ev q).1, (ev q).2.1⟩) fun q => ⟨(c.loads q).1, (c.loads q).2.1⟩
  -- a byte comes from the word's first value or from the step of an earlier call
  have source {j y x w} (hy : step j y ∨ load j y) (hw : G.rf w x y) : x ∈ l ∧ (G.IsInit w ∨ ∃ i < j, step i w) := by
    obtain ⟨h1, h3⟩ := facts hy
    obtain ⟨hww, -, hwx, hyx⟩ := h.wf.rf_wf w x y hw
    have hx : x ∈ l := by simpa only [In, h3] using hyx
    refine ⟨hx, (c.writes hx hww hwx).imp_right fun ⟨i, hi⟩ => ⟨i, ?_, hi⟩⟩
    by_contra hle
    rcases Nat.lt_or_eq_of_le (not_lt.1 hle) with q | rfl
    · exact h.not_cause_rf hw (c.after hy hi (.inl q))
    · rcases hy with hy | hy
      · obtain rfl := c.one hy hi
        exact h.noThinAir _ (.single (.inr (.inr ⟨x, hw⟩)))
      · exact h.not_cause_rf hw (c.after (.inr hy) hi (.inr ⟨rfl, hy⟩))
  induction j generalizing y with
  | zero =>
    obtain ⟨h1, h3⟩ := facts hy
    have := h.reads_initial (x := y) (b := b) h1 (by rw [h3]; exact c.bytes) (fun x hx => ?_) (fun i x w hx hw hwx => c.init hw (by rwa [← h3]) hwx)
    · rwa [h3] at this
    · obtain ⟨w, hw⟩ := h.wf.rf_total y x h1 hx
      exact ⟨w, ((source hy hw).2).resolve_right (by simp), hw⟩
  | succ j ih =>
    obtain ⟨h1, h3⟩ := facts hy
    obtain ⟨a, ha, hay⟩ := c.before hy (Nat.lt_succ_self j)
    obtain ⟨-, a3, a4, a5⟩ := ev ha
    have va := (c.steps ha).leaves (ih (.inl ha))
    have all : ∀ x, G.In y x → G.rf a x y := fun x hx => by
      obtain ⟨w, hw⟩ := h.wf.rf_total y x h1 hx
      obtain ⟨hxl, hold⟩ := source hy hw
      by_cases hwa : w = a
      · exact hwa ▸ hw
      obtain ⟨hww, -, hwx, -⟩ := h.wf.rf_wf w x y hw
      have hax : G.In a x := show x ∈ G.fp a by rwa [a3]
      refine (h.no_read_overwritten hw a4 hax (Ne.symm hwa) (fun q => ?_) hay ?_).elim
      · subst q
        rcases hy with hy | hy
        · exact absurd (c.own ha hy) (by omega)
        · exact (c.loads hy).2.2 a4
      · rcases hold with hi | ⟨i, hi, hiw⟩
        · exact h.wf.co_init w a hi a4 ⟨x, hwx, hax⟩ hwa
        · have hij : i < j := by
            refine Nat.lt_of_le_of_ne (by omega) fun q => ?_
            subst q; exact hwa (c.one hiw ha)
          exact h.co_of_cause hww a4 ⟨x, hwx, hax⟩ hwa (c.after (.inl hiw) ha (.inl hij))
    have lt : (((b + j) % 2 ^ (8 * l.length)) + 1) % 2 ^ (8 * l.length) < 2 ^ (8 * (G.fp y).length) := by rw [h3]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [h.rv_eq h1 all (a3.trans h3.symm) (.inr ⟨_, 8, va, by rw [h3]; exact c.bytes, lt⟩), va, Nat.mod_add_mod, Nat.add_assoc]

end Lachesis.Exec
