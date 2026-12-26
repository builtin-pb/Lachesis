import Kernels.MegaMoeEightGpus.Base

/-! # Visits counted for a thread of a known role

As `Pot`, but only the ways that the role takes count. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The lines before `q` that role `j` comes from. -/
def predR (j q : Nat) : List Nat := (match cutOf q with | some _ => predT q | none => [q - 1]).filter fun p => Nat.blt p 24 || ((roleAt p).testBit j && may (fork p) p q j)

def potR (δ : Nat → Option Int) (w : List (Nat × Int)) (j q : Nat) : Bool := match δ q with
  | none => true
  | some b => bif Nat.beq q 0 then decide (b = 0) && w.all (fun (K, _) => Nat.blt K tlen) else (predR j q).all fun p => match δ p with
    | some a => decide (b = a + wt w p)
    | none => false

theorem tabR_ok {l : List (Nat × Nat × Int)} {w : List (Nat × Int)} {js : List Nat} (h : (js.all fun r => l.all fun (a, b, _) => (List.range (b - a)).all fun j => potR (tab l) w r (a + j)) = true) : ∀ r ∈ js, ∀ q < tlen, potR (tab l) w r q = true := by
  intro r hr q _
  have h := List.all_eq_true.1 h r hr
  cases hw : within (l.map fun (a, b, _) => (a, b)) q with
  | false => unfold potR; rw [tab_out l q hw]
  | true =>
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 hw
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    obtain ⟨⟨a', b', x⟩, h3, h4⟩ := List.mem_map.1 h1
    cases h4
    have := List.all_eq_true.1 (List.all_eq_true.1 h _ h3) (q - a) (List.mem_range.2 (show q - a < b - a by omega))
    rwa [show a + (q - a) = q by omega] at this

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **The weighed visits of a thread of role `j`** are what the table says. -/
theorem potR_at {δ : Nat → Option Int} {w : List (Nat × Int)} {t : Thread k} (ok : ∀ q < tlen, potR δ w (2 * wp t + rk t) q = true) :
    ∀ {i}, i ≤ (W.runs t).length → W.Past t i → ∀ {a}, W.pc t i < tlen → δ (W.pc t i) = some a → weigh (W.st t) w i = a := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro hi _ a hl h
    have hp : W.pc t 0 = 0 := by
      have h1 : W.pc t 0 = (env k t).entry := T.pc0
      have := T.code.cases; unfold tlen at hl; omega
    have := ok _ hl
    unfold potR at this
    rw [h, hp] at this
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1]; exact zero_weigh fun K _ => rfl
  | succ i ih =>
    intro hi hp a hl h
    have h1 := ok _ hl
    unfold potR at h1
    rw [h] at h1
    simp only at h1
    cases h0 : Nat.beq (W.pc t (i + 1)) 0 with
    | true =>
      rw [h0, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [h1.1]
      rw [Nat.beq_eq] at h0
      have hs : skip (env k t) = i + 1 := by
        have h3 := T.skip_le hi hl
        by_contra h4
        rcases T.goes (i := i) (by omega) with h2 | ⟨h2, -⟩
        · have := T.code.cases; change (W.st t (i + 1)).pc = 0 at h0; omega
        · have := predT_ok (T.lt_text (i := i) (by omega) (by omega)) h2 (by rw [show (W.st t (i + 1)).pc = 0 from h0]; rfl)
          rw [show (W.st t (i + 1)).pc = 0 from h0] at this; exact absurd this (by rw [show predT 0 = [] by decide +kernel]; simp)
      refine zero_weigh fun K hK => T.cnt_skip ?_ hs.ge hi
      obtain ⟨⟨K, b⟩, h5, rfl⟩ := List.mem_map.1 hK
      simpa [blt_dec] using List.all_eq_true.1 h1.2 _ h5
    | false =>
      obtain ⟨hs, hm⟩ := T.came (i := i) (by omega) hl (fun h => by rw [show W.pc t (i + 1) = 0 from h] at h0; cases h0)
      have hl' := T.lt_text hs (by omega : i < (W.runs t).length)
      have hp0 : W.pc t i ∈ predR (2 * wp t + rk t) (W.pc t (i + 1)) := by
        refine List.mem_filter.2 ⟨hm, ?_⟩
        rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq]
        by_cases h24 : W.pc t i < 24
        · exact .inl h24
        · right
          have hf := fit (W := W) (t := t) (i := i) (by omega) (hp.mono (by omega)) ⟨by omega, hl'⟩
          rw [Bool.and_eq_true]
          refine ⟨hf.2, ?_⟩
          have hr2 : rk t < 2 := Nat.mod_lt _ (by decide)
          exact T.may_go (i := i) (by omega) (by rw [hf.1.base 0 rfl]; change rk t = _; omega) (by rw [hf.1.base 284 rfl]; change wp t = _; omega)
      rw [h0, Bool.cond_false, List.all_eq_true] at h1
      have h4 := h1 _ hp0
      split at h4
      · rename_i b hb
        rw [decide_eq_true_eq] at h4
        rw [weigh_succ, ih (by omega) (hp.mono (by omega)) hl' hb, h4]
      · cases h4
end World
end Lachesis.MegaMoeEightGpus
