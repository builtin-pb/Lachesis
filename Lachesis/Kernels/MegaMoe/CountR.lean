import Kernels.MegaMoe.Base

/-! # Visits counted for a thread of a known role

As `Pot`, but only the ways that the role takes count. -/

namespace Lachesis.MegaMoe
open Front Flow Warp

set_option maxRecDepth 100000

/-- The lines before `q` that role `j` comes from. -/
def predR (j q : Nat) : List Nat := (match cutOf q with | some _ => predT q | none => [q - 1]).filter fun p => Nat.blt p 24 || ((roleAt p).testBit j && may (fork p) p q j)

def potR (δ : Nat → Option Int) (w : List (Nat × Int)) (j q : Nat) : Bool := match δ q with
  | none => true
  | some b => bif Nat.beq q 0 then decide (b = 0) else (predR j q).all fun p => match δ p with
    | some a => decide (b = a + wt w p)
    | none => false

theorem tabR_ok {l : List (Nat × Nat × Int)} {w : List (Nat × Int)} {js : List Nat} (h : (js.all fun r => l.all fun (a, b, _) => (List.range (b - a)).all fun j => potR (tab l) w r (a + j)) = true) : ∀ r ∈ js, ∀ q < len, potR (tab l) w r q = true := by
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

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- **The weighed visits of a thread of role `j`** are what the table says. -/
theorem potR_at {δ : Nat → Option Int} {w : List (Nat × Int)} {t : Thread k} (ok : ∀ q < len, potR δ w (2 * wp t + rk t) q = true) :
    ∀ {i}, i ≤ (W.runs t).length → W.Past t i → ∀ {a}, W.pc t i < len → δ (W.pc t i) = some a → weigh (W.st t) w i = a := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro _ _ a hl h
    have := ok _ hl
    unfold potR at this
    rw [h, show W.pc t 0 = 0 from T.pc0] at this
    simp only [Nat.beq_refl, Bool.cond_true, decide_eq_true_eq] at this
    rw [this]; unfold weigh
    clear ok h this
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.map_cons, List.sum_cons, ih]; simp [cnt]
  | succ i ih =>
    intro hi hp a hl h
    have hl' := T.pc_lt (i := i) (by omega)
    have h1 := ok _ hl
    unfold potR at h1
    rw [h] at h1
    simp only at h1
    obtain ⟨h0, hm⟩ := T.came (i := i) (by omega) hl
    have hp0 : W.pc t i ∈ predR (2 * wp t + rk t) (W.pc t (i + 1)) := by
      refine List.mem_filter.2 ⟨hm, ?_⟩
      rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq]
      by_cases h24 : W.pc t i < 24
      · exact .inl h24
      · right
        have hf := fit (W := W) (t := t) (i := i) (by omega) (hp.mono (by omega)) (by omega)
        rw [Bool.and_eq_true]
        refine ⟨hf.2 hl', ?_⟩
        have hr2 : rk t < 2 := Nat.mod_lt _ (by decide)
        exact T.may_go (i := i) (by omega) (by rw [hf.1.base 0 rfl]; change rk t = _; omega) (by rw [hf.1.base 284 rfl]; change wp t = _; omega)
    rw [show Nat.beq (W.pc t (i + 1)) 0 = false by rw [beq_dec]; exact decide_eq_false (by change (W.st t (i + 1)).pc ≠ 0; omega), Bool.cond_false, List.all_eq_true] at h1
    have h4 := h1 _ hp0
    split at h4
    · rename_i b hb
      rw [decide_eq_true_eq] at h4
      rw [weigh_succ, ih (by omega) (hp.mono (by omega)) hl' hb, h4]
    · cases h4
end World
end Lachesis.MegaMoe
