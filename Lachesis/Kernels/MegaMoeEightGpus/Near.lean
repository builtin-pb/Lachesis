import Kernels.MegaMoeEightGpus.NearWork

/-! # The bound: the experts' results added, and the output

What a row's output may be off by, `Work.allowed`, is enough: for every row whose work is clear, whatever its run chose between the products. The steps are, in order: a number of the first product (`first_near`), a number between the products (`mid_near`), that in FP8 (`inner_near`), an expert's result (`gives_near`), and their sum here. -/

namespace Lachesis.MegaMoeEightGpus
open Lachesis.Float (e4m3 e2m1 f32 bf16)

namespace Near
open Lachesis.MegaMoeEightGpus.Work (value)

theorem snoc_of {α β : Type} {R : α → β → Prop} {x : β} : ∀ {xs : List β} {l : List α}, List.Forall₂ R l (xs ++ [x]) → ∃ l' a, l = l' ++ [a] ∧ List.Forall₂ R l' xs ∧ R a x
  | [], _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, .cons h t => by obtain ⟨l', a, rfl, h1, h2⟩ := snoc_of t; exact ⟨_ :: l', a, rfl, .cons h h1, h2⟩

theorem sum_snoc {α : Type} (f : α → ℝ) (l : List α) (a : α) : ((l ++ [a]).map f).sum = (l.map f).sum + f a := by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- One more addition: `σ` the sum so far, near `L`; `α` near `R`; `τ` their sum in f32. -/
theorem add_step {n S O r o L R σ α τ : ℝ} (n0 : 0 ≤ n) (hn : n ≤ 6) (O0 : 0 ≤ O) (hL : |L| + O ≤ S) (hR : |R| = r) (ns : |σ - L| ≤ O + n * (S * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149)) (ea : |α - R| ≤ o) (et : |τ - (σ + α)| ≤ |σ + α| / 2 ^ 24 + 1 / 2 ^ 150) :
    |τ - (L + R)| ≤ O + o + (n + 1) * ((S + (r + o)) * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) := by
  have t1 := abs_add_le (σ - L) (α - R)
  rw [show σ - L + (α - R) = σ + α - (L + R) by ring] at t1
  have t2 := abs_sub_le τ (σ + α) (L + R)
  have t3 := abs_sub_abs_le_abs_sub (σ + α) (L + R)
  have t4 := abs_add_le L R
  have e0 := (abs_nonneg _).trans ea
  have r0 : 0 ≤ r := hR ▸ abs_nonneg R
  have S0 : 0 ≤ S := (add_nonneg (abs_nonneg _) O0).trans hL
  -- the sizes so far only grow
  have c1 : n * (S * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) ≤ n * ((S + (r + o)) * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) := by
    refine mul_le_mul_of_nonneg_left ?_ n0
    have := mul_le_mul_of_nonneg_right (show S ≤ S + (r + o) by linarith) (by positivity : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 24)
    linarith
  have c2 : n * (S * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) ≤ 6 * (S * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) := mul_le_mul_of_nonneg_right hn (by positivity)
  rw [add_mul, one_mul]
  generalize n * ((S + (r + o)) * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) = x at *
  generalize n * (S * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) = y at *
  norm_num at c2 c1 et ⊢; linarith

/-- **The running sum of `n` results**: near the exact ones' sum, each addition off by at most `2 ^ -24` of what is there. -/
theorem added_near (h : ℕ) {vs : List ℕ} {s : ℕ} (H : Added vs s) : ∀ {Ws : List Work}, List.Forall₂ (fun W v => Fine (W.result h) (W.offResult h) v) Ws vs → Ws.length ≤ 7 →
    (f32.ex false s).fin = true ∧ |value f32 s| ≤ Ws.length * 2 ^ 102 ∧ 0 ≤ (Ws.map (·.offResult h)).sum ∧ |Work.layer Ws h| + (Ws.map (·.offResult h)).sum ≤ (Ws.map fun W => |W.result h| + W.offResult h).sum ∧
      |value f32 s - Work.layer Ws h| ≤ (Ws.map (·.offResult h)).sum + Ws.length * ((Ws.map fun W => |W.result h| + W.offResult h).sum * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149) := by
  induction H with
  | nil =>
    intro Ws hW _
    cases hW
    refine ⟨zero_word.1, ?_, ?_, ?_, ?_⟩ <;> simp [zero_word.2, Work.layer]
  | @snoc vs v s a t _ h2 h3 ih =>
    intro Ws hW hl
    obtain ⟨Ws, W, rfl, hW, fv, bv, nv⟩ := snoc_of hW
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨fs, bs, o0, ls, ns⟩ := ih hW (by omega)
    obtain ⟨sa, ca, wa, ea⟩ := nv a h2
    obtain ⟨sa', ca', wa', ea'⟩ := narrow h2 fv (bv.trans (by norm_num))
    have va := (wide wa).2.1
    have ba : |value bf16 a| ≤ 2 ^ 101 := by
      have := abs_sub_abs_le_abs_sub (value bf16 a) (value f32 v); norm_num at bv ea' ⊢; linarith
    have hn : (Ws.length : ℝ) ≤ 6 := by exact_mod_cast (by omega : Ws.length ≤ 6)
    have n0 : (0 : ℝ) ≤ Ws.length := Nat.cast_nonneg _
    have bt := abs_add_le (value f32 s) (value bf16 a)
    obtain ⟨st, ct, wt, et⟩ := plus h3 fs ((wide wa).1.fin o32) (by rw [va]; norm_num at bs ba ⊢; linarith)
    rw [va] at et
    have e0 := (abs_nonneg _).trans ea
    have l1 : Work.layer (Ws ++ [W]) h = Work.layer Ws h + W.result h := sum_snoc _ _ _
    have l2 : ((Ws ++ [W]).length : ℝ) = Ws.length + 1 := by rw [List.length_append]; exact Nat.cast_succ _
    rw [l1, l2, sum_snoc, sum_snoc]
    have tl := abs_add_le (Work.layer Ws h) (W.result h)
    have t1 := abs_sub_abs_le_abs_sub (value f32 t) (value f32 s + value bf16 a)
    exact ⟨wt.fin o32, by norm_num at bs ba et ⊢; linarith, by linarith, by linarith, add_step n0 hn o0 ls rfl ns ea et⟩

end Near

/-- **The bound holds**: where a row's work is clear, each number of its output is defined, finite, and within `allowed` of the exact layer's, whatever the run chose. -/
theorem near {Ws : List Work} (hl : Ws.length ≤ 7) (ht : ∀ W ∈ Ws, W.type = e4m3 ∨ W.type = e2m1) {outs : List (Nat → Option Nat)} (hg : List.Forall₂ Work.Gives Ws outs) (hc : ∀ W ∈ Ws, W.Clear) {h : Nat} (hh : h < 7168) :
    ∃ vs, outs.mapM (· h) = some vs ∧ ∀ s y, Added vs s → Narrow s y → (bf16.ex false y).fin = true ∧ |Work.value bf16 y - Work.layer Ws h| ≤ Work.allowed Ws h := by
  have each : ∃ vs, outs.mapM (· h) = some vs ∧ List.Forall₂ (fun W v => Near.Fine (W.result h) (W.offResult h) v) Ws vs := by
    clear hl
    induction hg with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons g _ ih =>
      obtain ⟨v, e, f⟩ := Near.gives_near (ht _ (.head _)) (hc _ (.head _)) g hh
      obtain ⟨vs, e', f'⟩ := ih (fun W hW => ht W (.tail _ hW)) fun W hW => hc W (.tail _ hW)
      exact ⟨v :: vs, by rw [List.mapM_cons, e, e']; rfl, .cons f f'⟩
  obtain ⟨vs, e, f⟩ := each
  refine ⟨vs, e, fun s y ha hn => ?_⟩
  obtain ⟨fs, bs, o0, ls, ns⟩ := Near.added_near h ha f hl
  have hn' : (Ws.length : ℝ) ≤ 7 := by exact_mod_cast hl
  obtain ⟨sy, cy, wy, ey⟩ := Near.narrow hn fs (by norm_num at bs ⊢; linarith)
  refine ⟨wy.fin Near.o16, ?_⟩
  have S0 := (add_nonneg (abs_nonneg _) o0).trans ls
  have c2 := mul_le_mul_of_nonneg_right hn' (show 0 ≤ (Ws.map fun W => |W.result h| + W.offResult h).sum * (1001 / 1000 / 2 ^ 24) + 1 / 2 ^ 149 by positivity)
  have ns := ns.trans (add_le_add_right c2 _)
  unfold Work.allowed
  have t1 := abs_sub_le (Work.value bf16 y) (Work.value f32 s) (Work.layer Ws h)
  have t2 := abs_sub_abs_le_abs_sub (Work.value f32 s) (Work.layer Ws h)
  norm_num at *; linarith

end Lachesis.MegaMoeEightGpus
