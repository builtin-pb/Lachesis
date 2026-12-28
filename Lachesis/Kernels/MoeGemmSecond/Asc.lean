import Kernels.MoeGemmSecond.Count

/-! # The entries of a trace are in order -/

namespace Lachesis.MoeGemmSecond
open Front

/-- An entry's place, `K` being past all numbers. -/
abbrev Entry.key (K : Nat) (x : Entry) : Nat := x.ph * K + x.n
def Span (K lo hi : Nat) (F : List Entry) : Prop := F.Pairwise (fun x y => x.key K < y.key K) ∧ ∀ x ∈ F, lo ≤ x.key K ∧ x.key K < hi

theorem Span.append {K a b c : Nat} {F G : List Entry} (h : Span K a b F) (h' : Span K b c G) (hab : a ≤ b) (hbc : b ≤ c) : Span K a c (F ++ G) := by
  refine ⟨List.pairwise_append.2 ⟨h.1, h'.1, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · exact Nat.lt_of_lt_of_le (h.2 x hx).2 (h'.2 y hy).1
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h.2 x hx).1, Nat.lt_of_lt_of_le (h.2 x hx).2 hbc⟩
    · exact ⟨Nat.le_trans hab (h'.2 x hx).1, (h'.2 x hx).2⟩
theorem Span.nil {K a b : Nat} : Span K a b [] := ⟨.nil, by simp⟩
theorem Span.cons {K a b c : Nat} {x : Entry} {F : List Entry} (h1 : a ≤ x.key K) (h2 : x.key K < b) (h : Span K b c F) (hbc : b ≤ c) : Span K a c (x :: F) := by
  refine ⟨List.pairwise_cons.2 ⟨fun y hy => Nat.lt_of_lt_of_le h2 (h.2 y hy).1, h.1⟩, List.forall_mem_cons.2 ⟨⟨h1, Nat.lt_of_lt_of_le h2 hbc⟩, fun y hy => ⟨?_, (h.2 y hy).2⟩⟩⟩
  exact Nat.le_trans h1 (Nat.le_trans h2.le (h.2 y hy).1)
theorem Span.wide {K a b a' b' : Nat} {F : List Entry} (h : Span K a b F) (ha : a' ≤ a) (hb : b ≤ b') : Span K a' b' F := ⟨h.1, fun x hx => ⟨Nat.le_trans ha (h.2 x hx).1, Nat.lt_of_lt_of_le (h.2 x hx).2 hb⟩⟩

section
variable (k : KLaunch) (c w K : Nat) (e : Prop) [Decidable e]

theorem Span.step {K a c : Nat} {x : Entry} {F : List Entry} (h1 : a ≤ x.ph * K + x.n) (h2 : x.ph * K + x.n + 1 ≤ c) (h : Span K (x.ph * K + x.n + 1) c F) : Span K a c (x :: F) := .cons h1 (Nat.lt_succ_self _) h h2
macro "span" : tactic => `(tactic| (try simp only [List.cons_append, List.nil_append]
                                    repeat (refine Span.step (by dsimp only; omega) (by dsimp only; omega) ?_)
                                    exact Span.nil))

theorem span0 (g : Nat) : Span K (K + 64 * g) (K + 64 * (g + 1)) (step0 k c g) := by unfold step0; by_cases h : g % 4 = 0 <;> simp only [h, ↓reduceIte] <;> span
theorem span2 (g : Nat) : Span K (K + 64 * g) (K + 64 * (g + 1)) (step2 c g) := by unfold step2; by_cases h : g % 4 = 0 <;> simp only [h, ↓reduceIte] <;> span
theorem span1 (g : Nat) : Span K (K + 64 * g) (K + 64 * (g + 1)) (step1 e g) := by
  unfold step1 step1b only
  by_cases h1 : g % 4 = 0 <;> by_cases h2 : g % 16 = 15 <;> by_cases h4 : g % 16 = 0 <;> by_cases h3 : e <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | omega | span
theorem span3 (r : Nat) : Span K (K + 64 * r) (K + 64 * (r + 1)) (step3 k c w e r) := by
  unfold step3 only
  by_cases h1 : w = 4 <;> by_cases h2 : r % 8 = 0 <;> by_cases h3 : r % 8 = 7 <;> by_cases h4 : e <;> simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | omega | span
theorem spanSteps {st : Nat → List Entry} (h : ∀ g, Span K (K + 64 * g) (K + 64 * (g + 1)) (st g)) : ∀ n g, Span K (K + 64 * g) (K + 64 * (g + n)) (steps st n g)
  | 0, _ => .nil
  | n + 1, g => (h g).append ((spanSteps h n (g + 1)).wide (by omega) (by omega)) (by omega) (by omega)
theorem spanFin (m : Nat) : Span K (2 * K) (2 * K + 64) (fin w m) := by unfold fin; split <;> span
theorem spanStart : Span K 0 52 (start c w e) := by
  have h0 : Span K 0 3 [⟨0, 0, 0, .clu (some .relaxed) 7 0⟩, ⟨0, 1, 1, .clu none 8 0⟩, ⟨0, 2, 2, .shfl 12 (fun _ => w) 0⟩] := by span
  have h1 : Span K 3 50 (if w = 1 then ⟨0, 3, 3, .elect 50⟩ :: only e ((inits c).zipIdx.map (fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 4, .fence (.restricted .mbarInit)⟩]) else []) := by
    split
    · refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
      unfold only; split
      · refine Span.append (b := 0 * K + 40) ?_ (by span) (by dsimp only; omega) (by omega)
        refine ⟨?_, fun x hx => ?_⟩
        · have : (((inits c).zipIdx.map (fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry))).map (·.n)).Pairwise (· < ·) := by
            unfold inits; split <;> decide
          exact (List.pairwise_map.1 this).imp_of_mem fun {x y} hx hy h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
            simp only [Entry.key] at h ⊢; omega
        · obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hx
          have := List.snd_lt_of_mem_zipIdx hi
          rw [show (inits c).length = 30 from rfl] at this
          simp only [Entry.key]; omega
      · exact .nil
    · exact .nil
  have h2 : Span K 50 52 [⟨0, 50, m0 w - 2, .clu (some .release) 127 1⟩, ⟨0, 51, m0 w - 1, .clu none 128 1⟩] := by span
  have h3 : Span K 3 50 (if w = 2 then [⟨0, 3, 3, .alloc 125⟩] else []) := by split <;> [span; exact .nil]
  unfold start
  by_cases hw : w = 1
  · have e : ¬w = 2 := by omega
    rw [ite_eq_right e, List.append_nil]
    exact (h0.append h1 (by omega) (by omega)).append h2 (by omega) (by omega)
  · rw [ite_eq_right hw, List.append_nil]
    exact (h0.append h3 (by omega) (by omega)).append h2 (by omega) (by omega)

/-- A number past all of a trace's. -/
def past : Nat := 64 * (16 * its k c + 100)
set_option maxRecDepth 8000 in
theorem spanProg (hw : w < 8) : Span (past k c) 0 (3 * past k c) (prog k c w e) := by
  have hK : 6400 ≤ past k c := by unfold past; omega
  have hn : 64 * (16 * its k c) + 6400 ≤ past k c := by unfold past; omega
  have fin (m : Nat) : Span (past k c) (2 * past k c) (3 * past k c) (MoeGemmSecond.fin w m) := (spanFin w _ m).wide (Nat.le_refl _) (by omega)
  unfold prog main
  refine (spanStart c w (past k c) e).append (b := 52) ?_ (by omega) (by omega)
  split
  · refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
    refine Span.append (b := 2 * past k c) ?_ (fin _) (by dsimp only; omega) (by omega)
    unfold only; split
    · refine Span.append (b := past k c + 64 * (0 + 16 * its k c)) ((spanSteps _ (span0 k c _) _ 0).wide (by dsimp only; omega) (Nat.le_refl _)) ?_ (by dsimp only; omega) (by omega)
      unfold tail0
      rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.map_cons, List.map_nil]
      span
    · exact .nil
  split
  · split
    · refine Span.append (b := 2 * past k c) ?_ (fin _) (by omega) (by omega)
      refine Span.append (b := past k c + 64 * (0 + 16 * its k c)) ((spanSteps _ (span1 _ e) _ 0).wide (by omega) (Nat.le_refl _)) ?_ (by omega) (by omega)
      unfold tail1; span
    · refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
      refine Span.append (b := 2 * past k c) ?_ (fin _) (by dsimp only; omega) (by omega)
      unfold only; split
      · exact (spanSteps _ (st := stepR c) (fun g => by unfold stepR; span) _ 0).wide (by dsimp only; omega) (by omega)
      · exact .nil
  split
  · refine Span.append (b := 2 * past k c) ((spanSteps _ (span2 c _) _ 0).wide (by omega) (by omega)) (fin _) (by omega) (by omega)
  split
  · exact (fin _).wide (by omega) (Nat.le_refl _)
  · refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
    refine Span.append (b := 2 * past k c) ?_ (fin _) (by dsimp only; omega) (by omega)
    refine Span.append (b := past k c + 64 * (0 + 8 * its k c)) ((spanSteps _ (span3 k c w _ e) _ 0).wide (by dsimp only; omega) (Nat.le_refl _)) ?_ (by dsimp only; omega) (by omega)
    split <;> [span; exact .nil]
end
end Lachesis.MoeGemmSecond
