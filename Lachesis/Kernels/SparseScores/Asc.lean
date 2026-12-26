import Kernels.SparseScores.Count

/-! # The entries of a trace are in order -/

namespace Lachesis.SparseScores.Pf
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

theorem Span.step {K a c : Nat} {x : Entry} {F : List Entry} (h1 : a ≤ x.ph * K + x.n) (h2 : x.ph * K + x.n + 1 ≤ c) (h : Span K (x.ph * K + x.n + 1) c F) : Span K a c (x :: F) := .cons h1 (Nat.lt_succ_self _) h h2
macro "span" : tactic => `(tactic| (try simp only [List.cons_append, List.nil_append, List.append_assoc]
                                    repeat (refine Span.step (by dsimp only; omega) (by dsimp only; omega) ?_)
                                    exact Span.nil))

section
variable (k : KLaunch)

/-! ## The steps' order -/

theorem pre_succ (c i : Nat) : pre k c (i + 1) = pre k c i + sp k c i := rfl
theorem pre_mono {c i i' : Nat} (h : i ≤ i') : pre k c i ≤ pre k c i' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
/-- Split `j` is one of task `i`'s. -/
def Of (c i j : Nat) : Prop := pre k c i ≤ j ∧ j < pre k c (i + 1)
theorem Of.exists {c j : Nat} : ∀ {n : Nat}, j < pre k c n → ∃ i < n, Of k c i j
  | 0, h => by cases h
  | n + 1, h => by
    by_cases h' : j < pre k c n
    · obtain ⟨i, hi, ho⟩ := Of.exists h'; exact ⟨i, by omega, ho⟩
    · exact ⟨n, by omega, by omega, h⟩
variable {k}
theorem Of.unique {c i i' j : Nat} (h : Of k c i j) (h' : Of k c i' j) : i = i' := by
  unfold Of at h h'
  rcases Nat.lt_trichotomy i i' with hl | hl | hl
  · have := pre_mono k (c := c) (show i + 1 ≤ i' from hl); omega
  · exact hl
  · have := pre_mono k (c := c) (show i' + 1 ≤ i from hl); omega
theorem Of.mono {c i i' j j' : Nat} (h : Of k c i j) (h' : Of k c i' j') (hj : j ≤ j') : i ≤ i' := by
  unfold Of at h h'
  by_contra hl
  have := pre_mono k (c := c) (show i' + 1 ≤ i by omega); omega
theorem Of.lt {c i i' j : Nat} (h : Of k c i j) (hi : i < i') : j < pre k c i' := Nat.lt_of_lt_of_le h.2 (pre_mono k hi)
variable (k)

/-- A number past all of a trace's. -/
def past (c : Nat) : Nat := 128 * (2 * its k c + pre k c (its k c) + 10)

variable (c w K : Nat) (e : Prop) [Decidable e]

theorem span12h (i : Nat) : Span K (K + 128 * hd k c i) (K + 128 * (hd k c i + 1)) (head12 k c e i) := by unfold head12 only; split <;> span
theorem span12s (i j : Nat) : Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (split12 e i j) := by unfold split12 only; split <;> span
theorem span13s (i j : Nat) : Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (split13 e i j) := by unfold split13 only; split <;> span
theorem span14h (i : Nat) : Span K (K + 128 * hd k c i) (K + 128 * (hd k c i + 1)) (head14 k c e i) := by unfold head14 turn only; split <;> span
theorem span14s (i j : Nat) : Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (split14 e i j) := by unfold split14 turn only; split <;> span
theorem span15h (i : Nat) : Span K (K + 128 * hd k c i) (K + 128 * (hd k c i + 1)) (head15 k c i) := by unfold head15; split <;> span
theorem span15s (i j : Nat) : Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (split15 i j) := by unfold split15 third; simp only [↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide]; span
theorem span15t (i : Nat) : Span K (K + 128 * tl k c i) (K + 128 * (tl k c i + 1)) (tail15 k c i) := by unfold tail15; span
theorem span0h (i : Nat) : Span K (K + 128 * hd k c i) (K + 128 * (hd k c i + 1)) (head0 k c i) := by
  unfold head0
  refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
  dsimp only
  rw [Nat.mul_add]
  generalize 128 * hd k c i = g
  refine ⟨?_, fun x hx => ?_⟩
  · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ?_)
    simp only [Entry.key]; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hj
    simp only [Entry.key]; omega
theorem spanScore (g n m l i j h : Nat) : Span K (K + (g + n)) (K + (g + n + 1)) (score k c w g n m l i j h) := by unfold score; split <;> span
theorem spanTake (g n m a p : Nat) : Span K (K + (g + n)) (K + (g + n + 2)) (take_ w g n m a p) := by unfold take_; span
theorem span0s (l i j : Nat) : Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (split0 k c w l i j) := by
  unfold split0
  dsimp only
  rw [show 128 * (sj i j + 1) = 128 * sj i j + 128 by omega]
  generalize 128 * sj i j = g
  have cat {b b' d : Nat} {F G : List Entry} (h : Span K (K + g) (K + (g + b)) F) (h' : Span K (K + (g + b')) (K + (g + d)) G) (h1 : b ≤ b') (h2 : b' ≤ d) : Span K (K + g) (K + (g + d)) (F ++ G) :=
    Span.append (b := K + (g + b')) (h.wide (Nat.le_refl _) (by omega)) h' (by omega) (by omega)
  refine Span.wide (b := K + (g + 23)) ?_ (Nat.le_refl _) (by omega)
  refine cat (d := 23) (b := 22) (b' := 22) ?_ (spanScore ..) (by omega) (by omega)
  refine cat (d := 22) (b := 19) (b' := 20) ?_ (by span) (by omega) (by omega)
  refine cat (d := 19) (b := 17) (b' := 17) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 17) (b := 15) (b' := 15) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 15) (b := 13) (b' := 13) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 13) (b := 11) (b' := 11) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 11) (b := 10) (b' := 10) ?_ (spanScore ..) (by omega) (by omega)
  refine cat (d := 10) (b := 8) (b' := 8) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 8) (b := 6) (b' := 6) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 6) (b := 4) (b' := 4) ?_ (spanTake ..) (by omega) (by omega)
  refine cat (d := 4) (b := 2) (b' := 2) ?_ (spanTake ..) (by omega) (by omega)
  span
theorem span0t (i : Nat) : Span K (K + 128 * tl k c i) (K + 128 * (tl k c i + 1)) (tail0 k c i) := by unfold tail0; span

theorem spanSteps {st : Nat → List Entry} {f : Nat → Nat} (hf : ∀ g, f g ≤ f (g + 1)) (h : ∀ g, Span K (f g) (f (g + 1)) (st g)) : ∀ n g, Span K (f g) (f (g + n)) (steps st n g)
  | 0, _ => .nil
  | n + 1, g => by
    have mono : ∀ {n g}, f g ≤ f (g + n) := fun {n g} => by induction n with | zero => exact Nat.le_refl _ | succ n ih => exact Nat.le_trans ih (hf _)
    exact (h g).append (by have := spanSteps hf h n (g + 1); rwa [Nat.add_right_comm, Nat.add_assoc] at this) (hf g) (by have := mono (n := n) (g := g + 1); rwa [Nat.add_right_comm, Nat.add_assoc] at this)

theorem spanTask {h t : Nat → List Entry} {s : Nat → Nat → List Entry} {i : Nat} (h1 : Span K (K + 128 * hd k c i) (K + 128 * (hd k c i + 1)) (h i)) (h2 : ∀ j, Span K (K + 128 * sj i j) (K + 128 * (sj i j + 1)) (s i j)) (h3 : Span K (K + 128 * tl k c i) (K + 128 * (tl k c i + 1)) (t i)) :
    Span K (K + 128 * hd k c i) (K + 128 * hd k c (i + 1)) (task k c h s t i) := by
  have hp := pre_succ k c i
  unfold hd tl at *
  unfold task
  have e (j : Nat) : sj i j = 2 * i + 1 + j := rfl
  simp only [e] at h2
  refine Span.append (b := K + 128 * (2 * i + 1 + pre k c (i + 1))) (Span.append (b := K + 128 * (2 * i + pre k c i + 1)) h1 ?_ (by omega) (by omega)) (h3.wide (Nat.le_refl _) (by omega)) (by omega) (by omega)
  have := spanSteps K (f := fun j => K + 128 * (2 * i + 1 + j)) (fun g => by omega) (fun g => (h2 g).wide (Nat.le_refl _) (by omega)) (sp k c i) (pre k c i)
  exact this.wide (by omega) (by omega)

theorem spanJob (l i : Nat) : Span K (K + 128 * hd k c i) (K + 128 * hd k c (i + 1)) (job k c w e l i) := by
  have hm : hd k c i ≤ hd k c (i + 1) := by have := pre_succ k c i; unfold hd; omega
  unfold job
  split
  · exact spanTask k c K (span0h k c K i) (span0s k c w K l i) (span0t k c K i)
  split
  · exact spanTask k c K (span12h k c K e i) (span12s K e i) .nil
  split
  · exact spanTask k c K .nil (span13s K e i) .nil
  split
  · exact spanTask k c K (span14h k c K e i) (span14s K e i) .nil
  · unfold only; split
    · exact spanTask k c K (span15h k c K i) (span15s K i) (span15t k c K i)
    · exact .nil

theorem spanStart : Span K 0 60 (start w e) := by
  have h1 : Span K 1 50 (if w = 13 then ⟨0, 1, 1, .elect 49⟩ :: only e (inits.zipIdx.map (fun (p, i) => (⟨0, 4 + i, 2, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 2, .fence (.restricted .mbarInit)⟩]) else []) := by
    split
    · refine .step (by dsimp only; omega) (by dsimp only; omega) ?_
      unfold only; split
      · refine Span.append (b := 0 * K + 40) ?_ (by span) (by dsimp only; omega) (by omega)
        refine ⟨?_, fun x hx => ?_⟩
        · have : ((inits.zipIdx.map (fun (p, i) => (⟨0, 4 + i, 2, .init p.1 p.2⟩ : Entry))).map (·.n)).Pairwise (· < ·) := by decide
          exact (List.pairwise_map.1 this).imp_of_mem fun {x y} hx hy h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
            simp only [Entry.key] at h ⊢; omega
        · obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hx
          have := List.snd_lt_of_mem_zipIdx hi
          rw [show inits.length = 24 from rfl] at this
          simp only [Entry.key]; omega
      · exact .nil
    · exact .nil
  have h4 : Span K 54 60 ((if w = 14 then [⟨0, 54, 5, .ptr⟩] else []) ++ (if w = 15 then [⟨0, 54, 4, .ptr⟩, ⟨0, 55, 4, .elect 155⟩] else [])) := by
    by_cases h : w = 14
    · subst h; simp only [↓reduceIte, show ¬14 = 15 by decide]; span
    · rw [ite_eq_right h, List.nil_append]; split <;> span
  unfold start
  rw [List.append_assoc _ (if w = 14 then [_] else []) _]
  refine Span.append (b := 54) (Span.append (b := 52) (Span.append (b := 51) (Span.append (b := 50) (Span.append (b := 1) (by span) h1 (by omega) (by omega)) ?_ (by omega) (by omega)) ?_ (by omega) (by omega)) ?_ (by omega) (by omega)) ?_ (by omega) (by omega)
  · span
  · split <;> span
  · span
  · exact h4

theorem spanProg (l : Nat) : Span (past k c) 0 (3 * past k c) (prog k c w e l) := by
  have hK : 128 * hd k c (its k c) + 1280 ≤ past k c := by unfold past hd; omega
  unfold prog
  have h2 := spanSteps (past k c) (f := fun i => past k c + 128 * hd k c i) (fun i => by have := pre_succ k c i; unfold hd; omega) (spanJob k c w (past k c) e l) (its k c) 0
  rw [Nat.zero_add] at h2
  refine Span.append (b := 2 * past k c) (Span.append (b := past k c) ((spanStart w _ e).wide (Nat.le_refl _) (by omega)) (h2.wide (by omega) (by omega)) (by omega) (by omega)) ?_ (by omega) (by omega)
  split
  · unfold fin0; split <;> span
  · exact .nil
end
end Lachesis.SparseScores.Pf
