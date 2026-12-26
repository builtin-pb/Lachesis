import Kernels.SparseScores.Sim

/-! # The plan's entries count their meetings, the same for every lane of a warp -/

namespace Lachesis.SparseScores.Pf
open Front

/-- Each entry of `F` has the number of meetings before it, from `a` on; there are `b` after it. -/
def Num : Nat → List Entry → Nat → Prop
  | a, [], b => a = b
  | a, x :: F, b => x.m = a ∧ Num (a + x.act.meets) F b

/-- The entries that are meetings. -/
abbrev mts (F : List Entry) : List Entry := F.filter (·.act.site.isSome)

theorem Num.append : ∀ {F G : List Entry} {a b c : Nat}, Num a F b → Num b G c → Num a (F ++ G) c
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, h.2.append h'⟩

theorem Num.at {x : Entry} : ∀ {F : List Entry} {a b : Nat}, Num a F b → x ∈ F → a ≤ x.m ∧ x.m + x.act.meets ≤ b ∧ (x.act.site.isSome → (mts F)[x.m - a]? = some x)
  | y :: F, a, b, h, hx => by
    have le : ∀ {F : List Entry} {a b : Nat}, Num a F b → a ≤ b := fun {F} => by
      induction F with
      | nil => intro a b h; exact Nat.le_of_eq h
      | cons z F ih => intro a b h; have := ih h.2; omega
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨h.1.ge, by rw [h.1]; exact le h.2, fun hs => ?_⟩
      rw [h.1, Nat.sub_self]; simp [mts, List.filter_cons, hs]
    · obtain ⟨h1, h2, h3⟩ := h.2.at hx
      refine ⟨by omega, h2, fun hs => ?_⟩
      unfold Act.meets at h1 h3
      by_cases hy : y.act.site.isSome
      · rw [ite_eq_left hy] at h1 h3
        rw [show x.m - a = (x.m - (a + 1)) + 1 by omega]; simpa [mts, List.filter_cons, hy] using h3 hs
      · rw [ite_eq_right hy] at h3
        simpa [mts, List.filter_cons, hy] using h3 hs

/-- Entries that are no meetings. -/
theorem Num.plain {a : Nat} : ∀ {F : List Entry}, (∀ x ∈ F, x.m = a ∧ x.act.site = none) → Num a F a
  | [], _ => rfl
  | x :: F, h => ⟨(h x (.head _)).1, by rw [Act.meets, (h x (.head _)).2]; exact Num.plain fun y hy => h y (.tail _ hy)⟩

section
variable (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e] (e' : Prop) [Decidable e']

macro "num" : tactic => `(tactic| (simp only [Num, List.cons_append, List.nil_append, List.append_assoc, Act.meets, Act.site, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true, true_and, and_true]))

theorem num12h (i : Nat) : Num (4 + 3 * i + 2 * pre k c i) (head12 k c e i) (4 + 3 * (i + 1) + 2 * pre k c i) := by unfold head12 only; split <;> num <;> omega
theorem num12s (i j : Nat) : Num (4 + 3 * (i + 1) + 2 * j) (split12 e i j) (4 + 3 * (i + 1) + 2 * (j + 1)) := by unfold split12 only; split <;> num <;> omega
theorem num13s (i j : Nat) : Num (5 + 2 * j) (split13 e i j) (5 + 2 * (j + 1)) := by unfold split13 only; split <;> num <;> omega
theorem num14h (i : Nat) : Num (5 + 3 * i + 5 * pre k c i) (head14 k c e i) (5 + 3 * (i + 1) + 5 * pre k c i) := by unfold head14 turn only; split <;> num <;> omega
theorem num14s (i j : Nat) : Num (5 + 3 * (i + 1) + 5 * j) (split14 e i j) (5 + 3 * (i + 1) + 5 * (j + 1)) := by unfold split14 turn only; split <;> num <;> omega
theorem num15h (i : Nat) : Num 5 (head15 k c i) 5 := by unfold head15; split <;> num
theorem num15s (i j : Nat) : Num 5 (split15 i j) 5 := by unfold split15 third; simp only [↓reduceIte, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide]; num
theorem num15t (i : Nat) : Num 5 (tail15 k c i) 5 := by unfold tail15; num
theorem num0h (i : Nat) : Num (4 + 16 * pre k c i) (head0 k c i) (4 + 16 * pre k c i) := by
  unfold head0
  refine .plain (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, fun y hy => ?_⟩)
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact ⟨rfl, rfl⟩
theorem numScore (g n m l i j h : Nat) : Num m (score k c w g n m l i j h) m := by unfold score; split <;> simp [Num, Act.meets, Act.site]
theorem numTake (g n m a p : Nat) : Num m (take_ w g n m a p) (m + 2) := by unfold take_; num
theorem num0s (l i j : Nat) : Num (4 + 16 * j) (split0 k c w l i j) (4 + 16 * (j + 1)) := by
  unfold split0
  refine Num.append (Num.append (Num.append (Num.append (Num.append (Num.append (Num.append (Num.append (Num.append (Num.append (Num.append ?_ (numTake ..)) (numTake ..)) (numTake ..)) (numTake ..)) (numScore ..)) (numTake ..)) (numTake ..)) (numTake ..)) (numTake ..)) ?_) (numScore ..)
  · simp [Num, Act.meets, Act.site]
  · simp [Num, Act.meets, Act.site]
theorem num0t (i : Nat) : Num (4 + 16 * pre k c (i + 1)) (tail0 k c i) (4 + 16 * pre k c (i + 1)) := by unfold tail0; simp [Num, Act.meets, Act.site]
theorem numFin (m : Nat) : Num m (fin0 w m) (m + if w = 0 then 2 else 1) := by unfold fin0; split <;> num

theorem numSteps {st : Nat → List Entry} {f : Nat → Nat} (h : ∀ g, Num (f g) (st g) (f (g + 1))) : ∀ n g, Num (f g) (steps st n g) (f (g + n))
  | 0, _ => rfl
  | n + 1, g => (h g).append (by have := numSteps h n (g + 1); rwa [Nat.add_right_comm, Nat.add_assoc] at this)

/-- The meetings before a task. -/
def mAt (i : Nat) : Nat := if w < 12 then 4 + 16 * pre k c i else if w = 12 then 4 + 3 * i + 2 * pre k c i else if w = 13 then 5 + 2 * pre k c i else if w = 14 then 5 + 3 * i + 5 * pre k c i else 5
theorem numJob (l i : Nat) : Num (mAt k c w i) (job k c w e l i) (mAt k c w (i + 1)) := by
  unfold job mAt task
  split
  · exact ((num0h k c i).append (numSteps (num0s k c w l i) _ _)).append (num0t k c i)
  split
  · exact ((num12h k c e i).append (numSteps (f := fun j => 4 + 3 * (i + 1) + 2 * j) (num12s e i) _ _)).append rfl
  split
  · exact ((show Num _ [] _ from rfl).append (numSteps (f := fun j => 5 + 2 * j) (num13s e i) _ _)).append rfl
  split
  · exact ((num14h k c e i).append (numSteps (f := fun j => 5 + 3 * (i + 1) + 5 * j) (num14s e i) _ _)).append rfl
  · unfold only; split
    · exact ((num15h k c i).append (numSteps (f := fun _ => 5) (num15s i) _ _)).append (num15t k c i)
    · rfl

theorem numStart (hw : w < 16) : Num 0 (start w e) (mAt k c w 0) := by
  have hi : ∀ L : List ((Nat × Nat) × Nat), Num 2 (L.map (fun (p, i) => (⟨0, 4 + i, 2, .init p.1 p.2⟩ : Entry))) 2 := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => exact ⟨rfl, ih⟩
  have h1 : Num 1 (⟨0, 1, 1, .elect 49⟩ :: only e (inits.zipIdx.map (fun (p, i) => (⟨0, 4 + i, 2, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 2, .fence (.restricted .mbarInit)⟩])) 2 := by
    refine ⟨rfl, ?_⟩
    unfold only; split
    · exact (hi _).append ⟨rfl, rfl⟩
    · rfl
  unfold start mAt
  by_cases hw3 : w = 13
  · subst hw3
    exact Num.append (b := 5) (Num.append (b := 5) (Num.append (b := 3) (Num.append (b := 3) (Num.append (b := 2) (Num.append (b := 1) ⟨rfl, rfl⟩ h1) ⟨rfl, rfl⟩) rfl) ⟨rfl, rfl, rfl⟩) rfl) rfl
  by_cases hw4 : w = 14
  · subst hw4; simp [Num, Act.meets, Act.site, pre]
  by_cases hw5 : w = 15
  · subst hw5; simp [Num, Act.meets, Act.site]
  · by_cases h12 : w < 12 <;> simp [Num, Act.meets, Act.site, pre, hw3, hw4, hw5, h12]; omega

/-- The whole trace counts its meetings from 0. -/
theorem numProg (hw : w < 16) (l : Nat) : ∃ b, Num 0 (prog k c w e l) b := by
  unfold prog
  have h1 := (numStart k c w e hw).append (numSteps (numJob k c w e l) (its k c) 0)
  rw [Nat.zero_add] at h1
  split
  · rename_i h
    rw [show mAt k c w (its k c) = 4 + 16 * pre k c (its k c) by unfold mAt; rw [ite_eq_left h]] at h1
    exact ⟨_, h1.append (numFin w _)⟩
  · exact ⟨_, h1.append rfl⟩

/-! ## The meetings are the same for every lane -/

theorem mts_append (F G : List Entry) : mts (F ++ G) = mts F ++ mts G := List.filter_append ..
theorem mts_steps {st st' : Nat → List Entry} (h : ∀ g, mts (st g) = mts (st' g)) : ∀ n g, mts (steps st n g) = mts (steps st' n g)
  | 0, _ => rfl
  | n + 1, g => by change mts (st g ++ _) = mts (st' g ++ _); rw [mts_append, mts_append, h, mts_steps h n]
theorem mts_none {F : List Entry} (h : ∀ x ∈ F, x.act.site = none) : mts F = [] := List.filter_eq_nil_iff.2 fun y hy => by simp [h y hy]
theorem mts_only {F : List Entry} (h : ∀ x ∈ F, x.act.site = none) : mts (only e F) = mts (only e' F) := by
  have key {e : Prop} [Decidable e] : mts (only e F) = [] := by unfold only; split <;> [exact mts_none h; rfl]
  rw [key, key]

theorem mts_score (g n m l i j h l' : Nat) : mts (score k c w g n m l i j h) = mts (score k c w g n m l' i j h) := by
  have key (l : Nat) : mts (score k c w g n m l i j h) = [] := by unfold score; split <;> [exact mts_none (by simp [Act.site]); rfl]
  rw [key, key]
theorem mts_task {h h' t t' : Nat → List Entry} {s s' : Nat → Nat → List Entry} {i : Nat} (h1 : mts (h i) = mts (h' i)) (h2 : ∀ j, mts (s i j) = mts (s' i j)) (h3 : mts (t i) = mts (t' i)) : mts (task k c h s t i) = mts (task k c h' s' t' i) := by
  unfold task; simp only [mts_append]; rw [h1, h3, mts_steps h2]

theorem no15h (i : Nat) : ∀ x ∈ head15 k c i, x.act.site = none := by unfold head15; split <;> simp [Act.site]
theorem mts_job (l l' i : Nat) : mts (job k c w e l i) = mts (job k c w e' l' i) := by
  unfold job
  split
  · refine mts_task k c rfl (fun j => ?_) rfl
    unfold split0; simp only [mts_append]; rw [mts_score k c w _ _ _ l _ _ _ l', mts_score k c w _ _ _ l _ _ _ l']
  split
  · refine mts_task k c ?_ (fun j => ?_) rfl
    · unfold head12; simp only [mts_append, ← List.singleton_append (l := only _ _)]
      rw [mts_only e e' (by simp [Act.site]), mts_only e e' (F := [_, _, _, _, _]) (by simp [Act.site])]
    · unfold split12; simp only [mts_append, ← List.singleton_append (l := only _ _)]; rw [mts_only e e' (by simp [Act.site])]
  split
  · refine mts_task k c rfl (fun j => ?_) rfl
    unfold split13; simp only [mts_append, ← List.singleton_append (l := only _ _)]; rw [mts_only e e' (by simp [Act.site])]
  split
  · refine mts_task k c ?_ (fun j => ?_) rfl
    · unfold head14; simp only [mts_append]; rw [mts_only e e' (by simp [Act.site])]
    · unfold split14; simp only [mts_append]; rw [mts_only e e' (by simp [Act.site])]
  · refine mts_only e e' fun x hx => ?_
    unfold task at hx
    have hs {st : Nat → List Entry} (h : ∀ j, ∀ x ∈ st j, x.act.site = none) : ∀ n g, ∀ x ∈ steps st n g, x.act.site = none := fun n => by
      induction n with
      | zero => intro _ _ hx; cases hx
      | succ n ih => intro g x hx; exact (List.mem_append.1 hx).elim (h _ x) (ih _ x)
    rcases List.mem_append.1 hx with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact no15h k c i x h2
      · exact hs (fun j => by unfold split15 third; simp [Act.site]) _ _ x h2
    · unfold tail15 at h1; rw [List.mem_singleton.1 h1]; rfl

theorem mts_start : mts (start w e) = mts (start w e') := by
  have h1 : ∀ x ∈ inits.zipIdx.map (fun (p, i) => (⟨0, 4 + i, 2, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 2, .fence (.restricted .mbarInit)⟩], x.act.site = none := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl
    · obtain rfl := List.mem_singleton.1 hy; rfl
  unfold start
  simp only [mts_append]
  congr 6
  split
  · simp only [← List.singleton_append (l := only _ _), mts_append]; rw [mts_only e e' h1]
  · rfl

theorem mts_prog (l l' : Nat) : mts (prog k c w e l) = mts (prog k c w e' l') := by
  unfold prog
  simp only [mts_append]
  rw [mts_start w e e', mts_steps (mts_job k c w e e' l l')]

/-- **At one meeting, all lanes of a warp are at the same entry.** -/
theorem same_meet {k : KLaunch} {c w l l' : Nat} {e e' : Prop} [Decidable e] [Decidable e'] {y z : Entry} (hw : w < 16) (hy : y ∈ prog k c w e l) (hz : z ∈ prog k c w e' l') (h1 : y.act.site.isSome) (h2 : z.act.site.isSome) (hm : y.m = z.m) : y = z := by
  obtain ⟨_, n1⟩ := numProg k c w e hw l
  obtain ⟨_, n2⟩ := numProg k c w e' hw l'
  have a := (n1.at hy).2.2 h1
  have b := (n2.at hz).2.2 h2
  rw [mts_prog k c w e e' l l', hm] at a
  exact Option.some.inj (a.symm.trans b)
end
end Lachesis.SparseScores.Pf
