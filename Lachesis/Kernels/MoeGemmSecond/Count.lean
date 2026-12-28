import Kernels.MoeGemmSecond.Sim

/-! # The plan's entries are in order and count their meetings, the same for every lane of a warp -/

namespace Lachesis.MoeGemmSecond
open Front

/-- Each entry of `F` has the number of meetings before it, from `a` on; there are `b` after it. -/
def Num : Nat → List Entry → Nat → Prop
  | a, [], b => a = b
  | a, x :: F, b => x.m = a ∧ Num (a + x.act.meets) F b

/-- The entries that are meetings. -/
abbrev mts (F : List Entry) : List Entry := F.filter (·.act.site.isSome)

/-- The entries lie in `[lo, hi)`, one after another. -/
def Up (lo hi : Nat) (F : List Entry) : Prop := F.Pairwise (·.n < ·.n) ∧ ∀ x ∈ F, x.ph = 1 ∧ lo ≤ x.n ∧ x.n < hi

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

section
variable (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e] (e' : Prop) [Decidable e']

macro "num" : tactic => `(tactic| (simp only [Num, List.cons_append, List.nil_append, Act.meets, Act.site, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true, true_and, and_true]))

theorem num0 (g : Nat) : Num 6 (step0 k c g) 6 := by unfold step0; split <;> num
theorem num1b (g : Nat) : Num (6 + 8 * g + g / 16) (step1b e g) (6 + 8 * (g + 1) + (g + 1) / 16) := by
  unfold step1b only
  by_cases h1 : g % 4 = 0 <;> by_cases h2 : g % 16 = 15 <;> by_cases h3 : e <;> simp only [h1, h2, h3, ↓reduceIte] <;> num <;> omega
theorem num1 (g : Nat) : Num (6 + 8 * g + g / 16) (step1 e g) (6 + 8 * (g + 1) + (g + 1) / 16) := by
  unfold step1
  refine Num.append (b := 6 + 8 * g + g / 16) ?_ (num1b e g)
  split <;> num <;> omega
theorem num2 (g : Nat) : Num (6 + 2 * ((g + 3) / 4)) (step2 c g) (6 + 2 * ((g + 1 + 3) / 4)) := by
  unfold step2
  by_cases h1 : g % 4 = 0 <;> simp only [h1, ↓reduceIte] <;> num <;> omega
theorem num3 (r : Nat) : Num (5 + (if w = 4 then 12 else 11) * r) (step3 k c w e r) (5 + (if w = 4 then 12 else 11) * (r + 1)) := by
  unfold step3 only
  by_cases h1 : w = 4 <;> by_cases h2 : r % 8 = 0 <;> by_cases h3 : r % 8 = 7 <;> by_cases h4 : e <;> simp only [h1, h2, h3, h4, ↓reduceIte, reduceCtorEq] <;> num <;> omega

theorem numSteps {st : Nat → List Entry} {f : Nat → Nat} (h : ∀ g, Num (f g) (st g) (f (g + 1))) : ∀ n g, Num (f g) (steps st n g) (f (g + n))
  | 0, _ => rfl
  | n + 1, g => (h g).append (by have := numSteps h n (g + 1); rwa [Nat.add_right_comm, Nat.add_assoc] at this)

theorem numFin (m : Nat) : Num m (fin w m) (m + if w = 0 then 4 else 3) := by unfold fin; split <;> num
theorem numStart : Num 0 (start c w e) (m0 w) := by
  have hi : ∀ L : List ((Nat × Nat) × Nat), Num 4 (L.map (fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry))) 4 := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => exact ⟨rfl, ih⟩
  have h1 : Num 3 (⟨0, 3, 3, .elect 50⟩ :: only e ((inits c).zipIdx.map (fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 4, .fence (.restricted .mbarInit)⟩])) 4 := by
    refine ⟨rfl, ?_⟩
    unfold only; split
    · exact (hi _).append ⟨rfl, rfl⟩
    · rfl
  unfold start m0
  by_cases hw : w = 1
  · subst hw
    refine Num.append (b := 4) (Num.append (b := 4) (Num.append (b := 3) ⟨rfl, rfl, rfl, rfl⟩ h1) rfl) ⟨rfl, rfl, rfl⟩
  · by_cases hw2 : w = 2
    · subst hw2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hw, hw2, ↓reduceIte, or_self, List.append_nil]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The whole trace counts its meetings from 0. -/
theorem numProg : ∃ b, Num 0 (prog k c w e) b := by
  unfold prog main
  split
  · rename_i hw; subst hw
    refine ⟨10, (numStart c 0 e).append (b := 5) ⟨rfl, ?_⟩⟩
    refine Num.append (b := 6) ?_ (numFin 0 6)
    unfold only; split
    · refine Num.append (b := 6) (numSteps (f := fun _ => 6) (num0 k c) _ 0) ?_
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
  · split
    · rename_i hw; subst hw
      split
      · refine ⟨6 + 129 * its k c + if 1 = 0 then 4 else 3, (numStart c 1 e).append (b := 6) ?_⟩
        refine Num.append (b := 6 + 129 * its k c) ?_ (numFin 1 _)
        refine Num.append (b := 6 + 129 * its k c) ?_ ?_
        · have := numSteps (f := fun g => 6 + 8 * g + g / 16) (num1 e) (16 * its k c) 0
          rwa [show 6 + 8 * 0 + 0 / 16 = 6 from rfl, show 6 + 8 * (0 + 16 * its k c) + (0 + 16 * its k c) / 16 = 6 + 129 * its k c by omega] at this
        · exact ⟨rfl, rfl, rfl⟩
      · refine ⟨_, (numStart c 1 e).append (b := 6) (c := 7 + if 1 = 0 then 4 else 3) ⟨rfl, ?_⟩⟩
        refine Num.append (b := 7) ?_ (numFin 1 7)
        unfold only; split
        · exact numSteps (f := fun _ => 7) (fun g => by unfold stepR; num) _ 0
        · rfl
    · split
      · rename_i hw; subst hw
        refine ⟨6 + 8 * its k c + if 2 = 0 then 4 else 3, (numStart c 2 e).append (b := 6) ?_⟩
        refine Num.append (b := 6 + 8 * its k c) ?_ (numFin 2 _)
        have := numSteps (f := fun g => 6 + 2 * ((g + 3) / 4)) (num2 c) (16 * its k c) 0
        rwa [show 6 + 2 * ((0 + 3) / 4) = 6 from rfl, show 6 + 2 * ((0 + 16 * its k c + 3) / 4) = 6 + 8 * its k c by omega] at this
      · split
        · rename_i hw; subst hw
          exact ⟨_, (numStart c 3 e).append (b := 5) (numFin 3 5)⟩
        · have hm : m0 w = 5 := ite_eq_right (by omega)
          have h0 := numStart c w e
          rw [hm] at h0
          refine ⟨_, h0.append (b := 5) (c := 5 + (if w = 4 then 12 else 11) * (8 * its k c) + if w = 0 then 4 else 3) ⟨rfl, ?_⟩⟩
          · refine Num.append (b := 5 + (if w = 4 then 12 else 11) * (8 * its k c)) ?_ (numFin w _)
            refine Num.append (b := 5 + (if w = 4 then 12 else 11) * (8 * its k c)) ?_ ?_
            · simpa only [show Act.ptr.meets = 0 by rfl, Nat.zero_add, Nat.mul_zero, Nat.add_zero] using numSteps (f := fun r => 5 + (if w = 4 then 12 else 11) * r) (num3 k c w e) (8 * its k c) 0
            · by_cases hw : w = 4 <;> simp only [hw, ↓reduceIte] <;> num <;> rfl

/-! ## The meetings are the same for every lane -/

theorem mts_append (F G : List Entry) : mts (F ++ G) = mts F ++ mts G := List.filter_append ..
theorem mts_steps {st st' : Nat → List Entry} (h : ∀ g, mts (st g) = mts (st' g)) : ∀ n g, mts (steps st n g) = mts (steps st' n g)
  | 0, _ => rfl
  | n + 1, g => by change mts (st g ++ _) = mts (st' g ++ _); rw [mts_append, mts_append, h, mts_steps h n]

macro "same" : tactic => `(tactic| simp [mts, List.filter_cons, Act.site, *])
theorem mts1b (g : Nat) : mts (step1b e g) = mts (step1b e' g) := by
  unfold step1b only
  by_cases h1 : e <;> by_cases h2 : e' <;> by_cases h3 : g % 4 = 0 <;> by_cases h4 : g % 16 = 15 <;> same
theorem mts1 (g : Nat) : mts (step1 e g) = mts (step1 e' g) := by unfold step1; simp only [mts_append]; rw [mts1b e e' g]
theorem mts3 (r : Nat) : mts (step3 k c w e r) = mts (step3 k c w e' r) := by
  unfold step3 only
  by_cases h1 : e <;> by_cases h2 : e' <;> by_cases h3 : w = 4 <;> by_cases h4 : r % 8 = 0 <;> by_cases h5 : r % 8 = 7 <;> same
theorem mts0 (g : Nat) : mts (step0 k c g) = [] := by unfold step0; by_cases h1 : g % 4 = 0 <;> same
theorem mtsStart : mts (start c w e) = mts (start c w e') := by
  have h1 : ∀ {e : Prop} [Decidable e], mts (only e ((inits c).zipIdx.map (fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) ++ [⟨0, 40, 4, .fence (.restricted .mbarInit)⟩])) = [] := by
    intro e _; unfold only; split
    · refine List.filter_eq_nil_iff.2 fun y hy => ?_
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; simp [Act.site]
      · obtain rfl := List.mem_singleton.1 hy; simp [Act.site]
    · rfl
  unfold start
  simp only [mts_append]
  congr 3
  split
  · change mts ([_] ++ only e _) = mts ([_] ++ only e' _); rw [mts_append, mts_append, h1, h1]
  · rfl
theorem mts_prog : mts (prog k c w e) = mts (prog k c w e') := by
  unfold prog main
  rw [mts_append, mts_append, mtsStart c w e e']
  congr 1
  have empty : ∀ n g, steps (fun _ => []) n g = [] := fun n => by induction n with | zero => intro; rfl | succ n ih => intro g; exact ih (g + 1)
  have h0 : ∀ {e : Prop} [Decidable e], mts (only e (steps (step0 k c) (16 * its k c) 0 ++ tail0 (its k c))) = [] := by
    intro e _; unfold only; split
    · rw [mts_append, mts_steps (st' := fun _ => []) (fun g => mts0 k c g), empty]
      rfl
    · rfl
  have hR : ∀ {e : Prop} [Decidable e], mts (only e (steps (stepR c) (16 * its k c) 0)) = [] := by
    intro e _; unfold only; split
    · rw [mts_steps (st' := fun _ => []) (fun g => show mts (stepR c g) = [] from rfl), empty]
      rfl
    · rfl
  split
  · change mts ([_] ++ (only e _ ++ _)) = mts ([_] ++ (only e' _ ++ _)); simp only [mts_append, h0]
  split
  · split
    · simp only [mts_append]; rw [mts_steps (mts1 e e')]
    · change mts ([_] ++ (only e _ ++ _)) = mts ([_] ++ (only e' _ ++ _)); simp only [mts_append, hR]
  split
  · rfl
  split
  · rfl
  · change mts ([_] ++ (steps _ _ _ ++ _ ++ _)) = mts ([_] ++ (steps _ _ _ ++ _ ++ _)); simp only [mts_append]; rw [mts_steps (mts3 k c w e e')]

/-- **At one meeting, all lanes of a warp are at the same entry.** -/
theorem same_meet {k : KLaunch} {c w : Nat} {e e' : Prop} [Decidable e] [Decidable e'] {y z : Entry} (hy : y ∈ prog k c w e) (hz : z ∈ prog k c w e') (h1 : y.act.site.isSome) (h2 : z.act.site.isSome) (hm : y.m = z.m) : y = z := by
  obtain ⟨_, n1⟩ := numProg k c w e
  obtain ⟨_, n2⟩ := numProg k c w e'
  have a := (n1.at hy).2.2 h1
  have b := (n2.at hz).2.2 h2
  rw [mts_prog k c w e e', hm] at a
  exact Option.some.inj (a.symm.trans b)

/-! ## What the entries of a trace are -/

theorem mem_steps {st : Nat → List Entry} {y : Entry} : ∀ {n g : Nat}, y ∈ steps st n g ↔ ∃ j, g ≤ j ∧ j < g + n ∧ y ∈ st j
  | 0, g => ⟨fun h => (by cases h), fun ⟨j, _, _, _⟩ => (by omega)⟩
  | n + 1, g => by
    change y ∈ st g ++ steps st n (g + 1) ↔ _
    rw [List.mem_append, mem_steps]
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨g, by omega, by omega, h⟩
      · exact ⟨j, by omega, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      by_cases h : j = g
      · subst h; exact .inl h3
      · exact .inr ⟨j, by omega, by omega, h3⟩

/-- Where an entry of a trace stands. -/
inductive Has (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e] (y : Entry) : Prop
  | start (h : y ∈ start c w e)
  | elect (hw : w = 0) (h : y = ⟨0, 52, 5, .elect 170⟩)
  | step0 (hw : w = 0) (he : e) {g : Nat} (hg : g < 16 * its k c) (h : y ∈ step0 k c g)
  | drain0 (hw : w = 0) (he : e) (h : y ∈ tail0 (its k c))
  | step1 (hw : w = 1) (hc : c % 2 = 0) {g : Nat} (hg : g < 16 * its k c) (h : y ∈ step1 e g)
  | drain1 (hw : w = 1) (hc : c % 2 = 0) (h : y ∈ tail1 (its k c))
  | electR (hw : w = 1) (hc : c % 2 = 1) (h : y = ⟨0, 52, 6, .elect 1088⟩)
  | stepR (hw : w = 1) (hc : c % 2 = 1) (he : e) {g : Nat} (hg : g < 16 * its k c) (h : y ∈ stepR c g)
  | step2 (hw : w = 2) {g : Nat} (hg : g < 16 * its k c) (h : y ∈ step2 c g)
  | ptr (hw : 3 < w) (h : y = ⟨0, 60, 5, .ptr⟩)
  | step3 (hw : 3 < w) {r : Nat} (hr : r < 8 * its k c) (h : y ∈ step3 k c w e r)
  | drain3 (hw : w = 4) (h : y = ⟨1, 64 * (8 * its k c), 5 + 12 * (8 * its k c), .waitRead 0⟩)
  | fin {m : Nat} (h : y ∈ fin w m)

theorem has {y : Entry} (hy : y ∈ prog k c w e) : Has k c w e y := by
  unfold prog main at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact .start hy
  split at hy
  · rename_i hw
    rcases List.mem_cons.1 hy with hy | hy
    · exact .elect hw hy
    rcases List.mem_append.1 hy with hy | hy
    · unfold only at hy; split at hy
      · rename_i he
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨g, -, hg, hy⟩ := mem_steps.1 hy; exact .step0 hw he (by omega) hy
        · exact .drain0 hw he hy
      · cases hy
    · exact .fin hy
  split at hy
  · rename_i hw
    split at hy
    · rename_i hc
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨g, -, hg, hy⟩ := mem_steps.1 hy; exact .step1 hw hc (by omega) hy
        · exact .drain1 hw hc hy
      · exact .fin hy
    · rcases List.mem_cons.1 hy with hy | hy
      · exact .electR hw (by omega) hy
      rcases List.mem_append.1 hy with hy | hy
      · unfold only at hy; split at hy
        · obtain ⟨g, -, hg, hy⟩ := mem_steps.1 hy; exact .stepR hw (by omega) ‹_› (by omega) hy
        · cases hy
      · exact .fin hy
  split at hy
  · rename_i hw
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨g, -, hg, hy⟩ := mem_steps.1 hy; exact .step2 hw (by omega) hy
    · exact .fin hy
  split at hy
  · exact .fin hy
  · rcases List.mem_cons.1 hy with hy | hy
    · exact .ptr (by omega) hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨r, -, hr, hy⟩ := mem_steps.1 hy; exact .step3 (by omega) (by omega) hy
      · split at hy
        · exact .drain3 ‹_› (List.mem_singleton.1 hy)
        · cases hy
    · exact .fin hy

theorem has_fin : ∃ m, ∀ y ∈ fin w m, y ∈ prog k c w e := by
  unfold prog main
  by_cases h0 : w = 0
  · subst h0; exact ⟨6, fun y hy => by simp [hy]⟩
  by_cases h1 : w = 1
  · subst h1; by_cases hc : c % 2 = 0
    · exact ⟨6 + 129 * its k c, fun y hy => by simp [hy, hc]⟩
    · exact ⟨7, fun y hy => by simp [hy, hc]⟩
  by_cases h2 : w = 2
  · subst h2; exact ⟨6 + 8 * its k c, fun y hy => by simp [hy]⟩
  by_cases h3 : w = 3
  · subst h3; exact ⟨5, fun y hy => by simp [hy]⟩
  · exact ⟨5 + (if w = 4 then 12 else 11) * (8 * its k c), fun y hy => by simp only [h0, h1, h2, h3, ↓reduceIte, List.mem_append, List.mem_cons]; exact .inr (.inr (.inr hy))⟩

/-! A property of all entries of a step, by going through them. -/
section
variable {P : Entry → Prop} {c w : Nat} {e : Prop} [Decidable e]
macro "each" : tactic => `(tactic| simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, ↓reduceIte, *])

theorem all_only {F : List Entry} (h : e → ∀ y ∈ F, P y) : ∀ y ∈ only e F, P y := by unfold only; split <;> [exact h ‹_›; simp]
theorem all_if {q : Prop} [Decidable q] {F G : List Entry} (h : q → ∀ y ∈ F, P y) (h' : ¬q → ∀ y ∈ G, P y) : ∀ y ∈ (if q then F else G), P y := by split <;> [exact h ‹_›; exact h' ‹_›]
end

/-- Where a pair's barrier is come to and waited at. -/
def Cl (y : Entry) : Prop := match y.act with
  | .clu (some o) _ n => n = 0 ∧ y.ph = 0 ∧ y.n = 0 ∨ n = 1 ∧ y.ph = 0 ∧ y.n = 50 ∧ o = .release ∨ n = 2 ∧ y.ph = 2 ∧ y.n = 1 ∧ o = .relaxed
  | .clu none _ n => n = 0 ∧ y.ph = 0 ∧ y.n = 1 ∨ n = 1 ∧ y.ph = 0 ∧ y.n = 51 ∨ n = 2 ∧ y.ph = 2 ∧ y.n = 2
  | _ => True
theorem Cl.start : ∀ y ∈ start c w e, Cl y := by
  unfold MoeGemmSecond.start
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨by simp [Cl], all_if (fun hw => ?_) (by simp)⟩, all_if (fun _ => by simp [Cl]) (by simp)⟩, by simp [Cl]⟩
  subst hw
  refine List.forall_mem_cons.2 ⟨trivial, all_only fun _ => List.forall_mem_append.2 ⟨fun y hy => ?_, by simp [Cl]⟩⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; trivial
theorem Cl.step1 (g : Nat) : ∀ y ∈ step1 e g, Cl y := by
  unfold MoeGemmSecond.step1 step1b
  simp only [List.forall_mem_append]
  refine ⟨all_if (fun _ => by simp [Cl]) (by simp), ⟨⟨⟨⟨⟨⟨by simp [Cl], all_if (fun _ => all_only fun _ => by simp [Cl]) (by simp)⟩, by simp [Cl]⟩, all_only fun _ => by simp [Cl]⟩, by simp [Cl]⟩, all_only fun _ => by simp [Cl]⟩, all_if (fun _ => List.forall_mem_cons.2 ⟨by simp [Cl], all_only fun _ => by simp [Cl]⟩) (by simp)⟩, by simp [Cl]⟩
theorem Cl.step3 (r : Nat) : ∀ y ∈ step3 k c w e r, Cl y := by
  unfold MoeGemmSecond.step3
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨all_if (fun _ => by simp [Cl]) (by simp), all_if (fun _ => by simp [Cl]) (by simp)⟩, by simp [Cl]⟩, all_if (fun _ => by simp [Cl]) (by simp)⟩, by simp [Cl]⟩, all_if (fun hw => List.forall_mem_cons.2 ⟨?_, all_only fun _ => by simp [Cl]⟩) (by simp)⟩, by simp [Cl]⟩
  exact trivial
theorem Cl.step0 (g : Nat) : ∀ y ∈ step0 k c g, Cl y := by
  unfold MoeGemmSecond.step0; by_cases h : g % 4 = 0 <;> simp [Cl, h]
theorem Cl.step2 (g : Nat) : ∀ y ∈ step2 c g, Cl y := by
  unfold MoeGemmSecond.step2
  exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_append.2 ⟨all_if (fun _ => by simp [Cl]) (by simp), by simp [Cl]⟩⟩
theorem Cl.fin (m : Nat) : ∀ y ∈ fin w m, Cl y := by
  unfold MoeGemmSecond.fin; exact List.forall_mem_append.2 ⟨by simp [Cl], all_if (fun _ => by simp [Cl]) (by simp)⟩
theorem clu_at {y : Entry} (hy : y ∈ prog k c w e) : Cl y := by
  cases has k c w e hy with
  | start h => exact Cl.start c w e y h
  | elect hw h => subst hw h; trivial
  | step0 hw he hg h => exact Cl.step0 k c _ y h
  | step1 hw hc hg h => exact Cl.step1 e _ y h
  | step2 hw hg h => exact Cl.step2 c _ y h
  | step3 hw hr h => exact Cl.step3 k c w e _ y h
  | fin h => exact Cl.fin w _ y h
  | stepR _ _ _ _ h => unfold stepR at h; simp at h; rcases h with rfl | rfl | rfl <;> trivial
  | drain0 _ _ h =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    trivial
  | drain1 _ _ h => unfold tail1 at h; simp at h; rcases h with rfl | rfl <;> trivial
  | electR _ _ h | drain3 _ h | ptr _ h => subst h; trivial
end
end Lachesis.MoeGemmSecond
