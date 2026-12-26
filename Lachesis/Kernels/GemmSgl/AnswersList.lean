import Kernels.GemmSgl.Order

/-! # Where the lists ask, read and give back, and which bytes an action names -/

namespace Lachesis.GemmSgl.Ans
open Front

variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

/-- The request for the answer `v`. -/
def askE (v : Nat) : Entry := ⟨v + 1, 0, 709, m0 1 + v + 1, .ask (v % 2), true⟩

/-- An entry is of the opening, of a square, or of the end. -/
theorem parts (h : x ∈ acts k c w l W a V) : x ∈ opening k c w l W ∨ x ∈ before w ∨ (∃ v < V, x ∈ visit k c w l W a v) ∨ x ∈ closing k c w V := by
  unfold acts at h
  simp only [List.mem_append, mem_loop] at h
  rcases h with ((h | h) | ⟨v, -, hv, h⟩) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨v, by omega, h⟩))
  · exact .inr (.inr (.inr h))

/-- What an action touches of shared memory: a barrier below the answers, an answer, or a place behind them. -/
def Off : Act → Prop
  | .init o _ | .wait o _ _ _ | .arrive _ o _ _ _ | .commit o _ => o + 8 ≤ 344
  | .load _ o o' _ _ _ _ => o' + 8 ≤ 344 ∧ 17408 ≤ o
  | .ask s | .answer s _ => s < 2
  | .put o _ _ _ => 512 ≤ o
  | _ => True

theorem all_loop {α : Type} {st : Nat → List α} {f g : Nat} {P : α → Prop} : (∀ x ∈ loop st f g, P x) ↔ ∀ i, g ≤ i → i < g + f → ∀ x ∈ st i, P x := by
  simp only [mem_loop]
  exact ⟨fun h i h1 h2 x hx => h x ⟨i, h1, h2, hx⟩, fun h x ⟨i, h1, h2, hx⟩ => h i h1 h2 x hx⟩
theorem all_ite {α : Type} {p : Prop} [Decidable p] {A : List α} {P : α → Prop} : (∀ x ∈ (if p then A else []), P x) ↔ (p → ∀ x ∈ A, P x) := by
  by_cases h : p <;> simp [h]

/-- What holds of every entry of a list that is written out, one by one. -/
local macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, List.mem_range, all_loop, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, $ls,*]
  try (repeat' apply And.intro)
  all_goals try (intros; omega)))

theorem off_opening : ∀ x ∈ opening k c w l W, Off x.act := by
  unfold opening setUp initFence op inits0 inits1 inits3 inits4 inits5 inits6
  each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt]

theorem off_before : ∀ x ∈ before w, Off x.act := by
  unfold before op
  split
  · each [Off]
  split
  · each [Off]
  · each [Off]

theorem off_visit {v : Nat} : ∀ x ∈ visit k c w l W a v, Off x.act := by
  unfold visit
  split
  · unfold loading load1 reading
    each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt, rowsAt, colsAt]
  split
  · unfold listening hear1 reading
    each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt, rowsAt, colsAt]
  split
  · unfold asking reading
    each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt, rowsAt, colsAt]
  split
  · unfold multiplying mul1 reading
    dsimp only
    split
    · each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt, rowsAt, colsAt]
    · each [all_ite, Off, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt, doneAt, rowsAt, colsAt]
  split
  · refine forall_storing (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun q _ m => ?_) (fun q _ m => ?_) fun q _ m => ?_
    · unfold reading; each [Off, ansAt, backAt]
    · unfold scaleRow; each [all_ite, Off]
    · unfold scaleCol; split <;> each [Off]
    · unfold taken; each [all_ite, Off, tfullAt, temptyAt]
    · unfold kept bufAt; each [Off]
    · unfold copied; each [all_ite, Off]
  · each [Off]

theorem off_closing : ∀ x ∈ closing k c w V, Off x.act := by
  unfold closing
  dsimp only
  split
  · each [Off, emptyAt]
  split
  · each [Off, backAt]
  split
  · split <;> each [Off, temptyAt, doneAt]
  · each [Off]

theorem off (h : x ∈ acts k c w l W a V) : Off x.act := by
  rcases parts h with h | h | ⟨v, -, h⟩ | h
  exacts [off_opening _ h, off_before _ h, off_visit _ h, off_closing _ h]

/-! ## Who reads an answer, and where -/

/-- The warps that read the answers: all, but warp 1 only in the first block. -/
def Reads (k : KLaunch) (c w : Nat) : Prop := w = 1 → rk k c = 0
/-- The five lines at which warp `w` waits for an answer, loads it, and gives the slot back behind two fences; the step and the meetings that they stand at. -/
def line5 (w : Nat) : Fin 5 → Nat := if w = 2 then ![504, 507, 516, 517, 521] else if w = 1 then ![721, 724, 733, 735, 739] else if w = 0 then ![815, 818, 827, 828, 832] else if w = 3 then ![1756, 1759, 1768, 1770, 1774] else ![1085, 1088, 1097, 1098, 1102]
def stepR (k : KLaunch) (w : Nat) : Nat := if w = 2 ∨ w = 3 then steps k + 1 else 0
def meetR (k : KLaunch) (c w v : Nat) : Nat :=
  if w = 2 then m0 w + v * (steps k + 1) + steps k + 1 else if w = 1 then m0 w + v + 1 else if w = 0 then if rk k c % 2 = 0 then m0 w + 3 + v * (5 * steps k + 1) else m0 w + 3 else if w = 3 then m0 w + v * 2 + 2 else m0 w + 1 + v * 14
def readE (k : KLaunch) (c w v : Nat) (n : Fin 5) (x : Act) : Entry := ⟨v + 1, stepR k w, line5 w n, meetR k c w v, x, false⟩

theorem line5_lt {n : Fin 5} (h : n ≠ 0) : line5 w 0 < line5 w n := by
  unfold line5; split <;> [skip; split <;> [skip; split <;> [skip; split]]] <;> (revert n; decide)

/-- The five entries are on the list. -/
theorem reads_mem {v : Nat} (h : Reads k c w) (hv : v < V) : ∀ x ∈ reading v (stepR k w) (meetR k c w v) (line5 w), x ∈ acts k c w l W a V := by
  refine fun x hx => of_visit hv ?_
  unfold visit
  unfold stepR meetR line5 at hx
  by_cases h2 : w = 2
  · simp only [h2, true_or, ↓reduceIte] at hx ⊢; unfold loading; exact List.mem_append_right _ hx
  by_cases h3 : w = 3
  · subst h3; simp at hx ⊢; unfold listening; exact List.mem_append_right _ hx
  by_cases h1 : w = 1
  · simp only [h1, h h1, ↓reduceIte, true_and, OfNat.one_ne_ofNat, or_self] at hx ⊢; unfold asking; exact List.mem_append_right _ hx
  by_cases h0 : w = 0
  · simp only [h0, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, or_self] at hx ⊢
    unfold multiplying; dsimp only
    split
    · simp only [*, ↓reduceIte] at hx ⊢; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    · simp only [*, ↓reduceIte] at hx ⊢; exact hx
  · have h4 : 4 ≤ w := by omega
    simp only [h2, h3, h1, h0, h4, ↓reduceIte, false_and, or_self] at hx ⊢
    exact in_storing.1 _ hx

/-- A request, the load of an answer and the arrival behind it stand on the list nowhere else. -/
def Only (k : KLaunch) (c w V : Nat) (x : Entry) : Prop := match x.act with
  | .ask _ => w = 1 ∧ rk k c = 0 ∧ ∃ v < V, x = askE v
  | .answer _ _ => Reads k c w ∧ ∃ v < V, x = readE k c w v 1 (.answer (v % 2) v)
  | .arrive r o _ _ _ => r = 0 → 224 ≤ o → o < 240 → Reads k c w ∧ ∃ v < V, x = readE k c w v 4 (.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster)
  | _ => True

theorem only_opening : ∀ x ∈ opening k c w l W, Only k c w V x := by
  unfold opening setUp initFence op
  each [all_ite, Only]
theorem only_before : ∀ x ∈ before w, Only k c w V x := by
  unfold before op
  split
  · each [Only]
  split
  · each [Only]
  · each [Only]
/-- What is left of a list: the two entries of `reading`. -/
local macro "both" : tactic => `(tactic| (
  · simp [Reads, *]
  · refine ⟨_, ‹_ < _›, ?_⟩; simp [readE, stepR, line5, meetR, *]
  · refine fun _ _ _ => ⟨by simp [Reads, *], _, ‹_ < _›, ?_⟩; simp [readE, stepR, line5, meetR, *]))
theorem only_visit {v : Nat} (hv : v < V) : ∀ x ∈ visit k c w l W a v, Only k c w V x := by
  unfold visit
  split
  · subst w
    unfold loading load1 reading
    each [all_ite, Only, fullAt, goAt]
    both
  split
  · subst w
    unfold listening hear1 reading
    each [all_ite, Only, fullAt, emptyAt]
    both
  split
  · rename_i h; obtain ⟨rfl, hr⟩ := h
    unfold asking reading
    each [all_ite, Only, askedAt, ansAt]
    · exact ⟨v, hv, rfl⟩
    both
  split
  · subst w
    unfold multiplying mul1 reading
    dsimp only
    split
    · each [all_ite, Only]
      both
    · each [all_ite, Only]
      both
  split
  · have h1 : w ≠ 1 := by omega
    have h3 : w ≠ 3 := by omega
    have T (q m : Nat) : ∀ x ∈ taken k c w v q m, Only k c w V x := by unfold taken; each [all_ite, Only, temptyAt]
    have K (q m : Nat) : ∀ x ∈ kept k c w l a v q m, Only k c w V x := by unfold kept; each [Only]
    have C (q m : Nat) : ∀ x ∈ copied k c w a v q m, Only k c w V x := by unfold copied; each [all_ite, Only]
    unfold storing; simp only [List.forall_mem_append, and_assoc]
    refine ⟨?_, ?_, ?_, T _ _, K _ _, T _ _, C _ _, K _ _, T _ _, C _ _, K _ _, T _ _, C _ _, K _ _, C _ _⟩
    · unfold reading; each [Only]
      · exact fun h => (h1 h).elim
      · exact ⟨v, hv, by simp [readE, stepR, line5, meetR, *]⟩
      · exact fun _ _ _ => ⟨fun h => (h1 h).elim, v, hv, by simp [readE, stepR, line5, meetR, *]⟩
    · unfold scaleRow; each [all_ite, Only]
    · unfold scaleCol; split <;> each [Only]
  · each [Only]
theorem only_closing : ∀ x ∈ closing k c w V, Only k c w V x := by
  unfold closing
  dsimp only
  split
  · each [Only]
  split
  · each [Only]
  split
  · split <;> each [Only, doneAt]
  · each [Only]

theorem only (h : x ∈ acts k c w l W a V) : Only k c w V x := by
  rcases parts h with h | h | ⟨v, hv, h⟩ | h
  exacts [only_opening _ h, only_before _ h, only_visit hv _ h, only_closing _ h]

/-- The request for the answer `v`, and what the asking warp does before it in the same round. -/
theorem asks_mem {v : Nat} (h : rk k c = 0) (hv : v < V) :
    ∀ x ∈ [⟨v + 1, 0, 692, m0 1 + v, .wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster, false⟩, ⟨v + 1, 0, 693, m0 1 + v, .fence (.restricted (.sharedCluster true)), false⟩,
      ⟨v + 1, 0, 706, m0 1 + v + 1, .fence (.thread .release .cta), true⟩, askE v], x ∈ acts k c 1 l W a V := by
  refine fun x hx => of_visit hv ?_
  unfold visit asking
  simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  simp only [OfNat.one_ne_ofNat, ↓reduceIte, and_self, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hx with rfl | rfl | rfl | rfl <;> simp [askE]

end Lachesis.GemmSgl.Ans
