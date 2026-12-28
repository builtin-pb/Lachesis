import Kernels.GemmListener.Laws

/-! # Where a storing thread's actions stand

`Stands` says of each action on a list where it stands and what it touches; `in_storing` gives a quarter's entries back.
-/

namespace Lachesis.GemmListener.Quarter
open Front

/-- The lines of quarter `q`: the first store to its buffer, the meeting behind them, the copy, the meeting behind it, and the first load of its scales. -/
def putL (q : Nat) : Nat := [1506, 1616, 1727, 1844].getD q 0
def barL (q : Nat) : Nat := [1513, 1623, 1734, 1851].getD q 0
def cpL (q : Nat) : Nat := [1517, 1628, 1739, 1856].getD q 0
def scL (q : Nat) : Nat := [1412, 1525, 1636, 1747].getD q 0

/-- Where a thread of the block stores its results of a quarter. -/
def putAt (at' q j : Nat) : Nat := bufAt q + (64 * at' + 16 * (at' / 2 % 4 ^^^ j))

/-- What an entry of thread `c`, `w`, `l`'s list is, by its action. -/
def Stands (k : KLaunch) (c w l : Nat) (a : Nat → Nat) (V : Nat) (x : Entry) : Prop :=
  match x.act with
  | .init o _ | .wait o .. | .query o .. | .arrive _ o .. | .commit o _ => o + 8 ≤ 352
  | .ask s | .answer s _ => s < 2
  | .load _ o o' .. => 33792 ≤ o ∧ o' + 8 ≤ 352
  | .put o q j _ => 4 ≤ w ∧ x.lead = false ∧ q < 4 ∧ j < 4 ∧ o = putAt (32 * (w - 4) + l) q j ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = putL q + j
  | .store q X Y Z => w = 4 ∧ x.lead = false ∧ q < 4 ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = cpL q ∧ X = (firstCol k c a v + 32 * q) % 2 ^ 32 ∧ Y = ownRow k c a v ∧ Z = slice k c a v
  | .stage i _ => 4 ≤ w ∧ x.lead = false ∧ field k 1304 1 = 1 ∧ i = 32 * (w - 4) + l ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1366
  | .cols i => 4 ≤ w ∧ x.lead = false ∧ field k 1304 1 = 1 ∧ ∃ q < 4, ∃ n < 8, i = 8 * q + n ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = scL q + n
  | .barSync id _ => x.lead = false ∧ (id = 1 → 4 ≤ w ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i ∈ laps k)
  | _ => True

section
variable {k : KLaunch} {c w l W : Nat} {a : Nat → Nat} {V : Nat} {x : Entry}

theorem stands_opening (hx : x ∈ opening k c w l W) : Stands k c w l a V x := by
  unfold opening setUp initFence op at hx
  have e : ∀ p ∈ inits0 k c ++ inits1 ++ inits3 ++ inits4 ++ inits5 ++ inits6, p.2.1 + 8 ≤ 352 := by
    simp [inits0, inits1, inits3, inits4, inits5, inits6, loop, fullAt, emptyAt, ansAt, backAt, tfullAt, temptyAt, goAt, askedAt]
  simp only [List.mem_append] at e hx
  have ini {i m : Nat} {xs : List (Nat × Nat × Nat)} {A : Prop} [Decidable A] (hs : ∀ p ∈ xs, p.2.1 + 8 ≤ 352) (h : x ∈ if A then (⟨0, 0, i, m - 1, .elect, false⟩ : Entry) :: xs.map fun p => ⟨0, 0, p.1, m, .init p.2.1 p.2.2, true⟩ else []) : Stands k c w l a V x := by
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · trivial
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact hs p hp
    · cases h
  have triv {ys : List Entry} (hy : ∀ y ∈ ys, Stands k c w l a V y) (h : x ∈ ys) : Stands k c w l a V x := hy x h
  rcases hx with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact ini (fun p hp => e p (by simp only [hp, true_or, or_true])) h
    | (refine triv ?_ h; simp [Stands]; done)
    | (split at h <;> simp at h; subst h; simp [Stands, doneAt])

theorem stands_reading {v j m : Nat} {i : Fin 5 → Nat} (hx : x ∈ reading v j m i) : Stands k c w l a V x := by
  simp only [reading, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only [Stands, ansAt, backAt] <;> omega

theorem stands_storing {v : Nat} (hv : v < V) (hw : 4 ≤ w) (hx : x ∈ storing k c w l a v) : Stands k c w l a V x := by
  have hS {q m i : Nat} (hq : q < 4) (hi : i = scL q) (h : x ∈ scales k v q m i) : Stands k c w l a V x := by
    unfold scales at h; split at h
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      exact ⟨hw, rfl, ‹_›, q, hq, n, List.mem_range.1 hn, rfl, v, hv, rfl, rfl, by rw [hi]⟩
    · cases h
  have hP {q m i i' i'' : Nat} (hq : q < 4) (hi : i' = putL q) (hb : i'' ∈ laps k) (h : x ∈ scaled k c w l a v q m i i' i'') : Stands k c w l a V x := by
    unfold scaled at h
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((⟨-, rfl | rfl⟩ | rfl) | ⟨-, rfl | rfl | rfl⟩) | h) | rfl | rfl
    · simp only [Stands, tfullAt]; omega
    · trivial
    · trivial
    · trivial
    · trivial
    · simp only [Stands, temptyAt]; omega
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      exact ⟨hw, rfl, hq, List.mem_range.1 hn, rfl, v, hv, rfl, rfl, by rw [hi]⟩
    · trivial
    · exact ⟨rfl, fun _ => ⟨hw, v, hv, rfl, rfl, hb⟩⟩
  have hC {q m i i' : Nat} (hq : q < 4) (hi : i = cpL q) (hb : i' ∈ laps k) (h : x ∈ copied k c w a v q m i i') : Stands k c w l a V x := by
    unfold copied at h
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨hw4, rfl | rfl | rfl⟩ | rfl
    · exact ⟨hw4, rfl, hq, v, hv, rfl, rfl, hi, rfl, rfl, rfl⟩
    · trivial
    · trivial
    · exact ⟨rfl, fun _ => ⟨hw, v, hv, rfl, rfl, hb⟩⟩
  have lap {i : Nat} (h : i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) : i ∈ laps k := List.mem_append_right _ h
  unfold storing at hx
  simp only [List.mem_append] at hx
  rcases hx with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact stands_reading h
  · unfold scaleRow at h; split at h <;> (try split at h) <;> simp at h <;> subst h <;> trivial
  · unfold scaleCol at h
    split at h
    · rename_i hf
      rcases List.mem_append.1 h with h | h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · trivial
          · obtain rfl := List.mem_singleton.1 h; exact ⟨hw, rfl, hf, rfl, v, hv, rfl, rfl, rfl⟩
        · obtain rfl := List.mem_singleton.1 h; exact ⟨hw, rfl, hf, rfl, v, hv, rfl, rfl, rfl⟩
      · obtain rfl := List.mem_singleton.1 h; exact ⟨rfl, fun _ => ⟨hw, v, hv, rfl, rfl, by simp [laps, hf]⟩⟩
    · obtain rfl := List.mem_singleton.1 h; trivial
  · obtain rfl := List.mem_singleton.1 h; simp only [Stands, tfullAt]; omega
  all_goals first
    | exact hS (by decide) rfl h
    | exact hP (by decide) rfl (lap (by decide)) h
    | exact hC (by decide) rfl (lap (by decide)) h

/-- **Every entry of a list stands where `Stands` says.** -/
theorem stands (hx : x ∈ acts k c w l W a V) : Stands k c w l a V x := by
  unfold acts at hx
  simp only [List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact stands_opening h
  · unfold before op at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> trivial
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨rfl, fun h => by simp at h⟩
        · trivial
      · cases h
  · obtain ⟨v, -, hv, h⟩ := mem_loop.1 h
    rw [Nat.zero_add] at hv
    unfold visit at h
    split at h
    · unfold loading at h
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((⟨-, rfl | rfl⟩ | rfl) | h) | rfl) | h
      · simp only [Stands, askedAt]; omega
      · simp only [Stands, goAt]; omega
      · simp only [Stands, emptyAt]; omega
      · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
        unfold load1 at h
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ <;> simp only [Stands, emptyAt, fullAt, rowsAt, colsAt] <;> omega
      · trivial
      · exact stands_reading h
    split at h
    · unfold listening at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
        unfold hear1 at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Stands, emptyAt, fullAt] <;> omega
      · exact stands_reading h
    split at h
    · unfold asking at h
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl) | h
      · simp only [Stands, goAt]; omega
      · simp only [Stands, askedAt]; omega
      · simp only [Stands, backAt]; omega
      · trivial
      · simp only [Stands, ansAt]; omega
      · trivial
      · trivial
      · simp only [Stands]; omega
      · exact stands_reading h
    split at h
    · unfold multiplying at h
      dsimp only at h
      split at h
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((h | rfl | rfl) | h) | rfl | rfl
        · exact stands_reading h
        · simp only [Stands, fullAt]; omega
        · simp only [Stands, temptyAt]; omega
        · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
          unfold mul1 at h
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Stands, emptyAt, fullAt] <;> omega
        · trivial
        · simp only [Stands, tfullAt]; omega
      · exact stands_reading h
    split at h
    · exact stands_storing hv ‹_› h
    · cases h
  · unfold closing at h
    dsimp only at h
    split at h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; simp only [Stands, emptyAt]; omega
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only [Stands, backAt] <;> omega
    split at h
    · simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl | h) | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl
      · trivial
      · split at h
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; simp only [Stands, temptyAt]; omega
        · obtain rfl := List.mem_singleton.1 h; simp only [Stands, doneAt]; omega
      all_goals simp [Stands, doneAt]
    · cases h

/-! ## A quarter's entries -/

/-- An entry of square `v` at line `i`, for all lanes. -/
def Sits (v i : Nat) (A : Act) (x : Entry) : Prop := x.v = v + 1 ∧ x.j = 0 ∧ x.i = i ∧ x.act = A ∧ x.lead = false

theorem of_storing {v : Nat} (hv : v < V) (hw : 4 ≤ w) (hx : x ∈ storing k c w l a v) : x ∈ acts k c w l W a V := by
  unfold acts
  refine List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨v, Nat.zero_le _, by omega, ?_⟩))
  have h0 : w ≠ 2 := by omega
  have h1 : w ≠ 1 := by omega
  have h2 : w ≠ 0 := by omega
  have h3 : w ≠ 3 := by omega
  simpa [visit, h0, h1, h2, h3, hw] using hx

/-- Finds a part of `storing` in it. -/
local macro "here" : tactic => `(tactic| (rename_i x hx; (try simp +zetaDelta only at hx); unfold storing; simp only [List.mem_append]; simp only [hx, true_or, or_true]))

/-- **What a storing thread does for quarter `q` of square `v`**: its stores, their fence, the meeting; and, if it is of the first such warp, the copy, its commit, the wait. -/
theorem in_storing {v q : Nat} (hv : v < V) (hw : 4 ≤ w) (hq : q < 4) :
    (∀ j < 4, ∃ own, ∃ x ∈ acts k c w l W a V, Sits v (putL q + j) (.put (putAt (32 * (w - 4) + l) q j) q j own) x) ∧
    (∃ x ∈ acts k c w l W a V, Sits v (putL q + 4) (.fence (.proxy (.sp .shared))) x) ∧
    (∃ x ∈ acts k c w l W a V, Sits v (barL q) (.barSync 1 128) x) ∧
    (w = 4 → (∃ X Y Z, ∃ x ∈ acts k c w l W a V, Sits v (cpL q) (.store q X Y Z) x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (cpL q + 1) .commitG x) ∧ ∃ x ∈ acts k c w l W a V, Sits v (cpL q + 2) .waitRead x) := by
  have hP {m i i' i'' : Nat} (hs : ∀ x ∈ scaled k c w l a v q m i i' i'', x ∈ storing k c w l a v) (hi : i' = putL q) (hb : i'' = barL q) :
      (∀ j < 4, ∃ own, ∃ x ∈ acts k c w l W a V, Sits v (putL q + j) (.put (putAt (32 * (w - 4) + l) q j) q j own) x) ∧
      (∃ x ∈ acts k c w l W a V, Sits v (putL q + 4) (.fence (.proxy (.sp .shared))) x) ∧ ∃ x ∈ acts k c w l W a V, Sits v (barL q) (.barSync 1 128) x := by
    subst hi hb
    unfold scaled at hs
    refine ⟨fun j hj => ⟨_, _, of_storing hv hw (hs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))), rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, of_storing hv hw (hs _ (List.mem_append_right _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩, ⟨_, of_storing hv hw (hs _ (List.mem_append_right _ (.tail _ (.head _)))), rfl, rfl, rfl, rfl, rfl⟩⟩
  have hC {m i i' : Nat} (hs : ∀ x ∈ copied k c w a v q m i i', x ∈ storing k c w l a v) (hi : i = cpL q) (h4 : w = 4) :
      (∃ X Y Z, ∃ x ∈ acts k c w l W a V, Sits v (cpL q) (.store q X Y Z) x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (cpL q + 1) .commitG x) ∧ ∃ x ∈ acts k c w l W a V, Sits v (cpL q + 2) .waitRead x := by
    unfold copied at hs
    simp only [h4, ↓reduceIte, List.cons_append, List.nil_append] at hs
    subst hi
    rw [← h4] at hs
    exact ⟨⟨_, _, _, _, of_storing hv hw (hs _ (.head _)), rfl, rfl, rfl, rfl, rfl⟩, ⟨_, of_storing hv hw (hs _ (.tail _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩, ⟨_, of_storing hv hw (hs _ (.tail _ (.tail _ (.head _)))), rfl, rfl, rfl, rfl, rfl⟩⟩
  let m := if field k 1304 1 = 1 then m0 w + 1 + v * meets4 k + 1 else m0 w + 1 + v * meets4 k
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  · obtain ⟨h1, h2, h3⟩ := hP (m := m) (i := 1425) (i' := 1506) (i'' := 1513) (fun _ _ => by here) rfl rfl
    exact ⟨h1, h2, h3, hC (m := m + 2) (i := 1517) (i' := 1523) (fun _ _ => by here) rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hP (m := m + 3) (i := 1535) (i' := 1616) (i'' := 1623) (fun _ _ => by here) rfl rfl
    exact ⟨h1, h2, h3, hC (m := m + 5) (i := 1628) (i' := 1634) (fun _ _ => by here) rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hP (m := m + 6) (i := 1646) (i' := 1727) (i'' := 1734) (fun _ _ => by here) rfl rfl
    exact ⟨h1, h2, h3, hC (m := m + 8) (i := 1739) (i' := 1745) (fun _ _ => by here) rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hP (m := m + 9) (i := 1757) (i' := 1844) (i'' := 1851) (fun _ _ => by here) rfl rfl
    exact ⟨h1, h2, h3, hC (m := m + 12) (i := 1856) (i' := 1864) (fun _ _ => by here) rfl⟩

/-- The scale that each thread stages in a square, and the meeting behind it. -/
theorem in_stage {v : Nat} (hv : v < V) (hw : 4 ≤ w) (hf : field k 1304 1 = 1) : (∃ own, ∃ x ∈ acts k c w l W a V, Sits v 1366 (.stage (32 * (w - 4) + l) own) x) ∧ ∃ x ∈ acts k c w l W a V, Sits v 1369 (.barSync 1 128) x := by
  have hs {m : Nat} (h : ∀ x ∈ scaleCol k c w l a v m, x ∈ storing k c w l a v) : (∃ own, ∃ x ∈ acts k c w l W a V, Sits v 1366 (.stage (32 * (w - 4) + l) own) x) ∧ ∃ x ∈ acts k c w l W a V, Sits v 1369 (.barSync 1 128) x := by
    unfold scaleCol at h
    rw [ite_eq_left hf] at h
    refine ⟨?_, _, of_storing hv hw (h _ (List.mem_append_right _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩
    split at h
    · exact ⟨_, _, of_storing hv hw (h _ (List.mem_append_left _ (.tail _ (.head _)))), rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, _, of_storing hv hw (h _ (List.mem_append_left _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩
  exact hs (m := m0 w + 1 + v * meets4 k) fun _ _ => by here

end

section
variable {k : KLaunch} {d : KDecoded} {E : Type} (W : World k d E) (t : Thread k) {v q : Nat}
attribute [local irreducible] acts

/-- `in_storing` and `in_stage` for a thread of a `World`. -/
theorem in_quarter (hv : v < W.sq (World.clu t)) (hw : 4 ≤ wp t) (hq : q < 4) :
    (∀ j < 4, ∃ own, ∃ x ∈ W.prog t, Sits v (putL q + j) (.put (putAt (32 * (wp t - 4) + ln t) q j) q j own) x) ∧
    (∃ x ∈ W.prog t, Sits v (putL q + 4) (.fence (.proxy (.sp .shared))) x) ∧
    (∃ x ∈ W.prog t, Sits v (barL q) (.barSync 1 128) x) ∧
    (wp t = 4 → (∃ X Y Z, ∃ x ∈ W.prog t, Sits v (cpL q) (.store q X Y Z) x) ∧ (∃ x ∈ W.prog t, Sits v (cpL q + 1) .commitG x) ∧ ∃ x ∈ W.prog t, Sits v (cpL q + 2) .waitRead x) :=
  in_storing hv hw hq
theorem in_scale (hv : v < W.sq (World.clu t)) (hw : 4 ≤ wp t) (hf : field k 1304 1 = 1) :
    (∃ own, ∃ x ∈ W.prog t, Sits v 1366 (.stage (32 * (wp t - 4) + ln t) own) x) ∧ ∃ x ∈ W.prog t, Sits v 1369 (.barSync 1 128) x := in_stage hv hw hf
end

end Lachesis.GemmListener.Quarter
