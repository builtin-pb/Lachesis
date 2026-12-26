import Kernels.GemmSgl.Laws

/-! # Where a storing thread's actions stand

`Stands` says of each action on a list where it stands and what it touches; `in_quarter` gives a quarter's entries back.
-/

namespace Lachesis.GemmSgl.Quarter
open Front

/-- Where a thread of the block stores its results of a quarter. -/
def putAt (at' q j : Nat) : Nat := bufAt q + (64 * at' + 16 * (at' / 2 % 4 ^^^ j))

/-- What an entry of thread `c`, `w`, `l`'s list is, by its action. -/
def Stands (k : KLaunch) (c w l : Nat) (a : Nat → Nat) (V : Nat) (x : Entry) : Prop :=
  match x.act with
  | .init o _ | .wait o .. | .arrive _ o .. | .commit o _ => o + 8 ≤ 352
  | .ask s | .answer s _ => s < 2
  | .load _ o o' .. => 17408 ≤ o ∧ o' + 8 ≤ 352
  | .put o q j _ => 4 ≤ w ∧ x.lead = false ∧ q < 4 ∧ j < 4 ∧ o = putAt (32 * (w - 4) + l) q j ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = putL q + j
  | .store q X Y Z => w = 4 ∧ x.lead = false ∧ q < 4 ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = cpL q ∧ X = (firstCol k c a v + 32 * q) % 2 ^ 32 ∧ Y = ownRow k c a v ∧ Z = slice k c a v
  | .stage i _ => 4 ≤ w ∧ x.lead = false ∧ i = 32 * (w - 4) + l ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1201
  | .cols i => 4 ≤ w ∧ x.lead = false ∧ ∃ q < 4, ∃ n < 8, i = 8 * q + n ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i = scL q n
  | .barSync id _ => x.lead = false ∧ (id = 1 → 4 ≤ w ∧ ∃ v < V, x.v = v + 1 ∧ x.j = 0 ∧ x.i ∈ laps)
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

theorem stands_storing {v : Nat} (hv : v < V) (hw : 4 ≤ w) : ∀ x ∈ storing k c w l a v, Stands k c w l a V x := by
  have bar {i m : Nat} (h : i ∈ laps) : Stands k c w l a V ⟨v + 1, 0, i, m, .barSync 1 128, false⟩ := ⟨rfl, fun _ => ⟨hw, v, hv, rfl, rfl, h⟩⟩
  refine forall_storing (fun m x => stands_reading) (fun m => ?_) (fun m => ?_) (fun q hq m => ?_) (fun q hq m x h => ?_) fun q hq m => ?_
  · unfold scaleRow; split <;> simp [Stands]
  · unfold scaleCol; simp only [List.forall_mem_append]
    have st {own : Bool} : Stands k c w l a V ⟨v + 1, 0, 1201, m, .stage (32 * (w - 4) + l) own, false⟩ := ⟨hw, rfl, rfl, v, hv, rfl, rfl, rfl⟩
    refine ⟨?_, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact bar (by decide)⟩
    split <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨trivial, st⟩
    · exact st
  · unfold taken; simp only [List.forall_mem_append]
    refine ⟨⟨⟨fun x h => ?_, ?_⟩, by simp [Stands]⟩, ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h; exact ⟨hw, rfl, q, hq, n, List.mem_range.1 hn, rfl, v, hv, rfl, rfl, rfl⟩
    · split <;> simp [Stands, tfullAt]; omega
    · split <;> simp [Stands, temptyAt]; omega
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    exact ⟨hw, rfl, hq, List.mem_range.1 hn, rfl, v, hv, rfl, rfl, rfl⟩
  · unfold copied; simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨⟨trivial, bar ((by decide : ∀ q < 4, barL q + 1 ∈ laps) q hq)⟩, ?_⟩, bar ((by decide : ∀ q < 4, endL q ∈ laps) q hq)⟩
    split
    · rename_i hw4
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨hw4, rfl, hq, v, hv, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial, trivial, trivial⟩
    · simp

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
      rcases h with ((⟨-, rfl | rfl⟩ | h) | rfl) | h
      · simp only [Stands, askedAt]; omega
      · simp only [Stands, goAt]; omega
      · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
        unfold load1 at h
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl <;> simp only [Stands, emptyAt, fullAt, rowsAt, colsAt] <;> omega
      · trivial
      · exact stands_reading h
    split at h
    · unfold listening at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((rfl | h) | rfl) | h
      · trivial
      · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
        unfold hear1 at h
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl <;> simp only [Stands, emptyAt, fullAt] <;> omega
      · trivial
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
        rcases h with ((h | rfl) | h) | rfl | rfl
        · exact stands_reading h
        · simp only [Stands, temptyAt]; omega
        · obtain ⟨j, -, -, h⟩ := mem_loop.1 h
          unfold mul1 at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Stands, emptyAt, fullAt] <;> omega
        · trivial
        · simp only [Stands, tfullAt]; omega
      · exact stands_reading h
    split at h
    · exact stands_storing hv ‹_› _ h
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

/-- **What a storing thread does for quarter `q` of square `v`**: its stores; their fence, and the meeting; the meeting behind the copy; and, if it is of the first such warp, the copy, its commit, the wait, and a fence. -/
theorem in_quarter' {v q : Nat} (hv : v < V) (hw : 4 ≤ w) (hq : q < 4) :
    (∀ j < 4, ∃ own, ∃ x ∈ acts k c w l W a V, Sits v (putL q + j) (.put (putAt (32 * (w - 4) + l) q j) q j own) x) ∧
    (∃ x ∈ acts k c w l W a V, Sits v (barL q) (.fence (.proxy (.sp .shared))) x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (barL q + 1) (.barSync 1 128) x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (endL q) (.barSync 1 128) x) ∧
    (w = 4 → (∃ X Y Z, ∃ x ∈ acts k c w l W a V, Sits v (cpL q) (.store q X Y Z) x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (cpL q + 1) .commitG x) ∧ (∃ x ∈ acts k c w l W a V, Sits v (cpL q + 2) .waitRead x) ∧
      ∃ x ∈ acts k c w l W a V, Sits v (cpL q + 3) (.fence (.proxy (.sp .shared))) x) := by
  obtain ⟨-, ⟨_, hk⟩, ⟨_, hc⟩⟩ := (in_storing (k := k) (c := c) (w := w) (l := l) (v := v) (a := a)).2.2.2 q hq
  have sit {i m : Nat} {A : Act} (h : ⟨v + 1, 0, i, m, A, false⟩ ∈ storing k c w l a v) : ∃ x ∈ acts k c w l W a V, Sits v i A x := ⟨_, of_storing hv hw h, rfl, rfl, rfl, rfl, rfl⟩
  unfold copied at hc
  refine ⟨fun j hj => ⟨_, sit (hk _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))⟩, sit (hc _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))), sit (hc _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))),
    sit (hc _ (List.mem_append_right _ (.head _))), fun h4 => ?_⟩
  have hc := fun x hx => hc x (List.mem_append_left _ (List.mem_append_right _ hx))
  rw [ite_eq_left h4] at hc
  exact ⟨⟨_, _, _, sit (hc _ (.head _))⟩, sit (hc _ (.tail _ (.head _))), sit (hc _ (.tail _ (.tail _ (.head _)))), sit (hc _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

/-- The scale that each thread stages in a square, and the meeting behind it. -/
theorem in_stage {v : Nat} (hv : v < V) (hw : 4 ≤ w) : (∃ own, ∃ x ∈ acts k c w l W a V, Sits v 1201 (.stage (32 * (w - 4) + l) own) x) ∧ ∃ x ∈ acts k c w l W a V, Sits v 1204 (.barSync 1 128) x := by
  have h := (in_storing (k := k) (c := c) (w := w) (l := l) (v := v) (a := a)).2.2.1
  unfold scaleCol at h
  refine ⟨?_, _, of_storing hv hw (h _ (List.mem_append_right _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩
  split at h
  · exact ⟨_, _, of_storing hv hw (h _ (List.mem_append_left _ (.tail _ (.head _)))), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, of_storing hv hw (h _ (List.mem_append_left _ (.head _))), rfl, rfl, rfl, rfl, rfl⟩

end

section
variable {k : KLaunch} {d : KDecoded} {E : Type} (W : World k d E) (t : Thread k) {v q : Nat}
attribute [local irreducible] acts

/-- `in_quarter'` and `in_stage` for a thread of a `World`. -/
theorem in_quarter (hv : v < W.sq (World.clu t)) (hw : 4 ≤ wp t) (hq : q < 4) :
    (∀ j < 4, ∃ own, ∃ x ∈ W.prog t, Sits v (putL q + j) (.put (putAt (32 * (wp t - 4) + ln t) q j) q j own) x) ∧
    (∃ x ∈ W.prog t, Sits v (barL q) (.fence (.proxy (.sp .shared))) x) ∧ (∃ x ∈ W.prog t, Sits v (barL q + 1) (.barSync 1 128) x) ∧ (∃ x ∈ W.prog t, Sits v (endL q) (.barSync 1 128) x) ∧
    (wp t = 4 → (∃ X Y Z, ∃ x ∈ W.prog t, Sits v (cpL q) (.store q X Y Z) x) ∧ (∃ x ∈ W.prog t, Sits v (cpL q + 1) .commitG x) ∧ (∃ x ∈ W.prog t, Sits v (cpL q + 2) .waitRead x) ∧
      ∃ x ∈ W.prog t, Sits v (cpL q + 3) (.fence (.proxy (.sp .shared))) x) :=
  in_quarter' hv hw hq
theorem in_scale (hv : v < W.sq (World.clu t)) (hw : 4 ≤ wp t) :
    (∃ own, ∃ x ∈ W.prog t, Sits v 1201 (.stage (32 * (wp t - 4) + ln t) own) x) ∧ ∃ x ∈ W.prog t, Sits v 1204 (.barSync 1 128) x := in_stage hv hw
end

end Lachesis.GemmSgl.Quarter
