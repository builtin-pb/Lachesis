import Kernels.FA4Causal.Heard
import Kernels.FA4Causal.Sync

/-! # An execution read against the plan

Since all that counts is heard rightly, every event is one of the plan's entries, or a thread's reading of its parameters, or a meeting's.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec

structure Play (k : KLaunch) (d : KDecoded) (q : Call) (pre runs : Thread k → List Rec) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (z : Thread k → State) : Prop where
  V : View k d q pre runs H
  L : Lanes d q pre runs P Q ts F' z

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}


/-- Record `r`, the `i`-th of thread `t`, is entry `x`'s. -/
structure Seen (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (t : Thread k) (i : Nat) (x : Item) (r : Rec) : Prop where
  came : Came P ts F' t i x
  rec_ : (runs t)[i]? = some r
  is : Is k q t x r

/-- Event `e` is `y`, of stage `j` of the record of entry `x` of thread `t`. -/
structure Do (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Item) (i j : Nat) (y : Ev Loc) (e : E) : Prop where
  seen : ∃ r, Seen k q runs P ts F' t i x r
  ev : H.ev e = .own t (t, i) j y

noncomputable abbrev wld (runs : Thread k → List Rec) (t : Thread k) : World := world runs t.1

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' : Nat} {x x' : Item} {r r' : Rec} {e e' : E} {y y' : Ev Loc}
include W

theorem set : Setup k d q := W.V.set
theorem ha : H.Admitted := W.V.ha
theorem he : (k.prog d).ExecutesUpTo runs H := W.V.he
theorem wp_lt (t : Thread k) : wp t < 16 := W.set.wp_lt t
theorem clean (N c : Nat) : Clean runs P Q H F' c N := truth W.V W.L N c

/-- What comes before a record's entry in the plan is what its thread has done before it. -/
theorem came_split (h : Came P ts F' t i x) : i ≤ (P t).length ∧ ∃ F, plan q runs t = ((ts t).take i).filterMap id ++ x :: F := by
  rcases h with h | ⟨rfl, F, h⟩
  · have hl := (List.getElem?_eq_some_iff.1 h).1
    have hle : i ≤ (P t).length := by rw [← (W.L t).path.split.2]; exact hl.le
    refine ⟨hle, ((ts t).drop (i + 1)).filterMap id ++ F' t, (upto W.V W.L (u := t) hle).2.trans ?_⟩
    rw [List.drop_eq_getElem_cons hl, (List.getElem?_eq_some_iff.1 h).2]; rfl
  · refine ⟨le_rfl, F, (upto W.V W.L (u := t) le_rfl).2.trans ?_⟩
    rw [List.drop_eq_nil_of_le (W.L t).path.split.2.le, h]; rfl

theorem mem (h : Came P ts F' t i x) : x ∈ plan q runs t := by obtain ⟨-, F, e⟩ := W.came_split h; rw [e]; simp
theorem ent (h : Came P ts F' t i x) : x.toEntry ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := entry_mem (W.mem h)

theorem lt_of (h : Came P ts F' t i x) (h' : Came P ts F' t i' x') (hi : i < i') : x.toEntry.lt x'.toEntry := by
  obtain ⟨hl, F, e⟩ := W.came_split h'
  refine before_lt W.set e ?_
  rcases h with h | ⟨rfl, _⟩
  · exact List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt hi]; exact h), rfl⟩
  · omega

theorem lt_iff (h : Came P ts F' t i x) (h' : Came P ts F' t i' x') : i < i' ↔ x.toEntry.lt x'.toEntry := by
  refine ⟨W.lt_of h h', fun hl => ?_⟩
  rcases Nat.lt_trichotomy i i' with hi | hi | hi
  · exact hi
  · subst hi
    have : x = x' := by
      rcases h with h | ⟨h0, F, h⟩ <;> rcases h' with h' | ⟨h0', F1, h'⟩
      · rw [h] at h'; cases h'; rfl
      · have := (List.getElem?_eq_some_iff.1 h).1; rw [(W.L t).path.split.2] at this; omega
      · have := (List.getElem?_eq_some_iff.1 h').1; rw [(W.L t).path.split.2] at this; omega
      · rw [h] at h'; cases h'; rfl
    subst this; unfold Entry.lt at hl; omega
  · have := W.lt_of h' h hi
    unfold Entry.lt at hl this; omega

/-- An entry stands at one place, and has one record. -/
theorem one (h : Came P ts F' t i x) (h' : Came P ts F' t i' x') (hp : x.place = x'.place) : i = i' ∧ x = x' := by
  have hi : i = i' := by
    simp only [Entry.place, Prod.mk.injEq] at hp
    rcases Nat.lt_trichotomy i i' with hi | hi | hi
    · have := W.lt_of h h' hi; unfold Entry.lt at this; omega
    · exact hi
    · have := W.lt_of h' h hi; unfold Entry.lt at this; omega
  subst hi
  refine ⟨rfl, ?_⟩
  rcases h with h | ⟨h0, F, h⟩ <;> rcases h' with h' | ⟨h0', F1, h'⟩
  · rw [h] at h'; cases h'; rfl
  · have := (List.getElem?_eq_some_iff.1 h).1; rw [(W.L t).path.split.2] at this; omega
  · have := (List.getElem?_eq_some_iff.1 h').1; rw [(W.L t).path.split.2] at this; omega
  · rw [h] at h'; cases h'; rfl

/-- What the plan has before an entry is done before it. -/
theorem done_ (h : Came P ts F' t i x) {en : Entry} (hx : en ∈ prog k q t.1 (wld runs t) (wp t) (ln t)) (hlt : en.lt x.toEntry) : ∃ i' m r', i' < i ∧ Seen k q runs P ts F' t i' ⟨en, m⟩ r' := by
  obtain ⟨m, hm⟩ := item_mem hx 0
  obtain ⟨hl, F, e⟩ := W.came_split h
  have hG := mem_before W.set e hm hlt
  obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.1 hG
  obtain rfl : o = some ⟨en, m⟩ := ho'
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
  have hlt : i' < i := by
    have := (List.getElem?_eq_some_iff.1 hi').1
    have := List.length_take_le i (ts t); omega
  rw [List.getElem?_take_of_lt hlt] at hi'
  have hlP : i' < (P t).length := by omega
  have hr := List.getElem?_eq_getElem hlP
  rcases (W.L t).path.at hr with ⟨h3, -⟩ | ⟨x', -, h3, hd, -⟩ <;> rw [hi'] at h3 <;> cases h3
  exact ⟨i', m, _, hlt, .inl hi', in_runs W.V W.L hr, hd⟩

/-- **Each event is an entry's**, but for what is read of the parameters and what a meeting does. -/
theorem planned (hev : H.ev e = .own t (t, i) k' y) (hr : (runs t)[i]? = some r) (hy : Real r y) : Quiet r ∨ ∃ x, Seen k q runs P ts F' t i x r := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ plan q runs t, clock (wp t) x.toEntry < N := by
    generalize plan q runs t = F
    induction F with
    | nil => exact ⟨0, by simp⟩
    | cons a F ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨max N (clock (wp t) a.toEntry + 1), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h x hx; omega
  rcases where_ W.V W.L (W.clean N t.1) rfl hr hev hy with h | ⟨G, x, F, h1, h2, -, -, h3⟩ | ⟨G, x, F, h1, h2, -⟩
  · exact .inl h
  · exact .inr ⟨x, h3, hr, h2⟩
  · have := hN x (by rw [h1]; simp); omega

/-- A stage's one event of an entry that is done. -/
theorem there {en : Entry} {m : Nat} (hs : Seen k q runs P ts F' t i ⟨en, m⟩ r) (hev : H.ev e = .own t (t, i') k' y) {j1 : Nat} {y1 : Ev Loc} (hlt : i < i' ∨ i = i' ∧ j < k') (hy : (r.own[j]?).bind (·[j1]?) = some y1) : ∃ e1, Do k q runs P ts F' H t ⟨en, m⟩ i j y1 e1 := by
  obtain ⟨e1, h1⟩ := W.V.back hev (i' := i) (k'' := j) (j := j1) hlt (z := y1) (by simp [ownAt, hs.rec_, hy])
  exact ⟨e1, ⟨_, hs⟩, h1⟩
end Play
end Lachesis.FA4Causal
