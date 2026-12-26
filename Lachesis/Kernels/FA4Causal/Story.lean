import Kernels.FA4Causal.Table

/-! # The scheduler's words, thread by thread: what comes before what

From the one order of `Table`, the few facts that the ring of the two barriers needs. The round of a record is the number of notes that its thread made before it.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {c w l : Nat}

/-- A record that notes an answer. -/
def IsNote (c : Nat) (r : Rec) : Prop := ∃ v, r = arriveRec c noted 0 v
open Classical in
/-- How many notes a thread made before its record `i`. -/
noncomputable def round_ (c : Nat) (rs : List Rec) (i : Nat) : Nat := ((rs.take i).filter fun r => decide (IsNote c r)).length

theorem mem_mb {c o p : Nat} : sm c p ∈ mb c o ↔ o ≤ p ∧ p < o + 8 := by
  rw [mem_by]
  constructor
  · rintro ⟨p', h, h1, h2⟩; rw [sm_eq, sm_eq] at h; cases h; exact ⟨h1, h2⟩
  · exact fun h => ⟨p, rfl, h.1, h.2⟩

theorem note_touches {r : Rec} (h : IsNote c r) : Touches c r := by
  obtain ⟨v, rfl⟩ := h
  exact .inl ⟨_, .head _, _, .head _, sm c noted, mem_mb.2 (by decide), .inl ⟨noted, by decide, by decide, rfl⟩⟩

/-- The states between the records. -/
theorem Letters.states {n p : Nat} {rs : List Rec} (h : Letters c w l n p rs) : ∃ f : Nat → Nat × Nat, f 0 = (n, p) ∧ ∀ (i : Nat) r, rs[i]? = some r → Letter c w l (f i).1 (f i).2 r (f (i + 1)).1 (f (i + 1)).2 := by
  induction h with
  | nil => exact ⟨fun _ => (_, _), rfl, fun i r h => by simp at h⟩
  | @cons n p r n' p' rs h hs ih =>
    obtain ⟨f, h0, hf⟩ := ih
    refine ⟨fun i => match i with | 0 => (n, p) | i + 1 => f i, rfl, fun i r' hi => ?_⟩
    cases i with
    | zero => cases hi; simp only [h0]; exact h
    | succ i => exact hf i r' hi

theorem Letter.note_iff {n p n' p' : Nat} {r : Rec} (h : Letter c w l n p r n' p') : (IsNote c r ∧ p = 5 ∧ n' = n + 1 ∧ p' = 0) ∨ (¬IsNote c r ∧ n' = n ∧ p ≤ p') := by
  have ne {o tx : Nat} {v : Val} (h : o ≠ noted ∨ tx ≠ 0) : ¬IsNote c (arriveRec c o tx v) := by
    rintro ⟨v', h'⟩
    simp only [arriveRec, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, Upd.mb.injEq, and_true, true_and] at h'
    obtain ⟨h1, h4, -⟩ := h'
    have h5 : sm c o ∈ mb c noted := by rw [← h1]; exact mem_mb.2 (by omega)
    have h6 : sm c noted ∈ mb c o := by rw [h1]; exact mem_mb.2 (by omega)
    rw [mem_mb] at h5 h6
    rcases h with h | h
    · omega
    · exact h (by exact_mod_cast h4)
  cases h with
  | ready hw => exact .inr ⟨fun ⟨v, h⟩ => by simp [waitRec, arriveRec] at h, rfl, by omega⟩
  | pledge hw hl => exact .inr ⟨ne (.inl (by decide)), rfl, by omega⟩
  | ask hw hp => exact .inr ⟨fun ⟨v, h⟩ => by simp [askRec, arriveRec] at h, rfl, by omega⟩
  | wait hp => exact .inr ⟨fun ⟨v, h⟩ => by simp [waitRec, arriveRec] at h, rfl, by split at hp <;> omega⟩
  | told => exact .inr ⟨fun ⟨v, h⟩ => by simp [toldRec, arriveRec] at h, rfl, le_rfl⟩
  | fence => exact .inr ⟨fun ⟨v, h⟩ => by simp [fenceRec, arriveRec] at h, rfl, by omega⟩
  | note => exact .inl ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩
  | other h => exact .inr ⟨fun hn => h (note_touches hn), rfl, le_rfl⟩

theorem round_succ {rs : List Rec} {i : Nat} {r : Rec} (h : rs[i]? = some r) : (IsNote c r → round_ c rs (i + 1) = round_ c rs i + 1) ∧ (¬IsNote c r → round_ c rs (i + 1) = round_ c rs i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  unfold round_
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append, List.filter_cons]
  constructor <;> intro hn <;> simp [hn]

theorem round_mono {rs : List Rec} {i i' : Nat} (h : i ≤ i') : round_ c rs i ≤ round_ c rs i' := by
  unfold round_
  exact ((List.take_sublist_take_left h).filter _).length_le

theorem round_take {rs : List Rec} {i n : Nat} (h : i ≤ n) : round_ c (rs.take n) i = round_ c rs i := by
  unfold round_; rw [List.take_take, Nat.min_eq_left h]

theorem fence_none : ¬Touches c fenceRec := by
  rintro (⟨st, h, a, ha, -⟩ | ⟨u, h, -⟩)
  · rw [List.mem_singleton.1 h] at ha; cases List.mem_singleton.1 ha
  · cases h

/-- Before the last part of a round there is its fence. -/
theorem fence_between {rs : List Rec} {f : Nat → Nat × Nat} (hf : ∀ (i : Nat) r, rs[i]? = some r → Letter c w l (f i).1 (f i).2 r (f (i + 1)).1 (f (i + 1)).2) {x : Nat} (hx : (f (x + 1)).2 = 4) :
    ∀ j ≤ rs.length, x + 1 ≤ j → (f j).2 = 5 → ∃ y, x < y ∧ y < j ∧ rs[y]? = some fenceRec
  | 0, _, h, _ => by omega
  | j + 1, hj, h, h5 => by
    rcases Nat.eq_or_lt_of_le h with e | h
    · rw [← e, hx] at h5; omega
    have hr := List.getElem?_eq_getElem (show j < rs.length by omega)
    by_cases h4 : (f j).2 = 5
    · obtain ⟨y, h1, h2, h3⟩ := fence_between hf hx j (by omega) (by omega) h4
      exact ⟨y, h1, by omega, h3⟩
    · have hL := hf j _ hr
      generalize e : rs[j] = r at hL hr
      generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL h4 h5
      cases hL with
      | fence => exact ⟨j, by omega, by omega, hr⟩
      | other => exact (h4 h5).elim
      | _ => omega

/-- What record `i`, which touches the scheduler's words, is, and what came before it. -/
structure Story (c w l : Nat) (rs : List Rec) (i : Nat) (r : Rec) : Prop where
  kind : (w = 14 ∧ ∃ v u, r = waitRec c noted (round_ c rs i) v u) ∨ (w = 14 ∧ l = 0 ∧ ∃ v, r = arriveRec c answered 16 v) ∨ (w = 14 ∧ ∃ x u, r = askRec c x u) ∨
    (∃ v u, r = waitRec c answered (round_ c rs i + 1) v u) ∨ (∃ v v', r = toldRec c v v') ∨ IsNote c r
  /-- Warp 14 waited for the last answer's notes before it arrives for the round's answer, asks for it or waits for it. -/
  ready : w = 14 → (¬∃ v u, r = waitRec c noted (round_ c rs i) v u) → ∃ (i' : Nat) (v u : Val), i' < i ∧ rs[i']? = some (waitRec c noted (round_ c rs i) v u) ∧ round_ c rs i' = round_ c rs i
  /-- An answer was waited for before it is read or noted. -/
  waited : (∃ v v', r = toldRec c v v') ∨ IsNote c r → ∃ (i' : Nat) (v u : Val), i' < i ∧ rs[i']? = some (waitRec c answered (round_ c rs i + 1) v u) ∧ round_ c rs i' = round_ c rs i
  /-- A fence stands between the reading of an answer and the note. -/
  fenced : IsNote c r → ∀ (i' : Nat) (v v' : Val), i' < i → rs[i']? = some (toldRec c v v') → round_ c rs i' = round_ c rs i → ∃ i1, i' < i1 ∧ i1 < i ∧ rs[i1]? = some fenceRec
  met : ∃ (i1 i2 : Nat) (r1 r2 : Rec), i1 < i2 ∧ i2 < i ∧ rs[i1]? = some r1 ∧ rs[i2]? = some r2 ∧ Bar0 c r1 ∧ Bar0 c r2

/-- The last answer was noted. -/
theorem noted_before {rs : List Rec} : ∀ {i : Nat}, 0 < round_ c rs i → ∃ (i' : Nat) (r : Rec), i' < i ∧ rs[i']? = some r ∧ IsNote c r ∧ round_ c rs i' + 1 = round_ c rs i
  | 0, h => by simp [round_] at h
  | i + 1, h => by
    cases hr : rs[i]? with
    | none =>
      have e : round_ c rs (i + 1) = round_ c rs i := by
        have hl := List.getElem?_eq_none_iff.1 hr
        unfold round_; rw [List.take_of_length_le (by omega), List.take_of_length_le hl]
      rw [e] at h ⊢
      obtain ⟨i', r, h1, h2⟩ := noted_before h
      exact ⟨i', r, by omega, h2⟩
    | some r =>
      by_cases hn : IsNote c r
      · exact ⟨i, r, by omega, hr, hn, ((round_succ hr).1 hn).symm⟩
      · rw [(round_succ hr).2 hn] at h ⊢
        obtain ⟨i', r, h1, h2⟩ := noted_before h
        exact ⟨i', r, by omega, h2⟩

theorem early_note {r : Rec} (h : Early c r) : ¬IsNote c r := by
  intro hn
  obtain ⟨v, rfl⟩ := id hn
  rcases h with h | ⟨n, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨rest, u, v', -, h, -⟩
  · exact h (note_touches hn)
  · simp [arriveRec] at h
  · simp [arriveRec] at h
  · have := congrArg List.length h; simp [arriveRec] at this

/-- What stands behind each state. -/
theorem behind {rs : List Rec} {f : Nat → Nat × Nat} (h0 : f 0 = (0, 0)) (hf : ∀ (i : Nat) r, rs[i]? = some r → Letter c w l (f i).1 (f i).2 r (f (i + 1)).1 (f (i + 1)).2) : ∀ j ≤ rs.length,
    (w = 14 → 1 ≤ (f j).2 → ∃ (i : Nat) (v u : Val), i < j ∧ rs[i]? = some (waitRec c noted (f j).1 v u) ∧ (f i).1 = (f j).1) ∧
    (4 ≤ (f j).2 → ∃ (i : Nat) (v u : Val), i < j ∧ rs[i]? = some (waitRec c answered ((f j).1 + 1) v u) ∧ (f i).1 = (f j).1)
  | 0, _ => by rw [h0]; exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := behind h0 hf j (by omega)
    have hr := List.getElem?_eq_getElem (show j < rs.length by omega)
    have hL := hf j _ hr
    generalize rs[j] = r at hr hL
    have keep (e1 : (f (j + 1)).1 = (f j).1) (e2 : w = 14 → 1 ≤ (f (j + 1)).2 → 1 ≤ (f j).2 ∨ ∃ v u, r = waitRec c noted (f j).1 v u) (e3 : 4 ≤ (f (j + 1)).2 → 4 ≤ (f j).2 ∨ ∃ v u, r = waitRec c answered ((f j).1 + 1) v u) :
        (w = 14 → 1 ≤ (f (j + 1)).2 → ∃ (i : Nat) (v u : Val), i < j + 1 ∧ rs[i]? = some (waitRec c noted (f (j + 1)).1 v u) ∧ (f i).1 = (f (j + 1)).1) ∧
        (4 ≤ (f (j + 1)).2 → ∃ (i : Nat) (v u : Val), i < j + 1 ∧ rs[i]? = some (waitRec c answered ((f (j + 1)).1 + 1) v u) ∧ (f i).1 = (f (j + 1)).1) := by
      rw [e1]
      refine ⟨fun hw hp => ?_, fun hp => ?_⟩
      · rcases e2 hw hp with h | ⟨v, u, rfl⟩
        · obtain ⟨i, v, u, hi, h⟩ := h1 hw h; exact ⟨i, v, u, by omega, h⟩
        · exact ⟨j, v, u, by omega, hr, rfl⟩
      · rcases e3 hp with h | ⟨v, u, rfl⟩
        · obtain ⟨i, v, u, hi, h⟩ := h2 h; exact ⟨i, v, u, by omega, h⟩
        · exact ⟨j, v, u, by omega, hr, rfl⟩
    clear h1 h2
    generalize e : f j = a at hL keep
    generalize e' : f (j + 1) = b at hL keep ⊢
    obtain ⟨n, p⟩ := a; obtain ⟨n', p'⟩ := b
    simp only at hL keep ⊢
    cases hL with
    | ready hw => exact keep rfl (fun _ _ => .inr ⟨_, _, rfl⟩) (by omega)
    | pledge hw hl => exact keep rfl (fun _ _ => .inl (by omega)) (by omega)
    | ask hw hp =>
      have h1 : 1 ≤ p := by clear keep; omega
      exact keep rfl (fun _ _ => .inl h1) (by omega)
    | wait hp => exact keep rfl (fun hw _ => .inl (by rw [ite_eq_left hw] at hp; omega)) (fun _ => .inr ⟨_, _, rfl⟩)
    | told => exact keep rfl (fun _ _ => .inl (by omega)) (fun _ => .inl le_rfl)
    | fence => exact keep rfl (fun _ _ => .inl (by omega)) (fun _ => .inl le_rfl)
    | note => exact ⟨fun _ h => by omega, fun h => by omega⟩
    | other h => exact keep rfl (fun _ h => .inl h) (fun h => .inl h)

/-- **A thread's records touch the scheduler's words as the story says**, or are among its first; and in a round it arrives for the answer once, asks once, and notes once. -/
theorem stories {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} (h : Setup k d q) {rs : List Rec} (hl : Prog.Later (env k d t) (env k d t).start rs) (hb : Begun t rs) {i : Nat} {r : Rec} (hi : rs[i]? = some r) (ht : Touches t.1 r) :
    Early t.1 r ∧ (∀ i' r', i' ≤ i → rs[i']? = some r' → Early t.1 r') ∨ Story t.1 (wp t) (ln t) rs i r ∧
      ∀ (i' : Nat), i' < i → round_ t.1 rs i' = round_ t.1 rs i → (∀ v v', r = arriveRec t.1 answered 16 v → rs[i']? ≠ some (arriveRec t.1 answered 16 v')) ∧ ∀ x u, r = askRec t.1 x u → (∀ x' u', rs[i']? ≠ some (askRec t.1 x' u')) ∧ ∀ v v', rs[i']? ≠ some (toldRec t.1 v v') := by
  obtain ⟨pro, rest, rfl, hp, hL, hm⟩ := letters h hl hb
  obtain ⟨f, h0, hf⟩ := hL.states
  have early {i' : Nat} {r' : Rec} (hi' : i' < pro.length) (hr' : (pro ++ rest)[i']? = some r') : Early t.1 r' := by
    rw [List.getElem?_append_left hi'] at hr'; exact hp _ (List.mem_of_getElem? hr')
  by_cases hlt : i < pro.length
  · exact .inl ⟨early hlt hi, fun i' r' h1 h2 => early (by omega) h2⟩
  right
  -- the round is the first half of the state
  have hround : ∀ j ≤ rest.length, round_ t.1 (pro ++ rest) (pro.length + j) = (f j).1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]; unfold round_
      rw [Nat.add_zero, List.take_left', List.filter_eq_nil_iff.2 fun r hr => by simpa using early_note (hp r hr)]
      · rfl
      · rfl
    | succ j ih =>
      intro hj
      have hr := List.getElem?_eq_getElem (show j < rest.length by omega)
      have hr' : (pro ++ rest)[pro.length + j]? = some rest[j] := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hr]
      have := round_succ (c := t.1) hr'
      rw [ih (by omega)] at this
      rcases (hf j _ hr).note_iff with ⟨h1, -, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [h2]; exact this.1 h1
      · rw [h2]; exact this.2 h1
  obtain ⟨j, rfl⟩ : ∃ j, i = pro.length + j := ⟨i - pro.length, by omega⟩
  have hr : rest[j]? = some r := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi; exact hi
  have hj : j < rest.length := (List.getElem?_eq_some_iff.1 hr).1
  have hR := hround j (by omega)
  obtain ⟨hA, hB⟩ := behind h0 hf j (by omega)
  have hL := hf j r hr
  have lift {x : Nat} {r' : Rec} (h : rest[x]? = some r') : (pro ++ rest)[pro.length + x]? = some r' := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h]
  have mono : ∀ a b, a ≤ b → b ≤ rest.length → (f a).1 = (f b).1 → (f a).2 ≤ (f b).2 := by
    intro a b hab hb he
    induction b with
    | zero => obtain rfl : a = 0 := by omega
              exact le_rfl
    | succ b ih =>
      rcases Nat.lt_or_ge b a with h | h
      · obtain rfl : a = b + 1 := by omega
        exact le_rfl
      · have h1 : (f a).1 ≤ (f b).1 := by rw [← hround a (by omega), ← hround b (by omega)]; exact round_mono (by omega)
        rcases (hf b _ (List.getElem?_eq_getElem (by omega))).note_iff with ⟨-, -, h2, -⟩ | ⟨-, h2, h3⟩
        · omega
        · exact Nat.le_trans (ih h (by omega) (by omega)) h3
  refine ⟨?_, ?_⟩
  · constructor
    · rw [hR]
      generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL
      cases hL with
      | ready hw => exact .inl ⟨hw, _, _, rfl⟩
      | pledge hw hl => exact .inr (.inl ⟨hw, hl, _, rfl⟩)
      | ask hw hp => exact .inr (.inr (.inl ⟨hw, _, _, rfl⟩))
      | wait hp => exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
      | told => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
      | note => exact .inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))
      | fence => exact (fence_none ht).elim
      | other h => exact (h ht).elim
    · intro hw hn
      rw [hR] at hn ⊢
      have hp : 1 ≤ (f j).2 := by
        generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL hn
        cases hL with
        | ready hw => exact (hn ⟨_, _, rfl⟩).elim
        | pledge | told | note => omega
        | fence => exact (fence_none ht).elim
        | ask hw hp => omega
        | wait hp => rw [ite_eq_left hw] at hp; omega
        | other h => exact (h ht).elim
      obtain ⟨x, v, u, h1, h2, h3⟩ := hA hw hp
      exact ⟨pro.length + x, v, u, by omega, lift h2, by rw [hround x (by omega), h3]⟩
    · intro hn
      rw [hR]
      have hp : 4 ≤ (f j).2 := by
        generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL
        cases hL with
        | told | note => omega
        | fence => exact (fence_none ht).elim
        | other h => exact (h ht).elim
        | _ => exfalso; rcases hn with ⟨_, _, hn⟩ | ⟨_, hn⟩ <;> simp [waitRec, arriveRec, askRec, toldRec] at hn
      obtain ⟨x, v, u, h1, h2, h3⟩ := hB hp
      exact ⟨pro.length + x, v, u, by omega, lift h2, by rw [hround x (by omega), h3]⟩
    · intro hn i' v v' hlt' hr' he
      have h1 : ¬i' < pro.length := fun h => by
        rcases early h hr' with h | ⟨n, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨rest, u, v', -, h, -⟩
        · exact h (.inl ⟨_, .head _, _, .head _, sm t.1 answerAt, mem_by.2 ⟨_, rfl, le_rfl, by omega⟩, .inl ⟨answerAt, by decide, by decide, rfl⟩⟩)
        · simp [toldRec] at h
        · simp [toldRec] at h
        · have := congrArg List.length h; simp [toldRec] at this
      obtain ⟨x, rfl⟩ : ∃ x, i' = pro.length + x := ⟨i' - pro.length, by omega⟩
      have hx : rest[x]? = some (toldRec t.1 v v') := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hr'; exact hr'
      have h4 : (f (x + 1)).2 = 4 := by
        have hL := hf x _ hx
        generalize e : toldRec t.1 v v' = r at hL
        generalize (f x).1 = n, (f x).2 = p, (f (x + 1)).1 = n', (f (x + 1)).2 = p' at hL
        cases hL with
        | told => rfl
        | other h => exact (h (e ▸ .inl ⟨_, .head _, _, .head _, sm t.1 answerAt, mem_by.2 ⟨_, rfl, le_rfl, by omega⟩, .inl ⟨answerAt, by decide, by decide, rfl⟩⟩)).elim
        | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
      have h5 : (f j).2 = 5 := (hL.note_iff.resolve_right fun h => h.1 hn).2.1
      obtain ⟨y, h6, h7, h8⟩ := fence_between hf h4 j (by omega) (by omega) h5
      exact ⟨pro.length + y, by omega, by omega, lift h8⟩
    · obtain ⟨i1, i2, r1, r2, h1, h2, h3, h4, h5⟩ := hm (by rintro rfl; simp at hj)
      have l2 := (List.getElem?_eq_some_iff.1 h3).1
      exact ⟨i1, i2, r1, r2, h1, by omega, by rw [List.getElem?_append_left (by omega), h2], by rw [List.getElem?_append_left l2, h3], h4, h5⟩
  · intro i' hi' he
    have key {r' : Rec} (hr' : (pro ++ rest)[i']? = some r') (hn : ¬Early t.1 r') : ∃ x, x < j ∧ i' = pro.length + x ∧ rest[x]? = some r' ∧ (f x).1 = (f j).1 ∧ (f (x + 1)).2 ≤ (f j).2 ∨ IsNote t.1 r' := by
      have h1 : ¬i' < pro.length := fun h => hn (early h hr')
      obtain ⟨x, rfl⟩ : ∃ x, i' = pro.length + x := ⟨i' - pro.length, by omega⟩
      have hx : rest[x]? = some r' := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hr'; exact hr'
      rw [hround x (by omega), hR] at he
      rcases (hf x r' hx).note_iff with ⟨h2, -⟩ | ⟨-, h2, -⟩
      · exact ⟨0, .inr h2⟩
      · exact ⟨x, .inl ⟨by omega, rfl, hx, he, mono (x + 1) j (by omega) (by omega) (by rw [h2, he])⟩⟩
    have notNote {o tx : Nat} {v : Val} (h : tx ≠ 0) : ¬IsNote t.1 (arriveRec t.1 o tx v) := by
      rintro ⟨v', h'⟩
      simp only [arriveRec, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, Upd.mb.injEq, and_true, true_and] at h'
      exact h (by exact_mod_cast h'.2.1)
    have ans : sm t.1 answered ∈ mb t.1 answered := mem_mb.2 (by omega)
    have tk : Talk t.1 (sm t.1 answered) := .inl ⟨answered, by decide, by decide, rfl⟩
    refine ⟨fun v v' e hr' => ?_, fun x u e => ⟨fun x' u' hr' => ?_, fun v v' hr' => ?_⟩⟩ <;> subst e
    · obtain ⟨y, ⟨-, -, hy, -, hle⟩ | hn⟩ := key hr' (by
        rintro (h | ⟨n, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨_, _, _, -, h, -⟩)
        · exact h (.inl ⟨_, .head _, _, .head _, _, ans, tk⟩)
        · simp [arriveRec] at h
        · simp [arriveRec] at h
        · have := congrArg List.length h; simp [arriveRec] at this)
      · have h1 : (f j).2 = 1 := by
          generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL
          generalize e : arriveRec t.1 answered 16 v = r at hL
          cases hL with
          | pledge => rfl
          | other h => exact (h (e ▸ ht)).elim
          | note => exact (notNote (o := answered) (tx := 16) (v := v) (by decide) ⟨_, e⟩).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        have h2 : (f (y + 1)).2 = 2 := by
          have hL := hf y _ hy
          generalize (f y).1 = n, (f y).2 = p, (f (y + 1)).1 = n', (f (y + 1)).2 = p' at hL
          generalize e : arriveRec t.1 answered 16 v' = r at hL
          cases hL with
          | pledge => rfl
          | other h => exact (h (e ▸ .inl ⟨_, .head _, _, .head _, _, ans, tk⟩)).elim
          | note => exact (notNote (o := answered) (tx := 16) (v := v') (by decide) ⟨_, e⟩).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        omega
      · exact notNote (by decide) hn
    · have ha : Touches t.1 (askRec t.1 x' u') := .inr ⟨_, .head _, _, .tail _ (.head _), rfl, _, ans, tk⟩
      obtain ⟨y, ⟨-, -, hy, -, hle⟩ | hn⟩ := key hr' (by
        rintro (h | ⟨n, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨_, _, _, h, -, -⟩)
        · exact h ha
        · simp [askRec] at h
        · simp [askRec] at h
        · simp [askRec] at h)
      · have h1 : (f j).2 ≤ 2 := by
          generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL
          generalize e : askRec t.1 x u = r at hL
          cases hL with
          | ask hw hp => omega
          | other h => exact (h (e ▸ ht)).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        have h2 : (f (y + 1)).2 = 3 := by
          have hL := hf y _ hy
          generalize (f y).1 = n, (f y).2 = p, (f (y + 1)).1 = n', (f (y + 1)).2 = p' at hL
          generalize e : askRec t.1 x' u' = r at hL
          cases hL with
          | ask hw hp => rfl
          | other h => exact (h (e ▸ ha)).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        omega
      · obtain ⟨v, h⟩ := hn; simp [askRec, arriveRec] at h
    · have at8 : sm t.1 answerAt ∈ by_ t.1 answerAt 8 := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
      have ha : Touches t.1 (toldRec t.1 v v') := .inl ⟨_, .head _, _, .head _, _, at8, .inl ⟨answerAt, by decide, by decide, rfl⟩⟩
      obtain ⟨y, ⟨-, -, hy, -, hle⟩ | hn⟩ := key hr' (by
        rintro (h | ⟨n, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨_, _, _, -, h, -⟩)
        · exact h ha
        · simp [toldRec] at h
        · simp [toldRec] at h
        · have := congrArg List.length h; simp [toldRec] at this)
      · have h1 : (f j).2 ≤ 2 := by
          generalize (f j).1 = n, (f j).2 = p, (f (j + 1)).1 = n', (f (j + 1)).2 = p' at hL
          generalize e : askRec t.1 x u = r at hL
          cases hL with
          | ask hw hp => omega
          | other h => exact (h (e ▸ ht)).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        have h2 : (f (y + 1)).2 = 4 := by
          have hL := hf y _ hy
          generalize (f y).1 = n, (f y).2 = p, (f (y + 1)).1 = n', (f (y + 1)).2 = p' at hL
          generalize e : toldRec t.1 v v' = r at hL
          cases hL with
          | told => rfl
          | other h => exact (h (e ▸ ha)).elim
          | _ => simp [waitRec, arriveRec, askRec, toldRec, fenceRec] at e
        omega
      · obtain ⟨v, h⟩ := hn; simp [toldRec, arriveRec] at h

end Lachesis.FA4Causal
