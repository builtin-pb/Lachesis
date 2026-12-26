import Kernels.FA4Causal.SetUp

/-! # What is read of the scheduler's answers is right

For the answer of round `m` the two barriers of the scheduler are looked at before anybody can have asked for a later answer (`Dom`): there each round has one request, by the elected lane, and the barriers' rounds are whole. A thread that read a later answer would have noted this one after the request for that was made; who asks has heard all notes of the round before.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-! ## One request a tile -/

/-- Where something is done once a tile, its place in the list says how often it was done before. -/
theorem run_once {f : Nat → Nat → List Entry} {p : Act → Bool} (h1 : ∀ t m, (f t m).countP (p ·.act) = 1) (ht : ∀ t m, ∀ x ∈ f t m, x.t = t + 1) : ∀ (n t m : Nat) {F1 F2 : List Entry} {x : Entry}, run f n t m = F1 ++ x :: F2 → p x.act = true → F1.countP (p ·.act) + t + 1 = x.t
  | 0, _, _, F1, F2, x, h, _ => by simp [run] at h
  | n + 1, t, m, F1, F2, x, h, hp => by
    rw [run] at h
    have h1' := h1 t m
    rcases List.append_eq_append_iff.1 h with ⟨as, rfl, h6⟩ | ⟨bs, h5, h6⟩
    · have := run_once h1 ht n (t + 1) _ h6 hp
      rw [List.countP_append, h1']; omega
    · cases bs with
      | nil =>
        rw [List.append_nil] at h5
        have := run_once h1 ht n (t + 1) _ (F1 := []) h6.symm hp
        rw [← h5, h1']; simp at this; omega
      | cons y bs =>
        rw [List.cons_append] at h6; cases h6
        have hx := ht t m x (by rw [h5]; simp)
        rw [h5, List.countP_append, List.countP_cons, ite_eq_left hp] at h1'
        omega

def isAsk : Act → Bool | .ask => true | _ => false

theorem count_ask {l : Nat} {W : World} {c : Nat} (hl : l = W.lead 14) (t m : Nat) : (step k q c W 14 l t m).countP (isAsk ·.act) = 1 := by
  have z {F : List Entry} (h : Each (fun x => isAsk x.act = false) F) : F.countP (isAsk ·.act) = 0 := List.countP_eq_zero.2 fun x hx => by simp [h.all x hx]
  unfold step step14
  simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, show ¬14 = 13 by decide, ↓reduceIte, List.countP_append]
  rw [z (F := run _ _ _ _) (by unfold part14 bring bringQ; each <;> rfl), z (F := only (l = 0) _) (by each; rfl), z (F := answer ..) (by unfold answer; each <;> rfl), hl]
  simp [only, isAsk]

theorem asks_before {l : Nat} {W : World} {c : Nat} (hl : l = W.lead 14) {F1 F2 : List Entry} {x : Entry} (h : prog k q c W 14 l = F1 ++ x :: F2) (hx : x.act = .ask) : F1.countP (isAsk ·.act) + 1 = x.t := by
  have hb : Each (fun x => isAsk x.act = false) (before W 14 l) := by
    unfold before start; simp only [show ¬14 = 0 by decide, show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; each <;> rfl
  have hf : Each (fun x => isAsk x.act = false) (fin k q c W 14 l) := by
    unfold fin fin14; simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; each <;> rfl
  have hn {F : List Entry} (h : Each (fun x => isAsk x.act = false) F) (hx' : x ∈ F) : False := by have := h.all x hx'; rw [hx] at this; cases this
  have h0 : (before W 14 l).countP (isAsk ·.act) = 0 := List.countP_eq_zero.2 fun x hx => by simp [hb.all x hx]
  unfold prog at h
  rcases List.append_eq_append_iff.1 h with ⟨as, rfl, h6⟩ | ⟨bs, h5, h6⟩
  · exact (hn hf (by rw [h6]; simp)).elim
  · cases bs with
    | nil => exact (hn hf (by rw [List.nil_append] at h6; rw [← h6]; simp)).elim
    | cons y bs =>
      rw [List.cons_append] at h6; cases h6
      rcases List.append_eq_append_iff.1 h5 with ⟨as, rfl, h7⟩ | ⟨cs, h7, h8⟩
      · have := run_once (p := isAsk) (count_ask (k := k) (q := q) (c := c) hl) (fun t m x hx => ?_) _ _ _ h7 (by rw [hx]; rfl)
        · rw [List.countP_append, h0]; omega
        · obtain ⟨F1, F2, e⟩ := List.append_of_mem hx
          exact ((tile_notes (by decide) t m).2 _ _ _ e).1
      · cases cs with
        | nil =>
          rw [List.nil_append] at h8
          have := run_once (p := isAsk) (F1 := []) (count_ask (k := k) (q := q) (c := c) hl) (fun t m x hx => ?_) _ _ _ h8.symm (by rw [hx]; rfl)
          · rw [List.append_nil] at h7; rw [← h7, h0]; simpa using this
          · obtain ⟨F1, F2, e⟩ := List.append_of_mem hx
            exact ((tile_notes (by decide) t m).2 _ _ _ e).1
        | cons z cs => rw [List.cons_append] at h8; cases h8; exact (hn hb (by rw [h7]; simp)).elim

theorem askOf_iff {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) : (askOf r).isSome = isAsk a := by
  cases h <;> try rfl
  case stv vs hv => obtain _ | ⟨_, _ | ⟨_, vs⟩⟩ := vs <;> simp at hv <;> rfl
theorem Quiet.no_ask {r : Rec} (h : Quiet r) : (askOf r).isSome = false := by
  cases e : askOf r with
  | none => rfl
  | some x =>
    have := asked e
    obtain ⟨-, h | ⟨st, h, hq⟩⟩ := h
    · rw [h] at this; cases this
    · rw [h] at this; cases this; exact (hq _ (.head _)).elim

theorem asks_get {x : Nat} : ∀ {rs : List Rec} {i : Nat} {r : Rec}, rs[i]? = some r → askOf r = some x → (asks rs)[(rs.take i).countP fun r => (askOf r).isSome]? = some x
  | r0 :: rs, 0, r, h, h' => by cases h; simp [asks, h']
  | r0 :: rs, i + 1, r, h, h' => by
    have ih := asks_get (rs := rs) (i := i) h h'
    unfold asks at ih ⊢
    rw [List.take_succ_cons, List.countP_cons]
    cases e : askOf r0 with
    | none => simpa [List.filterMap_cons, e] using ih
    | some y => simpa [List.filterMap_cons, e] using ih

/-! ## How many answers a thread has noted -/

theorem Did.note {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) : IsNote c r ↔ isNote a = true := by
  rw [← note_iff]
  constructor
  · rintro ⟨v, e⟩
    have hl := congrArg (fun r => (StepOut.own r).length) e
    cases h with
    | @arrive o tx v' =>
      simp only [arriveRec, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, Upd.mb.injEq, and_true, true_and] at e
      obtain ⟨h1, h2, -⟩ := e
      have h3 : sm c o ∈ mb c noted := by rw [← h1]; exact mem_mb.2 (by omega)
      have h4 : sm c noted ∈ mb c o := by rw [h1]; exact mem_mb.2 (by omega)
      rw [mem_mb] at h3 h4
      obtain rfl : o = noted := by omega
      obtain rfl : tx = 0 := by exact_mod_cast h2
      rfl
    | bar => simp [met, arriveRec] at hl
    | relinq => simp [met, arriveRec] at hl
    | dealloc => simp [met, arriveRec] at hl
    | @stv o vs hv => obtain _ | ⟨_, _ | ⟨_, vs⟩⟩ := vs <;> simp [arriveRec, List.range_succ] at hv e
    | _ => simp [arriveRec, met, allocLast, allocAgain] at e hl
  · intro e; unfold Note at e; subst e; cases h; exact ⟨_, rfl⟩

theorem Did.fresh {c w l m o : Nat} {a : Act} {n : MbCount} (h4 : Did k q c w l m a (freshRec c o n)) : a = .init o n.1 := by
  unfold freshRec at h4
  generalize hrr : (⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩ : Rec) = r at h4
  have hlen := congrArg (fun r => (StepOut.own r).length) hrr
  cases h4 <;> simp [met, allocLast, allocAgain] at hrr hlen
  case init o' cn n' hn =>
    obtain ⟨e1, rfl⟩ := hrr
    have h3 : sm c o' ∈ mb c o := by rw [e1]; exact mem_mb.2 (by omega)
    have h4 : sm c o ∈ mb c o' := by rw [← e1]; exact mem_mb.2 (by omega)
    rw [mem_mb] at h3 h4
    obtain rfl : o = o' := by omega
    rw [hn]
  case stv vs hv => obtain _ | ⟨_, _ | ⟨_, vs⟩⟩ := vs <;> simp [List.range_succ] at hv hrr

theorem Upto.round {u : Thread k} {rs : List Rec} {G : List Item} {j : Nat} (h : Upto k q rs u G j) : round_ u.1 rs j = notes (G.map (·.toEntry)) := by
  classical
  have := h.tally (fun r => decide (IsNote u.1 r)) isNote (fun r hq => by simpa using fun hn => hq.no_touch (note_touches hn)) fun y r hd => by
    have := Did.note hd; rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact this
  unfold round_ notes
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
  exact this

theorem notes_at {t : Thread k} (h : Setup k d q) {G F : List Item} {x : Item} (e : plan q runs t = G ++ x :: F) : notes (G.map (·.toEntry)) = min (x.t - 1) (world runs t.1).T :=
  notes_before (h.wp_lt t) (items_split e).1

/-! ## The barriers' plan -/

/-- A request for the answer of a round after `m`. -/
def Stray (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c m : Nat) (s : E) : Prop := ∃ (t : Thread k) (i x : Nat) (u : Val), t.1.val = c ∧ (runs t)[i]? = some (askRec c x u) ∧ H.ev s = .own t (t, i) 0 (.issue (.tryCancel x)) ∧ m < round_ c (runs t) i
/-- Not after such a request. -/
def Dom (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c m : Nat) (e : E) : Prop := ∀ s, Stray H runs c m s → s ≠ e ∧ ¬H.Before s e

def bAt : Bool → Nat | false => answered | true => noted
def bMode : Bool → Mode | false => .ring 1 [16] | true => .ring 512 []

/-- The seats of the two barriers' rounds: lane 0's arrival and the answer; each thread's note. -/
inductive Seat (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (t : Thread k) (i : Nat) (e : E) : Bool → Nat → Prop
  | pledge {v} (hw : wp t = 14) (hl : ln t = 0) (hr : (runs t)[i]? = some (arriveRec t.1 answered 16 v)) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 answered, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((16 : Nat) : Int)) (some .ret) v⟩)) : Seat H runs t i e false 0
  | signal {x u i0} (hw : wp t = 14) (hr : (runs t)[i]? = some (askRec t.1 x u)) (h0 : H.ev i0 = .own t (t, i) 0 (.issue (.tryCancel x))) (hev : H.ev e = .unit i0 (.signal (mb t.1 answered) (.mb 0 (-16)) u)) : Seat H runs t i e false 1
  | note {v} (hr : (runs t)[i]? = some (arriveRec t.1 noted 0 v)) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) v⟩)) : Seat H runs t i e true t.2.val

def clcPlan (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c m : Nat) : Plan Bool E where
  dom := Dom H runs c m
  mode := bMode
  arr b n p e := Dom H runs c m e ∧ ∃ t i, t.1.val = c ∧ round_ c (runs t) i = n ∧ Seat H runs t i e b p
  wait b n e := Dom H runs c m e ∧ ∃ t i v u, t.1.val = c ∧ Due runs t i (bAt b) n ∧ (runs t)[i]? = some (waitRec c (bAt b) n v u) ∧ H.ev e = .own t (t, i) 1 (.acc ⟨mb c (bAt b), .read (.strong .acquire .cta) (.wait (.parity (odd n))) u⟩)

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j j' k' m n c w N p : Nat} {r r' : Rec} {x : Item} {e e' a a' s : E} {y : Ev Loc} {b : Bool}
include V L

/-- A record behind something wrong has a thread's use of the scheduler's words before it. -/
theorem not_early (hN : 4 ≤ N) {G F : List Item} (h : plan q runs t = G ++ x :: F) (hx : N ≤ clock (wp t) x.toEntry) (hj : (P t).length ≤ i) (hU : Upto k q (runs t) t G (P t).length) (hT : Tells x.act → (P t).length < i ∧ ∃ r', (runs t)[(P t).length]? = some r' ∧ Is k q t x r') : ∃ i' r', i' < i ∧ (runs t)[i']? = some r' ∧ ¬Early t.1 r' := by
  have hm : x ∈ plan q runs t := by rw [h]; simp
  have hb := before_ok (W := world runs t.1) (w := wp t) (l := ln t)
  have lt0 : x.t ≠ 0 := fun h0 => by
    have := early (V.set.wp_lt t) (entry_mem hm) h0
    unfold clock at hx; rw [ite_eq_left h0] at hx
    split at hx
    · have := this.2 (by omega); omega
    · omega
  by_cases hT' : Tells x.act
  · obtain ⟨hj', r', hr', hd⟩ := hT hT'
    refine ⟨_, r', hj', hr', ?_⟩
    rcases hT' with ⟨n, e⟩ | e
    · unfold Is at hd; rw [e] at hd; cases hd; exact early_forms.2.2.2.2.2 _ _
    · have hp := entry_mem hm
      unfold prog at hp
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact (lt0 (hb.2 _ hp).1).elim
        · exact (run_no_handle (V.set.wp_lt t) hp e).elim
      · exact ((span_fin (V.set.wp_lt t)).2 _ hp).2.2 (.inr (.inr e)) |>.elim
  · have hc : clock (wp t) x.toEntry = 2 * x.t + 1 := by
      unfold clock; rw [ite_eq_right lt0]
      cases e : x.act <;> try rfl
      exact (hT' (.inl ⟨_, e⟩)).elim
    have hn := notes_at (q := q) V.set h
    have hT1 : 1 ≤ (world runs t.1).T := Nat.succ_pos _
    have : 0 < notes (G.map (·.toEntry)) := by rw [hn]; omega
    unfold notes at this
    rw [← List.countP_eq_length_filter] at this
    obtain ⟨g, hg, hgn⟩ := List.countP_pos_iff.1 this
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨i', r', hi', hr', hd⟩ := hU.done _ hg'
    obtain ⟨v, rfl⟩ := (Did.note hd).2 hgn
    exact ⟨i', _, by omega, hr', early_forms.2.2.2.1 _⟩

/-- What sets a word up is the plan's entry for that. -/
theorem fresh_rec (hC : Clean runs P Q H F' c N) (hN : 4 ≤ N) {o iz : Nat} {n : MbCount} (hc : t.1.val = c) (ho : o = answered ∨ o = noted) (hr : (runs t)[iz]? = some (freshRec c o n)) (h : H.ev e = .own t (t, iz) 0 (.acc ⟨mb c o, .fresh n⟩)) :
    ∃ (G : List Item) (x : Item) (F : List Item), plan q runs t = G ++ x :: F ∧ Upto k q (runs t) t G iz ∧ x.act = .init o n.1 := by
  subst hc
  have ho' : 2336 ≤ o ∧ o < 2368 := by rcases ho with rfl | rfl <;> decide
  have hl : sm t.1 o ∈ mb t.1 o := mem_mb.2 (by omega)
  have hT : Touches t.1 (freshRec t.1 o n) := .inl ⟨_, .head _, _, .head _, _, hl, .inl ⟨o, ho'.1, ho'.2, rfl⟩⟩
  have hy : Real (freshRec t.1 o n) (.acc ⟨mb t.1 o, .fresh n⟩) := .inl ⟨_, rfl, _, hl, by simp [sm_eq]⟩
  rcases where_ V L hC rfl hr h hy with h1 | ⟨G, x, F, h3, h4, hU, -⟩ | ⟨G, x, F, h3, h4, h5, hU, h6⟩
  · exact (h1.no_touch hT).elim
  · refine ⟨G, x, F, h3, hU, ?_⟩
    exact Did.fresh h4
  · obtain ⟨i', r', hi', hr', hE⟩ := not_early V L hN h3 h4 h5 hU h6
    rcases story_at V L hC (by omega) rfl hr h hy (fun h => h.no_touch hT) hT with ⟨-, h7⟩ | ⟨⟨hk, -, -, -, -⟩, -⟩
    · exact (hE (h7 _ _ hi'.le hr')).elim
    · rcases hk with ⟨hw, v, u, h⟩ | ⟨hw, hl0, v, h⟩ | ⟨hw, x, u, h⟩ | ⟨v, u, h⟩ | ⟨v, v', h⟩ | ⟨v, h⟩ <;> simp [freshRec, waitRec, arriveRec, askRec, toldRec] at h

def isInit (o : Nat) : Act → Bool | .init o' _ => o' == o | _ => false

/-- A word is set up once. -/
theorem fresh_one (hC : Clean runs P Q H F' c N) (hN : 4 ≤ N) {o iz iz' : Nat} {n n' : MbCount} (hc : t.1.val = c) (hc' : u.1.val = c) (ho : o = answered ∨ o = noted) (hr : (runs t)[iz]? = some (freshRec c o n)) (h : H.ev e = .own t (t, iz) 0 (.acc ⟨mb c o, .fresh n⟩))
    (hr' : (runs u)[iz']? = some (freshRec c o n')) (h' : H.ev e' = .own u (u, iz') 0 (.acc ⟨mb c o, .fresh n'⟩)) : e = e' := by
  classical
  obtain ⟨G, x, F, h1, hU, hx⟩ := fresh_rec V L hC hN hc ho hr h
  obtain ⟨G', x', F1, h1', hU', hx'⟩ := fresh_rec V L hC hN hc' ho hr' h'
  have sel {t : Thread k} {x : Item} {n : Nat} (hm : x ∈ plan q runs t) (hx : x.act = .init o n) : wp t = 0 ∧ ln t = (world runs t.1).lead 0 ∧ x.place = if o = answered then (0, 21, 1) else (0, 21, 3) := by
    have hs := (seldom (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (V.set.wp_lt t)).all _ (entry_mem hm)
    unfold Seldom at hs; rw [hx] at hs
    obtain ⟨h1, h2, -, -, h3, h4⟩ := hs
    refine ⟨h1, by rw [h1] at h2; exact h2, ?_⟩
    rcases ho with rfl | rfl
    · exact h3 rfl
    · exact h4 rfl
  obtain ⟨w1, l1, p1⟩ := sel (by rw [h1]; simp) hx
  obtain ⟨w2, l2, p2⟩ := sel (by rw [h1']; simp) hx'
  have hv : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
  obtain rfl : t = u := Prod.ext hv (Fin.ext (by
    have a : t.2.val / 32 = 0 := w1; have b : u.2.val / 32 = 0 := w2
    have c' : t.2.val % 32 = _ := l1; have d' : u.2.val % 32 = _ := l2
    rw [hv] at c'; omega))
  subst hc
  -- no entry before it sets the word up
  have none {G F : List Item} {x : Item} {n : Nat} {iz : Nat} (h1 : plan q runs t = G ++ x :: F) (hU : Upto k q (runs t) t G iz) (hx : x.act = .init o n) {i' : Nat} {n' : MbCount} (hi : i' < iz) (hr : (runs t)[i']? = some (freshRec t.1 o n')) : False := by
    have ht := hU.tally (fun r => decide (∃ n, r = freshRec t.1 o n)) (isInit o) (fun r hq => ?_) fun y r hd => ?_
    · have h0 : G.countP (fun g => isInit o g.act) = 0 := by
        refine List.countP_eq_zero.2 fun g hg hgi => ?_
        cases hga : g.act <;> rw [hga] at hgi <;> simp [isInit] at hgi
        subst hgi
        have p3 := (sel (by rw [h1]; simp [hg]) hga).2.2
        have p4 := (sel (by rw [h1]; simp) hx).2.2
        have := before_lt V.set h1 hg
        rw [← p4] at p3
        simp only [Entry.place, Prod.mk.injEq] at p3
        unfold Entry.lt at this; omega
      rw [h0] at ht
      have := List.countP_eq_zero.1 ht (freshRec t.1 o n') (List.mem_of_getElem? (i := i') (by rw [List.getElem?_take_of_lt hi]; exact hr))
      simp at this
    · obtain ⟨-, h | ⟨st, h, hq⟩⟩ := hq
      · simp only [decide_eq_false_iff_not]; rintro ⟨n, rfl⟩; cases h
      · simp only [decide_eq_false_iff_not]; rintro ⟨n, rfl⟩; cases h; exact (hq _ (.head _)).elim
    · by_cases hf : ∃ n, r = freshRec t.1 o n
      · obtain ⟨n, rfl⟩ := hf
        rw [Did.fresh hd]; simp [isInit]
      · rw [decide_eq_false hf]
        unfold Is at hd
        cases hy : y.act <;> simp only [isInit]
        rw [hy] at hd
        refine (beq_eq_false_iff_ne.2 fun e => hf ?_).symm
        subst e; cases hd; exact ⟨_, rfl⟩
  have : iz = iz' := by
    rcases Nat.lt_trichotomy iz iz' with hl | hl | hl
    · exact (none h1' hU' hx' hl hr).elim
    · exact hl
    · exact (none h1 hU hx hl hr').elim
  subst this
  rw [hr] at hr'; cases hr'
  exact (V.once h h' hr rfl).1

/-- What a thread does with the words after they are set up, with what stands before it. -/
theorem behind_at (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) (hc : t.1.val = c) (hr : (runs t)[i]? = some r) (hev : H.ev e = .own t (t, i) k' y) (hy : Real r y) (hT : Touches t.1 r) (hE : ¬Early t.1 r) : Behind runs t i r := by
  rcases story_at V L hC hN hc hr hev hy (fun h => h.no_touch hT) hT with ⟨h, -⟩ | ⟨h, h'⟩
  · exact (hE h).elim
  · exact ⟨h, h'⟩

/-- **One lane asks in a round**, up to round `m`: the elected one, in its tile. -/
theorem asked_ (hC : Clean runs P Q H F' c (2 * m + 4)) (hm : m < (world runs c).T) (hc : t.1.val = c) {xa : Nat} {ua : Val} (hr : (runs t)[i]? = some (askRec c xa ua)) (hev : H.ev e = .own t (t, i) 0 (.issue (.tryCancel xa))) (hle : round_ c (runs t) i ≤ m) :
    ln t = (world runs c).lead 14 ∧ xa = (world runs c).resp (round_ c (runs t) i) := by
  subst hc
  have hN : 4 ≤ 2 * m + 4 := by omega
  have hT : Touches t.1 (askRec t.1 xa ua) := .inr ⟨_, .head _, _, .tail _ (.head _), rfl, sm t.1 answered, mem_mb.2 (by omega), .inl ⟨answered, by decide, by decide, rfl⟩⟩
  have hy : Real (askRec t.1 xa ua) (.issue (.tryCancel xa)) := .inr ⟨_, .head _, _, .tail _ (.head _), sm t.1 answered, mem_mb.2 (by omega), by simp [sm_eq]⟩
  have hB := behind_at V L hC (by omega) rfl hr hev hy hT (early_forms.2.2.2.2.1 _ _)
  rcases where_ V L hC rfl hr hev hy with h1 | ⟨G, x, F, h3, h4, hU, -⟩ | ⟨G, x, F, h3, h4, h5, hU, h6⟩
  · exact (h1.no_touch hT).elim
  · have hx : x.act = .ask := by
      have := askOf_iff h4
      cases hx : x.act <;> rw [hx] at this <;> simp [askOf, askRec, isAsk] at this
    have hm' : x ∈ plan q runs t := by rw [h3]; simp
    have hs := (seldom (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln t) (V.set.wp_lt t)).all _ (entry_mem hm')
    unfold Seldom at hs; rw [hx] at hs
    obtain ⟨hw, hl, h1⟩ := hs
    rw [hw] at hl
    refine ⟨hl, ?_⟩
    have hsp := (items_split h3).1
    rw [hw] at hsp
    have h7 := asks_before hl hsp hx
    have h8 := hU.tally (fun r => (askOf r).isSome) isAsk (fun r h => h.no_ask) fun y r hd => askOf_iff hd
    rw [List.countP_map] at h7
    have h9 := asks_get hr (x := xa) rfl
    rw [h8] at h9
    have hR := hU.round
    rw [notes_at V.set h3] at hR
    have hans : answers runs t.1 = asks (runs t) := by
      have h32 : k.leader t.1 14 full % 32 < 32 := Nat.mod_lt _ (by decide)
      have hln : t.2.val % 32 = k.leader t.1 14 full % 32 := hl
      have hwp : t.2.val / 32 = 14 := hw
      have ht : t.2.val = 448 + k.leader t.1 14 full % 32 := by omega
      unfold answers
      rw [dite_eq_left ⟨t.1.isLt, by rw [← ht]; exact t.2.isLt⟩]
      congr 2
      exact Prod.ext rfl (Fin.ext ht.symm)
    change xa = (answers runs t.1).getD _ 0
    have h7' : G.countP (fun x => isAsk x.act) + 1 = x.t := h7
    rw [hans, hR, List.getD_eq_getElem?_getD, show min (x.t - 1) (world runs t.1).T = G.countP (fun x => isAsk x.act) by omega, h9]; rfl
  · exfalso
    have hR := hU.round
    rw [notes_at V.set h3] at hR
    have hmo := round_mono (c := t.1) (rs := runs t) h5
    have hm' : x ∈ plan q runs t := by rw [h3]; simp
    by_cases hT' : ∃ n, x.act = .told n
    · obtain ⟨n, hn⟩ := hT'
      obtain ⟨h7, h8, -, -⟩ := told_at (V.set.wp_lt t) (items_split h3).1 hn
      obtain ⟨h9, r', hr', hd⟩ := h6 (.inl ⟨n, hn⟩)
      have hc : clock (wp t) x.toEntry = 2 * x.t + 2 := by unfold clock; rw [ite_eq_right (by omega), hn]
      unfold Is at hd; rw [hn] at hd; cases hd
      exact ((hB.once _ h9 (by omega)).2 _ _ rfl).2 _ _ hr'
    · have hx0 : x.t ≠ 0 := fun h0 => by
        have := early (V.set.wp_lt t) (entry_mem hm') h0
        unfold clock at h4; rw [ite_eq_left h0] at h4
        split at h4
        · have := this.2 (by omega); omega
        · omega
      have hc : clock (wp t) x.toEntry = 2 * x.t + 1 := by
        unfold clock; rw [ite_eq_right hx0]
        cases e : x.act <;> try rfl
        exact (hT' ⟨_, e⟩).elim
      omega
end

/-! ## The plan keeps the ring's rules -/

theorem Dom.down {c m : Nat} {a e : E} (hb : H.Before a e) (h : Dom H runs c m e) : Dom H runs c m a := fun s hs =>
  ⟨fun e => (h s hs).2 (e ▸ hb), fun h' => (h s hs).2 (h'.trans hb)⟩

theorem bMode_named (b : Bool) : (bMode b).named = false := by cases b <;> rfl
theorem bAt_word (b : Bool) : bAt b = answered ∨ bAt b = noted := by cases b <;> [exact .inl rfl; exact .inr rfl]
theorem bAt_rng (b : Bool) : 2336 ≤ bAt b ∧ bAt b + 8 ≤ 2352 := by cases b <;> decide
theorem bAt_eq {b : Bool} {o : Nat} (ho : o = answered ∨ o = noted) {p : Nat} (h : bAt b ≤ p ∧ p < bAt b + 8) (h' : o ≤ p ∧ p < o + 8) : o = bAt b := by
  cases b <;> rcases ho with rfl | rfl <;> simp only [bAt, answered, noted] at * <;> omega

theorem Seat.fp {t : Thread k} {i p : Nat} {e : E} {b : Bool} (h : Seat H runs t i e b p) : H.fp e = mb t.1 (bAt b) := by
  cases h with
  | pledge _ _ _ h | note _ h => simp [Exec.fp, h, Ev.fp, bAt]
  | signal _ _ _ h => simp [Exec.fp, h, Access.signal, bAt]
theorem Seat.upd {t : Thread k} {i p : Nat} {e : E} {b : Bool} (h : Seat H runs t i e b p) (hp : p < (bMode b).slots) : Update H e ((bMode b).upd p) := by
  cases h with
  | pledge _ _ _ h => exact ⟨.thread, .cta, some .ret, _, by rw [Exec.acc?, h]; rfl, trivial⟩
  | signal _ _ _ h => exact ⟨.unit, .cluster, none, _, by rw [Exec.acc?, h]; rfl, trivial⟩
  | @note v _ h =>
    refine ⟨.thread, .cta, some .ret, v, ?_, trivial⟩
    have : (bMode true).upd t.2.val = .mb 1 ((0 : Nat) : Int) := by
      have hp : t.2.val < 512 := hp
      change (Mode.ring 512 []).upd _ = _
      simp only [Mode.upd, hp, ↓reduceIte, List.sum_nil]; split <;> rfl
    rw [this, Exec.acc?, h]; rfl
theorem Seat.obj {t : Thread k} {i p : Nat} {e : E} {b : Bool} (h : Seat H runs t i e b p) : H.obj e := by
  cases h with
  | pledge _ _ _ h | note _ h => simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj]
  | signal _ _ _ h => simp [Exec.obj, Exec.acc?, h, Access.signal, Op.obj, Upd.obj]
theorem Seat.zero {t : Thread k} {i p : Nat} {e : E} (h : Seat H runs t i e false p) (hp : p = 0) : wp t = 14 ∧ ln t = 0 ∧ ∃ v, (runs t)[i]? = some (arriveRec t.1 answered 16 v) ∧ H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 answered, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((16 : Nat) : Int)) (some .ret) v⟩) := by
  cases h with
  | pledge hw hl hr h => exact ⟨hw, hl, _, hr, h⟩
  | signal => cases hp
theorem Seat.one {t : Thread k} {i p : Nat} {e : E} (h : Seat H runs t i e false p) (hp : p = 1) : wp t = 14 ∧ ∃ x u i0, (runs t)[i]? = some (askRec t.1 x u) ∧ H.ev i0 = .own t (t, i) 0 (.issue (.tryCancel x)) ∧ H.ev e = .unit i0 (.signal (mb t.1 answered) (.mb 0 (-16)) u) := by
  cases h with
  | signal hw hr h0 h => exact ⟨hw, _, _, _, hr, h0, h⟩
  | pledge => cases hp
theorem Seat.nt {t : Thread k} {i p : Nat} {e : E} (h : Seat H runs t i e true p) : p = t.2.val ∧ ∃ v, (runs t)[i]? = some (arriveRec t.1 noted 0 v) ∧ H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) v⟩) := by
  cases h with
  | note hr h => exact ⟨rfl, _, hr, h⟩
/-- What of its thread it is, or came from. -/
theorem Seat.src {t : Thread k} {i p : Nat} {e : E} {b : Bool} (h : Seat H runs t i e b p) : ∃ (r : Rec) (e0 : E) (y : Ev Loc), (runs t)[i]? = some r ∧ H.ev e0 = .own t (t, i) 0 y ∧ Real r y ∧ Touches t.1 r ∧ ¬Early t.1 r ∧ H.tcgen05 e0 = false ∧ (e0 = e ∨ H.issueOf e = some e0) := by
  have tk {o : Nat} (h : 2336 ≤ o ∧ o < 2368) : Talk t.1 (sm t.1 o) := .inl ⟨o, h.1, h.2, rfl⟩
  have ha : sm t.1 answered ∈ mb t.1 answered := mem_mb.2 (by omega)
  have hn : sm t.1 noted ∈ mb t.1 noted := mem_mb.2 (by omega)
  cases h with
  | pledge _ _ hr h => exact ⟨_, e, _, hr, h, .inl ⟨_, rfl, _, ha, by simp [sm_eq]⟩, .inl ⟨_, .head _, _, .head _, _, ha, tk (by decide)⟩, early_forms.2.2.1 _, by simp [tcgen05, h], .inl rfl⟩
  | note hr h => exact ⟨_, e, _, hr, h, .inl ⟨_, rfl, _, hn, by simp [sm_eq]⟩, .inl ⟨_, .head _, _, .head _, _, hn, tk (by decide)⟩, early_forms.2.2.2.1 _, by simp [tcgen05, h], .inl rfl⟩
  | signal _ hr h0 h => exact ⟨_, _, _, hr, h0, .inr ⟨_, .head _, _, .tail _ (.head _), _, ha, by simp [sm_eq]⟩, .inr ⟨_, .head _, _, .tail _ (.head _), rfl, _, ha, tk (by decide)⟩, early_forms.2.2.2.2.1 _ _, by simp [tcgen05, h0, AsyncOp.tcgen05, AsyncOp.committed], .inr (by simp [issueOf, h])⟩

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j j' k' m n c w N p : Nat} {r r' : Rec} {x : Item} {e e' a a' s : E} {y : Ev Loc} {b : Bool}
include V L

omit L in
/-- A request's answer is told once. -/
theorem signal_one {i0 : E} {v : Val} {fp fp' : Fp} {up up' : Upd} {v1 v1' : Val} {x : Nat} (h0 : H.ev i0 = .own t (t, i) 0 y) (hr : (runs t)[i]? = some (askRec c x v)) (h : H.ev e = .unit i0 (.signal fp up v1)) (h' : H.ev e' = .unit i0 (.signal fp' up' v1')) : e = e' := by
  obtain ⟨t1, i1, n, j, r, y1, b0, h1, h2, h3, h4, -, -, hw, -, -, hall, -⟩ := V.of_unit h
  rw [h0] at h1; cases h1
  rw [hr] at h2; cases h2
  have hn : n = 0 := by rcases n with _ | n <;> [rfl; simp [askRec] at h3]
  subst hn
  have hj {j : Nat} {b0 : Access Loc Nat .unit} {b : Access Loc E .unit} (h4 : ((askRec c x v).unit[0]?).bind (·[j]?) = some b0) (hw : ∀ s n, b0.op = .write s n → b.op = .write s n) (hb : ∃ fp up v, b = .signal fp up v) : j = 1 := by
    obtain ⟨_, _, _, rfl⟩ := hb
    rcases j with _ | _ | j <;> simp [askRec] at h4
    · subst h4; have := hw _ _ rfl; simp [Access.signal] at this
    · rfl
  obtain ⟨j', b1, h5, -, -, h6, -, h7⟩ := hall h'
  exact (h7 ((hj h5 h6 ⟨_, _, _, rfl⟩).trans (hj h4 hw ⟨_, _, _, rfl⟩).symm)).symm

set_option maxHeartbeats 1000000 in
/-- One event sets up a word, and causes all else there. -/
theorem mbWord (hC : Clean runs P Q H F' c N) (hN : 4 ≤ N) (hc : t.1.val = c) (hT : Behind runs t i r) (hev : H.ev e = .own t (t, i) k' y) (D : E → Prop) (R : Bool → Nat → Nat → E → Prop) (W : Bool → Nat → E → Prop)
    (hR : ∀ {b n p e}, R b n p e → ∃ t i, t.1.val = c ∧ Seat H runs t i e b p) (hR' : ∀ {t i e b p}, D e → t.1.val = c → Seat H runs t i e b p → ∃ n, R b n p e)
    (hW : ∀ {b n e}, W b n e → ∃ t i v u, t.1.val = c ∧ (runs t)[i]? = some (waitRec c (bAt b) n v u) ∧ H.ev e = .own t (t, i) 1 (.acc ⟨mb c (bAt b), .read (.strong .acquire .cta) (.wait (.parity (odd n))) u⟩)) (b : Bool) :
    ∃ z, (⟨D, bMode, R, W⟩ : Plan Bool E).Word H b z ∧ ∃ (u : Thread k) (iz : Nat) (n : MbCount), u.1.val = c ∧ H.ev z = .own u (u, iz) 0 (.acc ⟨mb c (bAt b), .fresh n⟩) := by
  have hrng := bAt_rng b
  have cn : ∃ cn, (bAt b = answered ∧ cn = 1 ∨ bAt b = noted ∧ cn = 512) ∧ (bMode b).state 0 ∅ = .mbar ⟨cn, 0, cn, 0⟩ := by
    cases b
    · exact ⟨1, .inl ⟨rfl, rfl⟩, by simp [bMode, Mode.state, Mode.came, Mode.debt, Mode.brought]⟩
    · exact ⟨512, .inr ⟨rfl, rfl⟩, by simp [bMode, Mode.state, Mode.came, Mode.debt, Mode.brought]⟩
  obtain ⟨cn, hcn, hst⟩ := cn
  obtain ⟨z, uz, iz, nz, hz1, hz2, hz3, hz4, -⟩ := set_up V L hC hN hc hT hev hcn
  have in_z {l : Loc} : H.In z l ↔ l ∈ mb c (bAt b) := by simp [Exec.In, Exec.fp, hz4, Ev.fp]
  have mem0 : sm c (bAt b) ∈ mb c (bAt b) := mem_mb.2 (by omega)
  have hcov {a : E} (ho : H.Overlap a z) : ∃ p, (bAt b ≤ p ∧ p < bAt b + 8) ∧ H.In a (sm c p) := by
    obtain ⟨l, h1, h2⟩ := ho
    obtain ⟨p, rfl, h3, h4⟩ := mem_by.1 (in_z.1 h2)
    exact ⟨p, ⟨h3, h4⟩, h1⟩
  -- the event before it is reached by a path from the setting up
  have path {t : Thread k} {i j : Nat} {r : Rec} {e : E} {y : Ev Loc} (hc : t.1.val = c) (hT : Behind runs t i r) (h : H.ev e = .own t (t, i) j y) (htc : H.tcgen05 e = false) : H.BasePath z e := by
    obtain ⟨z', uz', iz', nz', hz1', hz2', hz3', hz4', b', ib, jb, u', v', hlt, hb, hp⟩ := set_up V L hC hN hc hT h hcn
    obtain rfl := fresh_one V L hC hN hz1 hz1' (bAt_word b) hz2 hz4 hz2' hz4'
    exact hp.trans (V.path hb h (.inl hlt) (by simp [tcgen05, hb, waitEv]) htc)
  have sfp {a : E} (h : H.fp a = mb c (bAt b)) : H.SameFp a z := fun l => by rw [in_z, Exec.In, h]
  have notE {t : Thread k} {i : Nat} {r r' : Rec} (h : (Early t.1 r ∧ ∀ (i' : Nat) r', i' ≤ i → (runs t)[i']? = some r' → Early t.1 r') ∨ Behind runs t i r) (hr : (runs t)[i]? = some r) (hr' : (runs t)[i]? = some r') (hE : ¬Early t.1 r') : Behind runs t i r := by
    rw [hr] at hr'; cases hr'; exact h.resolve_left fun h => hE h.1
  have pz : H.proxy z = .generic := proxy_own hz4 nofun
  have pw {b' : E} {t r k'} {a : Access Loc Empty .thread} (h : H.ev b' = .own t r k' (.acc a)) (hn : (match a.op with | .nc _ => false | _ => true) = true) : H.proxy b' = .generic := proxy_own h fun fp v e => by cases e; cases hn
  -- a reader that waits or updates there
  have reader {b' : E} (hr : H.Reads b') (ho : H.obj b' ∨ H.blocks b') (hf : H.SameFp b' z) (hi : ¬H.IsInit b') : H.Cause z b' ∧ H.obj b' := by
    have hl : H.In b' (sm c (bAt b)) := (hf _).2 (in_z.2 mem0)
    obtain ⟨t', i', r', hc', hr', hT', hE⟩ := tale V L hC (by omega) hi (.inr (ho.imp id .inl)) (p := bAt b) (by omega) hl
    cases hT' with
    | fresh _ _ h => simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    | @test o n v u hd hr2 h =>
      have hB := notE hE hr' hr2 (by rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact early_forms.2.1 _ _ _; exact early_forms.1 _ _ _])
      exact ⟨V.ha.base_cause (path hc' hB h (by simp [tcgen05, h])) pz (pw h rfl), by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj]⟩
    | @wait o n v u hd hr2 h =>
      have hB := notE hE hr' hr2 (by rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact early_forms.2.1 _ _ _; exact early_forms.1 _ _ _])
      exact ⟨V.ha.base_cause (path hc' hB h (by simp [tcgen05, h])) pz (pw h rfl), by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj]⟩
    | pledge _ _ hr2 h =>
      have hB := notE hE hr' hr2 (early_forms.2.2.1 _)
      exact ⟨V.ha.base_cause (path hc' hB h (by simp [tcgen05, h])) pz (pw h rfl), by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj]⟩
    | note hr2 h =>
      have hB := notE hE hr' hr2 (early_forms.2.2.2.1 _)
      exact ⟨V.ha.base_cause (path hc' hB h (by simp [tcgen05, h])) pz (pw h rfl), by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj]⟩
    | told _ h _ => rcases ho with ho | ho <;> simp [Exec.obj, Exec.blocks, Exec.acc?, h, Op.obj, Op.blocks] at ho
    | write _ _ _ h => simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    | signal _ hr2 h0 h =>
      have hB := notE hE hr' hr2 (early_forms.2.2.2.2.1 _ _)
      have hob : H.obj b' := by simp [Exec.obj, Exec.acc?, h, Access.signal, Op.obj, Upd.obj]
      exact ⟨.inr (.inr (.inr ⟨⟨_, _, _, _, _, hz4⟩, hob, _, by simp [issueOf, h], BasePath.reach (path hc' hB h0 (by simp [tcgen05, h0, AsyncOp.tcgen05, AsyncOp.committed]))⟩)), hob⟩
  refine ⟨z, ⟨⟨_, in_z.2 mem0⟩, by simp [Exec.Writes, Exec.acc?, hz4, Op.writes], by simp [Exec.Reads, Exec.acc?, hz4, Op.reads], ?_, ?_, fun b' _ hr ho hf hi => .inr (reader hr ho hf hi).1, ?_, ?_, ?_⟩, uz, iz, nz, hz1, hz4⟩
  · change _ = (bMode b).state 0 ∅
    rw [hst]; simp [Exec.wv, hz4, Exec.acc?, MbState.fresh, hz3]
  · intro a hD hw ho
    by_cases hi : H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz4] at h; cases h⟩
    right
    obtain ⟨p, hp, hl⟩ := hcov ho
    obtain ⟨t', i', r', hc', hr', hT', hE⟩ := tale V L hC (by omega) hi (.inl hw) (p := p) (by omega) hl
    have word {o : Nat} (hin : H.fp a = mb t'.1 o) : o ≤ p ∧ p < o + 8 := by rw [Exec.In, hin, hc'] at hl; exact mem_mb.1 hl
    cases hT' with
    | @fresh o n ho hr2 h =>
      obtain rfl := bAt_eq (ho.imp And.left And.left) hp (word (by simp [Exec.fp, h, Ev.fp]))
      subst hc'
      exact .inl (fresh_one V L hC hN rfl hz1 (bAt_word b) hr2 h hz2 hz4)
    | test _ _ h | wait _ _ h | told _ h _ => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    | pledge hw hl hr h =>
      have := bAt_eq (.inl rfl) hp (word (by simp [Exec.fp, h, Ev.fp]))
      cases b
      · obtain ⟨n, h⟩ := hR' hD hc' (.pledge hw hl hr h); exact .inr ⟨n, _, h⟩
      · cases this
    | note hr h =>
      have := bAt_eq (.inr rfl) hp (word (by simp [Exec.fp, h, Ev.fp]))
      cases b
      · cases this
      · obtain ⟨n, h⟩ := hR' hD hc' (.note hr h); exact .inr ⟨n, _, h⟩
    | write _ _ _ h =>
      rw [Exec.In, show H.fp a = by_ t'.1 answerAt 16 by simp [Exec.fp, h], mem_by] at hl
      obtain ⟨p', e, h3, -⟩ := hl
      rw [sm_eq, sm_eq] at e; cases e
      unfold answerAt at h3; omega
    | signal hw hr h0 h =>
      have := bAt_eq (.inl rfl) hp (word (by simp [Exec.fp, h, Access.signal]))
      cases b
      · obtain ⟨n, h⟩ := hR' hD hc' (.signal hw hr h0 h); exact .inr ⟨n, _, h⟩
      · cases this
  · rintro a ⟨n, p, h⟩
    obtain ⟨t', i', hc', h⟩ := hR h
    exact sfp (by rw [h.fp, hc'])
  · rintro a ⟨n, h⟩
    obtain ⟨t', i', v, u, hc', -, h⟩ := hW h
    exact sfp (by simp [Exec.fp, h, Ev.fp])
  · rintro a ⟨n, p, h⟩ b' _ hr ho hf hi
    obtain ⟨t', i', hc', h⟩ := hR h
    exact .inr ⟨h.obj, (reader hr ho hf hi).2, fun l => (sfp (by rw [h.fp, hc']) l).trans (hf l).symm⟩

/-- A wait of the words that a thread has behind it. -/
theorem prior_wait {o : Nat} {v u' : Val} (hev : H.ev e = .own t (t, i) k' y) (hlt : i' < i) (hr : (runs t)[i']? = some (waitRec c o n v u')) : ∃ q, H.ev q = .own t (t, i') 1 (.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity (odd n))) u'⟩) ∧ H.Before q e ∧ H.po q e := by
  obtain ⟨q, hq⟩ := V.back hev (i' := i') (k'' := 1) (j := 0) (.inl hlt) (z := .acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity (odd n))) u'⟩) (by simp [ownAt, hr, waitRec])
  exact ⟨q, hq, V.before_po hq hev (.inl hlt), V.po hq hev (.inl hlt)⟩

theorem seat_behind (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) (hc : t.1.val = c) (h : Seat H runs t i e b p) : ∃ r e0 y, (runs t)[i]? = some r ∧ H.ev e0 = .own t (t, i) 0 y ∧ Behind runs t i r ∧ H.tcgen05 e0 = false ∧ (e0 = e ∨ H.issueOf e = some e0) := by
  obtain ⟨r, e0, y, h1, h2, h3, h4, h5, h6, h7⟩ := h.src
  exact ⟨r, e0, y, h1, h2, behind_at V L hC hN hc h1 h2 h3 h4 h5, h6, h7⟩

/-- **The scheduler's two barriers keep the ring's rules**, as far as nobody asked for a later answer. -/
theorem clc_rules (hC : Clean runs P Q H F' c (2 * m + 4)) (hm : m < (world runs c).T) : (clcPlan H runs c m).Rules H := by
  have hN : 4 ≤ 2 * m + 4 := by omega
  have trans {e0 e x : E} (h : e0 = e ∨ H.issueOf e = some e0) (hb : H.Before x e0) : H.Before x e := by
    rcases h with rfl | h
    · exact hb
    · exact hb.trans (.single (.inl (.inr (.inl h))))
  -- a signal's round is not too late
  have low {t : Thread k} {i n : Nat} {e : E} (hD : Dom H runs c m e) (hc : t.1.val = c) (h : Seat H runs t i e false 1) : round_ c (runs t) i ≤ m := by
    subst hc
    cases h with
    | signal hw hr h0 h =>
      by_contra hlt
      exact (hD _ ⟨t, i, _, _, rfl, hr, h0, by omega⟩).2 (.single (.inl (.inr (.inl (by simp [issueOf, h])))))
  have waits {t : Thread k} {i : Nat} {r : Rec} {e0 : E} {y : Ev Loc} (hc : t.1.val = c) (hB : Behind runs t i r) (h0 : H.ev e0 = .own t (t, i) 0 y) (hw : wp t = 14) (hne : ¬∃ v u, r = waitRec t.1 noted (round_ t.1 (runs t) i) v u) (hD : Dom H runs c m e0) :
      ∃ q, (clcPlan H runs c m).wait true (round_ c (runs t) i) q ∧ H.Before q e0 := by
    subst hc
    obtain ⟨i', v, u, hlt, hr, hrd⟩ := hB.ready hw hne
    obtain ⟨q, hq, hb, -⟩ := prior_wait V L h0 hlt hr
    exact ⟨q, ⟨hD.down hb, t, i', v, u, rfl, .inl ⟨rfl, hw, hrd.symm⟩, hr, hq⟩, hb⟩
  have nw {c' o tx m : Nat} {v : Val} : ¬∃ v' u, arriveRec c' o tx v = waitRec c' noted m v' u := by rintro ⟨_, _, h⟩; simp [arriveRec, waitRec] at h
  have na {c' x m : Nat} {v : Val} : ¬∃ v' u, askRec c' x v = waitRec c' noted m v' u := by rintro ⟨_, _, h⟩; simp [askRec, waitRec] at h
  refine ⟨V.he.finite_noninitial, fun hb hD => hD.down hb, fun ⟨_, _, h⟩ => h.1, fun ⟨_, h⟩ => h.1, fun b => ?_, fun b hA => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases b
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  · obtain ⟨t, i, r, e0, y, hc, hB, h0⟩ : ∃ (t : Thread k) (i : Nat) (r : Rec) (e0 : E) (y : Ev Loc), t.1.val = c ∧ Behind runs t i r ∧ ∃ k', H.ev e0 = .own t (t, i) k' y := by
      obtain ⟨e, ⟨n, p, -, t, i, hc, -, h⟩ | ⟨n, -, t, i, v, u, hc, hd, hr, h⟩⟩ := hA
      · obtain ⟨r, e0, y, -, h0, hB, -⟩ := seat_behind V L hC (by omega) hc h
        exact ⟨t, i, r, e0, y, hc, hB, _, h0⟩
      · subst hc
        have hrng := bAt_rng b
        have hl : sm t.1 (bAt b) ∈ mb t.1 (bAt b) := mem_mb.2 (by omega)
        refine ⟨t, i, _, e, _, rfl, behind_at V L hC (by omega) rfl hr h (.inl ⟨_, rfl, _, hl, by simp [sm_eq]⟩) (.inl ⟨_, .head _, _, .head _, _, hl, .inl ⟨_, hrng.1, by omega, rfl⟩⟩) ?_, _, h⟩
        rcases bAt_word b with e | e <;> rw [e] <;> [exact early_forms.1 _ _ _; exact early_forms.2.1 _ _ _]
    obtain ⟨k', h0⟩ := h0
    exact (mbWord V L hC hN hc hB h0 _ _ _ (fun ⟨_, t, i, hc, _, h⟩ => ⟨t, i, hc, h⟩) (fun hD hc h => ⟨_, hD, _, _, hc, rfl, h⟩) (fun ⟨_, t, i, v, u, hc, _, hr, h⟩ => ⟨t, i, v, u, hc, hr, h⟩) b).imp fun z h => h.1
  · rintro b n p a ⟨-, t, i, -, -, h⟩
    cases h with
    | pledge => exact show 0 < (bMode false).slots by decide
    | signal => exact show 1 < (bMode false).slots by decide
    | note =>
      have := t.2.isLt; have := V.set.nthreads
      simp only [clcPlan, bMode, Mode.slots, List.length_nil]; omega
  · rintro b n p a a' ⟨hD, t, i, hc, hn, h⟩ ⟨hD', t', i', hc', hn', h'⟩
    obtain ⟨r, e0, y, hr, h0, hB, -⟩ := seat_behind V L hC (by omega) hc h
    obtain ⟨r', e0', y', hr', h0', hB', -⟩ := seat_behind V L hC (by omega) hc' h'
    have hv : t.1 = t'.1 := Fin.ext (hc.trans hc'.symm)
    cases h with
    | pledge hw hl hr1 h1 =>
      generalize hp : (0 : Nat) = p at h'
      cases h' with
      | signal => cases hp
      | pledge hw' hl' hr1' h1' =>
        obtain rfl : t = t' := Prod.ext hv (Fin.ext (by have a : t.2.val / 32 = 14 := hw; have b : t'.2.val / 32 = 14 := hw'; have c' : t.2.val % 32 = 0 := hl; have d' : t'.2.val % 32 = 0 := hl'; omega))
        rw [hr] at hr1; cases hr1; rw [hr'] at hr1'; cases hr1'
        have : i = i' := by
          subst hc
          rcases Nat.lt_trichotomy i i' with hl | hl | hl
          · exact ((hB'.once i hl (hn.trans hn'.symm)).1 _ _ rfl hr).elim
          · exact hl
          · exact ((hB.once i' hl (hn'.trans hn.symm)).1 _ _ rfl hr').elim
        subst this
        exact (V.once h1 h1' hr rfl).1
    | signal hw hr1 h2 h1 =>
      generalize hp : (1 : Nat) = p at h'
      cases h' with
      | pledge => cases hp
      | signal hw' hr1' h2' h1' =>
        have l1 := low (n := 0) hD hc (.signal hw hr1 h2 h1)
        have l2 := low (n := 0) hD' hc' (.signal hw' hr1' h2' h1')
        rw [hc] at hr1; rw [hc'] at hr1'
        have a1 := asked_ V L hC hm hc hr1 h2 l1
        have a2 := asked_ V L hC hm hc' hr1' h2' l2
        obtain rfl : t = t' := Prod.ext hv (Fin.ext (by have a : t.2.val / 32 = 14 := hw; have b : t'.2.val / 32 = 14 := hw'; have c' : t.2.val % 32 = _ := a1.1; have d' : t'.2.val % 32 = _ := a2.1; omega))
        rw [hr] at hr1; cases hr1; rw [hr'] at hr1'; cases hr1'
        have : i = i' := by
          subst hc
          rcases Nat.lt_trichotomy i i' with hl | hl | hl
          · exact (((hB'.once i hl (hn.trans hn'.symm)).2 _ _ rfl).1 _ _ hr).elim
          · exact hl
          · exact (((hB.once i' hl (hn'.trans hn.symm)).2 _ _ rfl).1 _ _ hr').elim
        subst this
        obtain ⟨rfl, -⟩ := V.once h2 h2' hr rfl
        exact signal_one V h2 hr h1 h1'
    | note hr1 h1 =>
      generalize hp : t.2.val = p at h'
      cases h' with
      | note hr1' h1' =>
        obtain rfl : t = t' := Prod.ext hv (Fin.ext hp)
        have : i = i' := by
          subst hc
          have n1 := (round_succ hr1).1 ⟨_, rfl⟩
          have n2 := (round_succ hr1').1 ⟨_, rfl⟩
          rcases Nat.lt_trichotomy i i' with hl | hl | hl
          · have := round_mono (c := t.1) (rs := runs t) (show i + 1 ≤ i' from hl); omega
          · exact hl
          · have := round_mono (c := t.1) (rs := runs t) (show i' + 1 ≤ i from hl); omega
        subst this
        exact (V.once h1 h1' hr1 rfl).1
  · rintro b n p j p' a ⟨hD, t, i, hc, hn, h⟩ ⟨hD', t', i', hc', hn', h'⟩
    cases h with
    | pledge hw hl hr1 h1 =>
      cases h' with
      | pledge _ _ _ h2 => rw [h1] at h2; cases h2; exact ⟨hn.symm.trans hn', rfl⟩
      | signal _ _ _ h2 => rw [h1] at h2; cases h2
    | signal hw hr1 h0 h1 =>
      cases h' with
      | pledge _ _ _ h2 => rw [h1] at h2; cases h2
      | signal _ _ h0' h2 => rw [h1] at h2; injection h2 with h2; subst h2; rw [h0] at h0'; cases h0'; exact ⟨hn.symm.trans hn', rfl⟩
    | note hr1 h1 =>
      cases h' with
      | note _ h2 => rw [h1] at h2; cases h2; exact ⟨hn.symm.trans hn', rfl⟩
  · rintro b n p a ⟨-, t, i, -, -, h⟩
    refine h.upd ?_
    cases h with
    | pledge => exact show 0 < (bMode false).slots by decide
    | signal => exact show 1 < (bMode false).slots by decide
    | note =>
      have := t.2.isLt; have := V.set.nthreads
      simp only [bMode, Mode.slots, List.length_nil]; omega
  · rintro b n q ⟨-, t, i, v, u, -, -, -, h⟩
    exact .inl ⟨bMode_named b, _, _, _, _, _, _, h⟩
  · rintro b n p a ⟨hD, t, i, hc, hn, h⟩ E1
    obtain ⟨r, e0, y, hr, h0, hB, -, hf⟩ := seat_behind V L hC (by omega) hc h
    have hD0 : Dom H runs c m e0 := by
      rcases hf with rfl | hf
      · exact hD
      · exact hD.down (.single (.inl (.inr (.inl hf))))
    -- a round's pledge or request comes after its notes, and so after the last answer
    have late (hw : wp t = 14) (hne : ¬∃ v u, r = waitRec t.1 noted (round_ t.1 (runs t) i) v u) : ∃ q, (clcPlan H runs c m).wait false (n + 1) q ∧ H.Before q a := by
      obtain ⟨q, hq, hqe⟩ := waits hc hB h0 hw hne hD0
      rw [hn] at hq
      obtain ⟨a', ⟨hDa, t2, i2, hc2, hn2, h2⟩, hb, -⟩ := E1 true (n + 1) q hq (trans hf hqe) n (by omega) t.2.val (by have := t.2.isLt; have := V.set.nthreads; simp only [clcPlan, bMode, Mode.slots, List.length_nil]; omega)
      obtain ⟨r2, e2, y2, hr2, h02, hB2, -⟩ := seat_behind V L hC (by omega) hc2 h2
      · obtain ⟨-, v2, hr2', h2'⟩ := h2.nt
        rw [hr2] at hr2'; cases hr2'
        subst hc2
        obtain ⟨i3, v, u, hlt, hr3, hrd⟩ := hB2.waited (.inr ⟨_, rfl⟩)
        rw [hn2] at hr3 hrd
        obtain ⟨q3, hq3, hb3, -⟩ := prior_wait V L h2' hlt hr3
        have hb' := (hb3.trans hb).trans (trans hf hqe)
        exact ⟨q3, ⟨hD.down hb', t2, i3, v, u, rfl, .inr ⟨rfl, by rw [hrd]⟩, hr3, hq3⟩, hb'⟩
    cases h with
    | pledge hw hl hr1 h1 => rw [hr] at hr1; cases hr1; exact late hw nw
    | signal hw hr1 _ h1 => rw [hr] at hr1; cases hr1; exact late hw na
    | note hr1 h1 =>
      rw [hr] at hr1; cases hr1
      subst hc
      obtain ⟨i3, v, u, hlt, hr3, hrd⟩ := hB.waited (.inr ⟨_, rfl⟩)
      rw [hn] at hr3 hrd
      obtain ⟨q3, hq3, hb3, -⟩ := prior_wait V L h1 hlt hr3
      obtain ⟨a', ⟨hDa, t2, i2, hc2, hn2, h2⟩, hb, -⟩ := E1 false (n + 1 + 1) q3 ⟨hD.down hb3, t, i3, v, u, rfl, .inr ⟨rfl, by rw [hrd]⟩, hr3, hq3⟩ hb3 (n + 1) (by omega) 0 (show 0 < (bMode false).slots by decide)
      obtain ⟨r2, e2, y2, hr2, h02, hB2, -, hf2⟩ := seat_behind V L hC (by omega) hc2 h2
      · obtain ⟨hw2, -, v2, hr2', h2'⟩ := h2.zero rfl
        rw [hr2] at hr2'; cases hr2'
        obtain ⟨q4, hq4, hb4⟩ := waits hc2 hB2 h2' hw2 nw hDa
        rw [hn2] at hq4
        exact ⟨q4, hq4, (hb4.trans hb).trans hb3⟩
  · rintro b n q ⟨hD, t, i, v, u, hc, hd, hr, hq⟩ -
    subst hc
    have hpos : round_ t.1 (runs t) i = n + 2 ∧ b = true ∨ round_ t.1 (runs t) i = n + 1 ∧ b = false := by
      rcases hd with ⟨h1, -, h2⟩ | ⟨h1, h2⟩ <;> cases b <;> first | (exact absurd h1 (by decide)) | skip
      · exact .inl ⟨h2.symm, rfl⟩
      · exact .inr ⟨by omega, rfl⟩
    obtain ⟨i1, r1, hlt, hr1, ⟨v1, rfl⟩, hrd⟩ := noted_before (c := t.1) (rs := runs t) (i := i) (by omega)
    obtain ⟨e1, he1⟩ := V.back hq (i' := i1) (k'' := 0) (j := 0) (.inl hlt) (z := .acc ⟨mb t.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) v1⟩) (by simp [ownAt, hr1, arriveRec])
    obtain ⟨r1', e1', y1, hr1', h01, hB1, -⟩ := seat_behind V L hC (by omega) rfl (.note hr1 he1)
    rw [hr1] at hr1'; cases hr1'
    rcases hpos with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · rcases hd with ⟨-, hw, -⟩ | ⟨h, -⟩
      swap; · cases h
      obtain ⟨i2, v2, u2, hl2, hr2, hrd2⟩ := hB1.ready hw nw
      obtain ⟨q2, hq2, hb, hpo⟩ := prior_wait V L hq (show i2 < i by omega) hr2
      have : round_ t.1 (runs t) i1 = n + 1 := by omega
      rw [this] at hr2 hrd2 hq2
      exact ⟨q2, ⟨hD.down hb, t, i2, v2, u2, rfl, .inl ⟨rfl, hw, hrd2.symm⟩, hr2, hq2⟩, hpo⟩
    · obtain ⟨i2, v2, u2, hl2, hr2, hrd2⟩ := hB1.waited (.inr ⟨_, rfl⟩)
      obtain ⟨q2, hq2, hb, hpo⟩ := prior_wait V L hq (show i2 < i by omega) hr2
      have : round_ t.1 (runs t) i1 = n := by omega
      rw [this] at hr2 hrd2 hq2
      exact ⟨q2, ⟨hD.down hb, t, i2, v2, u2, rfl, .inr ⟨rfl, by rw [hrd2]⟩, hr2, hq2⟩, hpo⟩

/-- **Before anybody asks for a later answer all have noted this one.** -/
theorem noted_first (hC : Clean runs P Q H F' c (2 * m + 4)) (hm : m < (world runs c).T) {s : E} (hs : Stray H runs c m s) {p : Nat} (hp : p < k.nthreads) : ∃ a, (clcPlan H runs c m).arr true m p a ∧ H.Before a s := by
  have R := clc_rules V L hC hm
  revert hs
  refine before_induction (P := fun s => Stray H runs c m s → ∃ a, (clcPlan H runs c m).arr true m p a ∧ H.Before a s) V.ha R.finite (fun s ih hs => ?_) s
  obtain ⟨t, i, x, u, hc, hr, h0, hlt⟩ := id hs
  subst hc
  have hl : sm t.1 answered ∈ mb t.1 answered := mem_mb.2 (by omega)
  have hB := behind_at V L hC (by omega) rfl hr h0 (.inr ⟨_, .head _, _, .tail _ (.head _), _, hl, by simp [sm_eq]⟩) (.inr ⟨_, .head _, _, .tail _ (.head _), rfl, _, hl, .inl ⟨answered, by decide, by decide, rfl⟩⟩) (early_forms.2.2.2.2.1 _ _)
  have hw : wp t = 14 := by
    rcases hB.kind with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | exact hw | simp [askRec, waitRec, toldRec, arriveRec] at h
  obtain ⟨i', v, u', hl', hr', hrd⟩ := hB.ready hw (by rintro ⟨_, _, h⟩; simp [askRec, waitRec] at h)
  obtain ⟨q0, hq, hb, -⟩ := prior_wait V L h0 hl' hr'
  by_cases hD : Dom H runs t.1 m q0
  · have W : (clcPlan H runs t.1 m).wait true (round_ t.1 (runs t) i) q0 := ⟨hD, t, i', v, u', rfl, .inl ⟨rfl, hw, hrd.symm⟩, hr', hq⟩
    obtain ⟨a, ha, hab, -⟩ := ((R.good V.ha q0).wait W).reached m hlt p (by have := V.set.nthreads; change p < 512 + 0; omega)
    exact ⟨a, ha, hab.trans hb⟩
  · unfold Dom at hD
    push Not at hD
    obtain ⟨s', hs', hne⟩ := hD
    obtain ⟨t', i2, x', u2, -, -, h0', -⟩ := id hs'
    have hne' : s' ≠ q0 := by rintro rfl; rw [hq] at h0'; cases h0'
    have hb' := hne hne'
    obtain ⟨a, ha, hab⟩ := ih s' (hb'.trans hb) (not_init_own h0') hs'
    exact ⟨a, ha, hab.trans (hb'.trans hb)⟩

omit V L in
theorem word_strong {b : Bool} {t : Thread k} (h : Seat H runs t i a b p) : (H.scope? a = some .cta ∨ H.scope? a = some .cluster) ∧ H.proxy a = .generic := by
  cases h with
  | pledge _ _ _ h | note _ h => exact ⟨.inl (by simp [scope?, acc?, h, Op.scope?]), proxy_own h (by simp)⟩
  | signal _ _ _ h => exact ⟨.inr (by simp [scope?, acc?, h, Access.signal, Op.scope?]), by simp [Exec.proxy, h, Access.signal, Op.obj, Upd.obj, Op.operand?]⟩

omit L in
/-- A seat's arrival at a word, before a wait of the block there that has it in its history. -/
theorem seat_strong {b : Bool} {q : E} {cd : Cond} {v : Val} (hc : t.1.val = c) (h : Seat H runs t i a b p) (hc' : u.1.val = c) (hq : H.ev q = .own u (u, i') j (.acc ⟨mb c (bAt b), .read (.strong .acquire .cta) (.wait cd) v⟩)) : H.MorallyStrong a q ∧ ¬H.IsRestrictedFence a := by
  obtain ⟨h1, h2⟩ := word_strong h
  have hf := h.fp; rw [hc] at hf
  refine ⟨heard_by hq (by rw [V.cta_own hq, hc']) ?_ h1 h2 hf ?_, ?_⟩
  · cases h with
    | pledge _ _ _ h | note _ h => rw [V.cta_own h, hc]
    | signal _ _ h0 h => exact V.cta_unit h h0 (by simp [Access.signal, hc]; rfl)
  · have : H.address a = (ids (Thread k) Nat Nat Loc).host.address (H.fp a) := by
      cases h with
      | pledge _ _ _ h | note _ h => simp [Exec.address, h, Exec.fp, Ev.fp]
      | signal _ _ _ h => simp [Exec.address, h, Exec.fp, Access.signal]
    rw [this, hf]; simp [Exec.address, hq, Ev.fp]
  · rintro ⟨_, _, _, _, h'⟩
    cases h with
    | pledge _ _ _ h | note _ h => rw [h'] at h; cases h
    | signal _ _ _ h => rw [h'] at h; cases h

/-- **Who asks for a later answer has heard each note of this one's round.** -/
theorem note_sync (hC : Clean runs P Q H F' c (2 * m + 4)) (hm : m < (world runs c).T) (hc : t.1.val = c) {xa : Nat} {uu : Val} (hr : (runs t)[i]? = some (askRec c xa uu)) (h0 : H.ev e = .own t (t, i) 0 (.issue (.tryCancel xa))) (hlt : m < round_ c (runs t) i) {p : Nat} (ha : (clcPlan H runs c m).arr true m p a) :
    H.BasePath a e := by
  have R := clc_rules V L hC hm
  have hN : 4 ≤ 2 * m + 4 := by omega
  subst hc
  have hl : sm t.1 answered ∈ mb t.1 answered := mem_mb.2 (by omega)
  have hB := behind_at V L hC (by omega) rfl hr h0 (.inr ⟨_, .head _, _, .tail _ (.head _), _, hl, by simp [sm_eq]⟩) (.inr ⟨_, .head _, _, .tail _ (.head _), rfl, _, hl, .inl ⟨answered, by decide, by decide, rfl⟩⟩) (early_forms.2.2.2.2.1 _ _)
  have hw : wp t = 14 := by
    rcases hB.kind with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | exact hw | simp [askRec, waitRec, toldRec, arriveRec] at h
  obtain ⟨iq, vq, uq, hlq, hrq, hrdq⟩ := hB.ready hw (by rintro ⟨_, _, h⟩; simp [askRec, waitRec] at h)
  obtain ⟨qx, hqx, hbx, -⟩ := prior_wait V L h0 hlq hrq
  -- the thread's own last note
  obtain ⟨ix, rx, hlx, hrx, ⟨vx, rfl⟩, hrdx⟩ := noted_before (c := t.1) (rs := runs t) (i := iq) (by omega)
  obtain ⟨ax, hax⟩ := V.back hqx (i' := ix) (k'' := 0) (j := 0) (.inl hlx) (z := .acc ⟨mb t.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) vx⟩) (by simp [ownAt, hrx, arriveRec])
  have sx : Seat H runs t ix ax true t.2.val := .note hrx hax
  obtain ⟨hDa, ta, ia, hca, hna, sa⟩ := id ha
  -- all that is done at the word
  obtain ⟨z, W, -⟩ := mbWord V L hC hN rfl hB h0 (fun _ => True) (fun b n p e => ∃ t' i', t'.1.val = t.1.val ∧ round_ t.1 (runs t') i' = n ∧ Seat H runs t' i' e b p) (fun b n e => ∃ t' i' v u, t'.1.val = t.1.val ∧ (runs t')[i']? = some (waitRec t.1 (bAt b) n v u) ∧ H.ev e = .own t' (t', i') 1 (.acc ⟨mb t.1 (bAt b), .read (.strong .acquire .cta) (.wait (.parity (odd n))) u⟩))
    (fun ⟨t, i, hc, _, h⟩ => ⟨t, i, hc, h⟩) (fun _ hc h => ⟨_, _, _, hc, rfl, h⟩) (fun h => h) true
  have wr {t' : Thread k} {i' p : Nat} {e : E} (h : Seat H runs t' i' e true p) : H.Writes e ∧ H.Reads e ∧ ¬H.IsInit e := by
    obtain ⟨-, v, -, h⟩ := h.nt; simp [Exec.Writes, Exec.Reads, Exec.acc?, h, Op.writes, Op.reads, Exec.IsInit]
  have fpe {t' : Thread k} {i' p : Nat} {e : E} (hc : t'.1.val = t.1.val) (h : Seat H runs t' i' e true p) : ∀ l, H.In e l ↔ l ∈ mb t.1 noted := fun l => by rw [Exec.In, h.fp, hc]; rfl
  have zfp : ∀ l, H.In z l ↔ l ∈ mb t.1 noted := fun l => ((W.arr ax ⟨_, _, t, ix, rfl, rfl, sx⟩) l).symm.trans (fpe rfl sx l)
  have zfirst {t' : Thread k} {i' p : Nat} {e : E} (hc : t'.1.val = t.1.val) (h : Seat H runs t' i' e true p) : H.co z e := by
    have hS := W.arr e ⟨_, _, t', i', hc, rfl, h⟩
    have hov : H.Overlap z e := ⟨sm t.1 noted, (zfp _).2 (mem_mb.2 (by omega)), (hS _).2 ((zfp _).2 (mem_mb.2 (by omega)))⟩
    have hne : z ≠ e := fun e' => W.fresh (e' ▸ (wr h).2.1)
    rcases W.first e trivial (wr h).2.1 (.inl h.obj) hS (wr h).2.2 with hi | hc
    · exact V.ha.wf.co_init z e hi (wr h).1 hov hne
    · exact V.ha.co_of_cause W.writes (wr h).1 hov hne hc
  -- a read of the word that takes a byte from an update takes all from it
  have whole {s r : E} {l : Loc} (hs : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) (hr : H.Reads r) (ho : H.obj r ∨ H.blocks r) (hz : H.SameFp r z) (hi : ¬H.IsInit r) (hrf : H.rf s l r) : H.ReadsFrom s r := by
    have at_ {s : E} (hs : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) : H.AtomicWith s r := by
      obtain ⟨t2, i2, p2, hc2, h2⟩ := hs
      exact W.atomic s ⟨_, _, t2, i2, hc2, rfl, h2⟩ r trivial hr ho hz hi
    refine V.ha.readsFrom hrf (at_ hs) fun v l' hv => ?_
    obtain ⟨hv1, -, hv2, hv3⟩ := V.ha.wf.rf_wf _ _ _ hv
    rcases W.cover v trivial hv1 ⟨_, hv2, (hz _).1 hv3⟩ with ⟨hi, -⟩ | rfl | ⟨_, p, t', i', hc', -, h'⟩
    · exact .inl hi
    · obtain ⟨_, _, _, hc2, h2⟩ := hs
      exact .inr (.inr (zfirst hc2 h2))
    · exact .inr (.inl (at_ ⟨t', i', p, hc', h'⟩))
  -- one update after another, each reading the one before
  have chain : ∀ e, (∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' e true p) → ∀ s, (∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) → H.co s e → Relation.TransGen (Plan.Link H) s e := by
    intro e
    refine before_induction (P := fun e => (∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' e true p) → ∀ s, (∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) → H.co s e → Relation.TransGen (Plan.Link H) s e) V.ha R.finite (fun e ih he s hs hco => ?_) e
    obtain ⟨t1, i1, p1, hc1, h1⟩ := id he
    obtain ⟨t2, i2, p2, hc2, h2⟩ := id hs
    have at_ {s : E} (hs : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) : H.AtomicWith s e := by
      obtain ⟨t2, i2, p2, hc2, h2⟩ := hs
      exact W.atomic s ⟨_, _, t2, i2, hc2, rfl, h2⟩ e trivial (wr h1).2.1 (.inl h1.obj) (W.arr e ⟨_, _, t1, i1, hc1, rfl, h1⟩) (wr h1).2.2
    have from_ {s : E} {l : Loc} (hs : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p) := whole (l := l) hs (wr h1).2.1 (.inl h1.obj) (W.arr e ⟨_, _, t1, i1, hc1, rfl, h1⟩) (wr h1).2.2
    have hin : H.In e (sm t.1 noted) := (fpe hc1 h1 _).2 (mem_mb.2 (by omega))
    have hins : H.In s (sm t.1 noted) := (fpe hc2 h2 _).2 (mem_mb.2 (by omega))
    obtain ⟨s1, hs1⟩ := V.ha.wf.rf_total e _ (wr h1).2.1 hin
    obtain ⟨hw1, -, hl1, -⟩ := V.ha.wf.rf_wf _ _ _ hs1
    obtain ⟨hc3, hno⟩ := V.ha.rmw_source hs1 (wr h1).1
    by_cases hee : s = s1
    · subst hee; exact .single ⟨from_ hs hs1, at_ hs⟩
    have hss : H.co s s1 := (V.ha.wf.co_total s s1 (wr h2).1 hw1 ⟨_, hins, hl1⟩ hee).resolve_right fun h => hno s (at_ hs) ⟨h, hco⟩
    have h3 : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s1 true p := by
      rcases W.cover s1 trivial hw1 ⟨_, hl1, (zfp _).2 (mem_mb.2 (by omega))⟩ with ⟨hi, -⟩ | rfl | ⟨_, p, t', i', hc', -, h'⟩
      · exact (V.ha.co_cycle hss (V.ha.wf.co_init _ _ hi (wr h2).1 ⟨_, hl1, hins⟩ (Ne.symm hee))).elim
      · exact (V.ha.co_cycle hss (zfirst hc2 h2)).elim
      · exact ⟨t', i', p, hc', h'⟩
    have hb1 : H.Before s1 e := .single (.inr (.inr ⟨_, hs1⟩))
    obtain ⟨t3, i3, p3, hc3', h3'⟩ := id h3
    exact .tail (ih s1 hb1 (wr h3').2.2 h3 s hs hss) ⟨from_ h3 hs1, at_ h3⟩
  have link_before {s e : E} (h : Relation.TransGen (Plan.Link H) s e) : H.Before s e := Relation.TransGen.mono (fun _ _ h => .inr (.inr h.1.1)) _ _ h
  -- what the wait read
  have hret := (show Acquire H qx (.parity (odd (round_ t.1 (runs t) i))) from ⟨_, _, _, _, _, _, hqx⟩).returns V.ha
  have hobj : (H.rv qx).obj := by
    have := hret.answers
    cases h : H.rv qx <;> rw [h] at this <;> simp [Cond.eval] at this ⊢
    all_goals first | rfl | skip
  obtain ⟨s, l, hrf, hwv⟩ := (V.ha.wf.rv_wf qx hret.reads).object_source hobj
  obtain ⟨hws, -, hls, hlq'⟩ := V.ha.wf.rf_wf _ _ _ hrf
  have hlm : l ∈ mb t.1 noted := by simpa [Exec.In, Exec.fp, hqx, Ev.fp] using hlq'
  have xs : ax = s ∨ H.co ax s := by
    refine or_iff_not_imp_left.2 fun hne => V.ha.co_of_cause_rf hrf (wr sx).1 ((fpe rfl sx l).2 hlm) hne (by rintro rfl; exact hret.readOnly (wr sx).1) ?_
    exact V.ha.base_cause (V.path hax hqx (.inl hlx) (by simp [tcgen05, hax]) (by simp [tcgen05, hqx])) (proxy_own hax (by simp)) (proxy_own hqx (by simp))
  have hS : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' s true p := by
    rcases xs with rfl | hco
    · exact ⟨t, ix, _, rfl, sx⟩
    rcases W.cover s trivial hws ⟨l, hls, (zfp _).2 hlm⟩ with ⟨hi, -⟩ | rfl | ⟨_, p, t', i', hc', -, h'⟩
    · exact (V.ha.co_cycle hco (V.ha.wf.co_init _ _ hi (wr sx).1 ⟨l, hls, (fpe rfl sx l).2 hlm⟩ (by rintro rfl; exact (wr sx).2.2 hi))).elim
    · exact (V.ha.co_cycle hco (zfirst rfl sx)).elim
    · exact ⟨t', i', p, hc', h'⟩
  obtain ⟨ts, is, ps, hcs, ss⟩ := id hS
  have hov : H.Overlap a s := ⟨l, (fpe hca sa l).2 hlm, hls⟩
  have as : a = s ∨ H.co a s := by
    by_contra hno
    push Not at hno
    have hsa : H.co s a := (V.ha.wf.co_total a s (wr sa).1 hws hov hno.1).resolve_left hno.2
    have hxa : H.co ax a := by
      rcases xs with rfl | h
      · exact hsa
      · exact V.ha.wf.co_trans _ _ _ h hsa ⟨l, (fpe rfl sx l).2 hlm, (fpe hca sa l).2 hlm⟩
    have dom {e : E} (h : ∃ t' i' p, t'.1.val = t.1.val ∧ Seat H runs t' i' e true p) (hco : H.co e a) : Dom H runs t.1 m e := hDa.down (link_before (chain a ⟨_, _, _, hca, sa⟩ e h hco))
    have aax : (clcPlan H runs t.1 m).arr true (round_ t.1 (runs t) ix) t.2.val ax := ⟨dom ⟨_, _, _, rfl, sx⟩ hxa, t, ix, rfl, rfl, sx⟩
    have ass : (clcPlan H runs t.1 m).arr true (round_ t.1 (runs ts) is) ps s := ⟨dom hS hsa, ts, is, hcs, rfl, ss⟩
    -- the thread's own note is of this round: were it of a later one, all of this round's would come before it
    have hle : round_ t.1 (runs t) ix ≤ m := by
      by_contra hgt
      obtain ⟨k', S', hh⟩ := ((R.good V.ha ax).arr aax).history
      have h1 := hh.members aax (.inl rfl)
      have h2 : m < k' := by rcases h1 with h1 | h1 <;> omega
      obtain ⟨a', ha', hle⟩ := hh.complete (j := m) (R.bounds ha) (.inl h2)
      obtain rfl := R.unique ha' ha
      rcases hle with rfl | hle
      · exact V.ha.wf.co_irrefl _ hxa
      · exact V.ha.co_cycle hle hxa
    have heq : round_ t.1 (runs t) ix = m := by omega
    obtain ⟨k', S', hh⟩ := ((R.good V.ha s).arr ass).history
    have h1 : m ≤ k' := by
      have := hh.members aax xs
      rw [heq] at this; rcases this with h | h <;> omega
    have h2 : k' ≤ m := by
      by_contra hgt
      obtain ⟨a', ha', hle⟩ := hh.complete (j := m) (R.bounds ha) (.inl (by omega))
      obtain rfl := R.unique ha' ha
      rcases hle with rfl | hle
      · exact hno.1 rfl
      · exact V.ha.co_cycle hle hsa
    have h3 := hret.answers
    rw [← hwv, hh.value, show round_ t.1 (runs t) i = m + 1 by omega] at h3
    have := Plan.EarlierGood.parity (d := bMode true) rfl h3 (by omega)
    omega
  have hq1 : H.ev qx = .own t (t, iq) 1 (.acc ⟨mb t.1 (bAt true), .read (.strong .acquire .cta) (.wait (.parity (odd (round_ t.1 (runs t) i)))) uq⟩) := hqx
  have ob : H.obj qx := by simp [Exec.obj, Exec.acc?, hqx, Op.obj, Cond.obj]
  have lk : Plan.Link H s qx := ⟨whole ⟨ts, is, _, hcs, ss⟩ hret.reads (.inl ob) (W.wait qx ⟨_, t, iq, _, _, rfl, hrq, hqx⟩) hret.ni hrf, W.atomic s ⟨_, _, ts, is, hcs, rfl, ss⟩ qx trivial hret.reads (.inl ob) (W.wait qx ⟨_, t, iq, _, _, rfl, hrq, hqx⟩) hret.ni⟩
  have hops : Relation.TransGen (Plan.Link H) a qx := by
    rcases as with rfl | h
    · exact .single lk
    · exact .tail (chain s hS a ⟨_, _, _, hca, sa⟩ h) lk
  obtain ⟨hms, hnf⟩ := seat_strong V hca sa rfl hq1
  have hrel : H.rel a := by obtain ⟨-, v, -, h⟩ := sa.nt; simp [Exec.rel, Exec.acc?, h, Op.rel]
  have hsy : H.Sync a qx := .of_obs (.inr ⟨hops, hms⟩) hrel hret.head hret.acq hms (by rintro rfl; exact hret.readOnly (wr sa).1)
  exact (hsy.base hnf (not_restrictedFence_acc hqx)).trans (V.path hqx h0 (.inl hlq) (by simp [tcgen05, hqx]) (by simp [tcgen05, h0, AsyncOp.tcgen05, AsyncOp.committed]))

/-- **What is read of the answer of round `m` is what was answered to the round's request.** -/
theorem told_source (hC : Clean runs P Q H F' c (2 * m + 4)) (hm : m < (world runs c).T) (hc : t.1.val = c) {v v' uu : Val} {o : Nat} (hr : (runs t)[i]? = some (toldRec c v v')) (hrd : round_ c (runs t) i = m) (hev : H.ev e = .own t (t, i) 0 (.acc ⟨by_ c o 8, .read .weak .ret uu⟩)) (ho : o = answerAt ∨ o = answerAt + 8)
    {l : Loc} {w : E} (hrf : H.rf w l e) : ∃ i0, H.ev w = .unit i0 ⟨by_ c answerAt 16, .write .weak ((world runs c).resp m)⟩ := by
  have R := clc_rules V L hC hm
  have hN : 4 ≤ 2 * m + 4 := by omega
  subst hc
  have hin : sm t.1 o ∈ by_ t.1 o 8 := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  have a0 : sm t.1 answerAt ∈ by_ t.1 answerAt 8 := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  have hB := behind_at V L hC (by omega) rfl hr hev (.inl ⟨_, rfl, _, hin, by simp [sm_eq]⟩) (.inl ⟨_, .head _, _, .head _, _, a0, .inl ⟨answerAt, by decide, by decide, rfl⟩⟩) (early_forms.2.2.2.2.2 _ _)
  obtain ⟨ib, vb, ub, hlb, hrb, hrdb⟩ := hB.waited (.inl ⟨_, _, rfl⟩)
  rw [hrd] at hrb hrdb
  obtain ⟨qb, hqb, hbe, -⟩ := prior_wait V L hev hlb hrb
  have tid := t.2.isLt
  -- the wait before it is not after a later request
  have hD : Dom H runs t.1 m qb := by
    intro s hs
    obtain ⟨t', i2, x', u2, -, -, h0', -⟩ := id hs
    refine ⟨(by rintro rfl; rw [hqb] at h0'; cases h0'), fun hb => ?_⟩
    obtain ⟨a, ⟨-, t2, i3, hc2, hn2, h2⟩, hab⟩ := noted_first V L hC hm hs tid
    obtain ⟨hp, v2, hr2, h2'⟩ := h2.nt
    obtain rfl : t2 = t := Prod.ext (Fin.ext hc2) (Fin.ext hp.symm)
    have : ib < i3 := by
      rcases Nat.lt_trichotomy ib i3 with hl | hl | hl
      · exact hl
      · subst hl; rw [hrb] at hr2; simp [waitRec, arriveRec] at hr2
      · have := (round_succ (c := t2.1) hr2).1 ⟨_, rfl⟩
        have := round_mono (c := t2.1) (rs := runs t2) (show i3 + 1 ≤ ib from hl); omega
    exact V.ha.time.1 _ ((V.before_po hqb h2' (.inl this)).trans (hab.trans hb))
  have Wb : (clcPlan H runs t.1 m).wait false (m + 1) qb := ⟨hD, t, ib, vb, ub, rfl, .inr ⟨rfl, by rw [hrdb]⟩, hrb, hqb⟩
  obtain ⟨g, ⟨hDg, tm, im, hcm, hnm, hg⟩, -, hS⟩ := ((R.good V.ha qb).wait Wb).reached m (by omega) 1 (show 1 < (bMode false).slots by decide)
  obtain ⟨hwm, xm, um, i0, hrm, h0m, hgm⟩ := hg.one rfl
  rw [hcm] at hrm hgm
  obtain ⟨hlm, hxm⟩ := asked_ V L hC hm hcm hrm h0m hnm.le
  rw [hnm] at hxm; subst hxm
  -- the unit's write, and its signal
  obtain ⟨wm, bm, hwm', hfm, -, hwr, -⟩ := V.units h0m hrm rfl (n := 0) (j := 0) (b0 := ⟨by_ t.1 answerAt 16, .write .weak ((world runs t.1).resp m)⟩) rfl
  obtain ⟨fpm, opm⟩ := bm
  obtain rfl := hfm; obtain rfl := hwr _ _ rfl
  have unit_sig {w g i0 : E} {t' : Thread k} {i' x x' : Nat} {fp : Fp} {u : Val} (h0 : H.ev i0 = .own t' (t', i') 0 (.issue (.tryCancel x'))) (hw : H.ev w = .unit i0 ⟨by_ t.1 answerAt 16, .write .weak x⟩) (hg : H.ev g = .unit i0 (.signal fp (.mb 0 (-16)) u)) : H.BaseCause w g ∧ H.Surfaces w g := by
    have hc : H.CompletedBy w g := ⟨by simp [Exec.obj, acc?, hw, Op.obj], .inl ⟨⟨i0, by simp [issueOf, hw], by simp [issueOf, hg]⟩, by simp [Exec.obj, acc?, hg, Access.signal, Op.obj, Upd.obj]⟩⟩
    exact ⟨hc.reach, .inr (.inr (.inr ⟨⟨i0, by simp [issueOf, hw], by simp [Exec.asyncOp, h0, AsyncOp.bulk]⟩, hc, .inr (by rintro _ _ _ _ h; rw [hg] at h; cases h)⟩))⟩
  have shl {l : Loc} {o n : Nat} (hl : l ∈ by_ t.1 o n) : H.space l = .shared ∧ H.home l = t.1.val := by
    obtain ⟨p, rfl, -⟩ := mem_by.1 hl
    obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id V.he
    exact ⟨by rw [hsp, sm_eq]; rfl, by rw [hh, sm_eq]; rfl⟩
  have fpw {w i0 : E} {x : Nat} (hw : H.ev w = .unit i0 ⟨by_ t.1 answerAt 16, .write .weak x⟩) : H.fp w = by_ t.1 answerAt 16 := by simp [Exec.fp, hw]
  have neb {o n : Nat} (hn : 0 < n) : by_ t.1 o n ≠ [] := List.ne_nil_of_mem (mem_by.2 ⟨o, rfl, le_rfl, by omega⟩)
  have lcw {w i0 : E} {t' : Thread k} {i' x n : Nat} (h0 : H.ev i0 = .own t' (t', i') 0 (.issue (.tryCancel n))) (hw : H.ev w = .unit i0 ⟨by_ t.1 answerAt 16, .write .weak x⟩) : Lc H t.1.val w ∧ H.proxy w = .async := by
    have pr : H.proxy w = .async := by
      have h1 : (by_ t.1 answerAt 16).all (H.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by rw [(shl hl).1]; rfl
      simp [Exec.proxy, hw, Op.operand?, Exec.asyncOp, h0, AsyncOp.asyncProxy, AsyncOp.bulk, Op.obj]
      exact fun l hl => by rw [(shl hl).1]; decide
    exact ⟨⟨by rw [fpw hw]; exact neb (by omega), fun l hl => by rw [Exec.In, fpw hw] at hl; exact shl hl, .inr pr⟩, pr⟩
  have pe : H.proxy e = .generic := proxy_own hev (by simp)
  have lce : Lc H t.1.val e := ⟨by rw [show H.fp e = by_ t.1 o 8 by simp [Exec.fp, hev, Ev.fp]]; exact neb (by omega), fun l hl => by rw [Exec.In, show H.fp e = by_ t.1 o 8 by simp [Exec.fp, hev, Ev.fp]] at hl; exact shl hl, .inl pe⟩
  obtain ⟨hms, hnf⟩ := seat_strong V hcm hg rfl (b := false) hqb
  have hme : H.BasePath g e := ((hS hms).2.base hnf (not_restrictedFence_acc hqb)).trans (V.path hqb hev (.inl hlb) (by simp [tcgen05, hqb]) (by simp [tcgen05, hev]))
  have me : wm ≠ e := by rintro rfl; rw [hwm'] at hev; cases hev
  have hCm : H.Cause wm e := let ⟨h1, h2⟩ := unit_sig h0m hwm' hgm; .inl (.cross me h1 h2 (.inl pe) hme)
  obtain ⟨hWw, -, hlw, hle⟩ := V.ha.wf.rf_wf _ _ _ hrf
  have hle' : l ∈ by_ t.1 o 8 := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hle
  obtain ⟨p, rfl, hp1, hp2⟩ := mem_by.1 hle'
  have hp : 2352 ≤ p ∧ p < 2368 := by rcases ho with rfl | rfl <;> unfold answerAt at * <;> omega
  have hlm' : H.In wm (sm t.1 p) := by
    rw [Exec.In, show H.fp wm = by_ t.1 answerAt 16 by simp [Exec.fp, hwm']]; exact mem_by.2 ⟨p, rfl, hp.1, hp.2⟩
  have hWm : H.Writes wm := by simp [Exec.Writes, Exec.acc?, hwm', Op.writes]
  have him : ¬H.IsInit wm := by rintro ⟨_, _, h⟩; rw [hwm'] at h; cases h
  by_cases hi : H.IsInit w
  · exact (V.ha.no_read_init hrf hi hWm hlm' him me hCm).elim
  obtain ⟨t', i', r', hc', hr', hT', hE⟩ := tale V L hC (by omega) hi (.inl hWw) (p := p) (by omega) hlw
  have low {o' : Nat} (ho' : o' = answered ∨ o' = noted) (hin : H.fp w = mb t'.1 o') : False := by
    rw [Exec.In, hin, hc'] at hlw
    have := mem_mb.1 hlw
    rcases ho' with rfl | rfl <;> simp only [answered, noted] at this <;> omega
  cases hT' with
  | fresh ho _ h => exact (low (ho.imp And.left And.left) (by simp [Exec.fp, h, Ev.fp])).elim
  | test _ _ h | wait _ _ h | told _ h _ => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hWw
  | pledge _ _ _ h => exact (low (.inl rfl) (by simp [Exec.fp, h, Ev.fp])).elim
  | note _ h => exact (low (.inr rfl) (by simp [Exec.fp, h, Ev.fp])).elim
  | signal _ _ _ h => exact (low (.inl rfl) (by simp [Exec.fp, h, Access.signal])).elim
  | @write x u i0' hw' hr2 h02 h =>
    rw [hc'] at hr2 h
    rcases Nat.lt_or_ge m (round_ t.1 (runs t') i') with hlt | hle2
    · -- a later answer: the thread had noted this one before that was asked for
      exfalso
      obtain ⟨a, ha, -⟩ := noted_first V L hC hm ⟨t', i', x, u, hc', hr2, h02, hlt⟩ tid
      have hp1 := note_sync V L hC hm hc' hr2 h02 hlt ha
      obtain ⟨-, t2, i3, hc2, hn2, h2⟩ := ha
      obtain ⟨hp, v2, hr3, h2'⟩ := h2.nt
      obtain rfl : t2 = t := Prod.ext (Fin.ext hc2) (Fin.ext hp.symm)
      have : i < i3 := by
        rcases Nat.lt_trichotomy i i3 with hl | hl | hl
        · exact hl
        · subst hl; rw [hr] at hr3; simp [toldRec, arriveRec] at hr3
        · have := (round_succ (c := t2.1) hr3).1 ⟨_, rfl⟩
          have := round_mono (c := t2.1) (rs := runs t2) (show i3 + 1 ≤ i from hl); omega
      -- the fence between the reading and the note
      have hB3 := behind_at V L hC (by omega) rfl hr3 h2' (.inl ⟨_, rfl, sm t2.1 noted, mem_mb.2 (by omega), by simp [sm_eq]⟩) (.inl ⟨_, .head _, _, .head _, sm t2.1 noted, mem_mb.2 (by omega), .inl ⟨noted, by decide, by decide, rfl⟩⟩) (early_forms.2.2.2.1 _)
      obtain ⟨i4, h5, h6, h7⟩ := hB3.fenced ⟨_, rfl⟩ i v v' this hr (by rw [hrd, hn2])
      obtain ⟨f, hf⟩ := V.back h2' (i' := i4) (k'' := 0) (j := 0) (.inl h6) (z := .fence (.proxy (.sp .shared))) (by simp [ownAt, h7, fenceRec])
      have hew := lce.cross (lcw h02 h).1 (by rintro rfl; rw [hev] at h; cases h) hf (V.cta_own hf) (V.path hev hf (.inl h5) (by simp [tcgen05, hev]) (by simp [tcgen05, hf])).reach
        (((V.path hf h2' (.inl h6) (by simp [tcgen05, hf]) (by simp [tcgen05, h2'])).trans hp1).trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, h, Op.obj], by simp [issueOf, h]⟩))
      exact V.ha.not_cause_rf hrf hew
    · obtain ⟨hl2, hx2⟩ := asked_ V L hC hm hc' hr2 h02 hle2
      subst hx2
      rcases Nat.eq_or_lt_of_le hle2 with he | hlt
      · rw [he] at h; exact ⟨i0', h⟩
      -- an older answer: the same lane had it before it asked for this one
      exfalso
      obtain rfl : t' = tm := Prod.ext (Fin.ext (hc'.trans hcm.symm)) (Fin.ext (by have a : t'.2.val / 32 = 14 := hw'; have b : tm.2.val / 32 = 14 := hwm; have c' : t'.2.val % 32 = _ := hl2; have d' : tm.2.val % 32 = _ := hlm; omega))
      have hBm : Behind runs t' im (askRec t.1 ((world runs t.1).resp m) um) := by
        obtain ⟨r1, _, _, hr1, _, hB1, -⟩ := seat_behind V L hC (by omega) hcm hg
        rw [hrm] at hr1; cases hr1; exact hB1
      obtain ⟨i1, r1, hl1, hr1, ⟨v1, rfl⟩, hrd1⟩ := noted_before (c := t.1) (rs := runs t') (i := im) (by omega)
      rw [← hcm] at hr1
      obtain ⟨e1, he1⟩ := V.back h0m (i' := i1) (k'' := 0) (j := 0) (.inl hl1) (z := .acc ⟨mb t'.1 noted, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 ((0 : Nat) : Int)) (some .ret) v1⟩) (by simp [ownAt, hr1, arriveRec])
      obtain ⟨r2, _, _, hr2', _, hB1, -⟩ := seat_behind V L hC (by omega) hcm (.note hr1 he1)
      rw [hr1] at hr2'; cases hr2'
      obtain ⟨i2, v2, u2, hl2', hr3, hrd3⟩ := hB1.waited (.inr ⟨_, rfl⟩)
      rw [hcm] at hr3 hrd3
      have hr3' : round_ t.1 (runs t') i1 + 1 = m := by rw [← hnm]; exact hrd1
      rw [hr3'] at hr3
      obtain ⟨q2, hq2, hb2, -⟩ := prior_wait V L h0m (show i2 < im by omega) hr3
      have hDq : Dom H runs t.1 m q2 := hDg.down (hb2.trans (.single (.inl (.inr (.inl (by simp [issueOf, hgm]))))))
      obtain ⟨g', ⟨-, t4, i4, hc4, hn4, hg4⟩, -, hS'⟩ := ((R.good V.ha q2).wait (show (clcPlan H runs t.1 m).wait false m q2 from ⟨hDq, t', i2, v2, u2, hcm, .inr ⟨rfl, by rw [hcm]; omega⟩, hr3, hq2⟩)).reached (round_ t.1 (runs t') i') hlt 1 (show 1 < (bMode false).slots by decide)
      obtain ⟨hw4, x4, u4, i04, hr4, h04, hg4'⟩ := hg4.one rfl
      rw [hc4] at hr4 hg4'
      obtain ⟨hl4, -⟩ := asked_ V L hC hm hc4 hr4 h04 (by omega)
      obtain rfl : t4 = t' := Prod.ext (Fin.ext (hc4.trans hc'.symm)) (Fin.ext (by have a : t4.2.val / 32 = 14 := hw4; have b : t'.2.val / 32 = 14 := hw'; have c' : t4.2.val % 32 = _ := hl4; have d' : t'.2.val % 32 = _ := hl2; omega))
      have hi4 : i4 = i' := by
        have hBw := (seat_behind V L hC (by omega) hc4 hg4)
        obtain ⟨r5, _, _, hr5, _, hB5, -⟩ := hBw
        rw [hr4] at hr5; cases hr5
        have hB6 : Behind runs t4 i' r' := by
          refine hE.resolve_left fun h => ?_
          rw [hr2] at hr'; cases hr'
          rw [← hc'] at h; exact early_forms.2.2.2.2.1 _ _ h.1
        rw [hr2] at hr'; cases hr'
        rw [← hc4] at hn4
        rcases Nat.lt_trichotomy i4 i' with hl | hl | hl
        · exact (((hB6.once i4 hl hn4).2 _ _ (by rw [hc4])).1 _ _ (by rw [hc4]; exact hr4)).elim
        · exact hl
        · exact (((hB5.once i' hl hn4.symm).2 _ _ (by rw [hc4])).1 _ _ (by rw [hc4]; exact hr2)).elim
      subst hi4
      obtain ⟨rfl, -⟩ := V.once h04 h02 hr4 rfl
      obtain ⟨hms', hnf'⟩ := seat_strong V hc4 hg4 hcm (b := false) hq2
      have h1 : H.BaseCause w wm := (((unit_sig h02 h hg4').1.path ((hS' hms').2.base hnf' (not_restrictedFence_acc hq2))).path (V.path hq2 h0m (.inl (by omega)) (by simp [tcgen05, hq2]) (by simp [tcgen05, h0m, AsyncOp.tcgen05, AsyncOp.committed]))).path (IssueEdge.base ⟨by simp [Exec.obj, acc?, hwm', Op.obj], by simp [issueOf, hwm']⟩)
      have hne : w ≠ wm := by
        rintro rfl
        rw [h] at hwm'; injection hwm' with h5; subst h5
        rw [h02] at h0m
        simp only [Event.own.injEq, Prod.mk.injEq] at h0m
        obtain ⟨-, ⟨-, h6⟩, -⟩ := h0m
        subst h6; omega
      have hc5 := (lcw h02 h).1.same (lcw h0m hwm').1 hne ((lcw h02 h).2.trans (lcw h0m hwm').2.symm) h1
      exact V.ha.no_read_overwritten hrf hWm hlm' hne.symm me hCm (V.ha.co_of_cause hWw hWm ⟨_, hlw, hlm'⟩ hne hc5)

/-- **An answer is heard rightly**, if nothing wrong counts before. -/
theorem told_right {N : Nat} (hC : Clean runs P Q H F' c N) {t : Thread k} {x : Item} {r : Rec} {rs : List Rec} {F'' : List Item} (hc : t.1.val = c) (hQ : Q t = r :: rs) (hF : F' t = x :: F'') (ho : ¬Ok k t x r) {n : Nat} (hx : x.act = .told n) (hNx : clock (wp t) x.toEntry = N) : ¬Counts runs H t (P t).length x r := by
  intro hcnt
  obtain ⟨hr0, hrun⟩ := stop_rec V L hQ
  have hp : plan q runs t = (ts t).filterMap id ++ x :: F'' := by rw [← hF]; exact (L t).path.split.1
  obtain ⟨h1, h2, h3, -⟩ := told_at (V.set.wp_lt t) (items_split hp).1 hx
  obtain ⟨m, hm⟩ : ∃ m, x.t = m + 1 := ⟨x.t - 1, by omega⟩
  have hN : N = 2 * m + 4 := by rw [← hNx]; unfold clock; rw [ite_eq_right (by omega), hx]; simp only; omega
  subst hc hN
  rw [hm, Nat.add_sub_cancel] at h3
  have hE := (L t).ends
  rw [hQ, hF] at hE
  have hd : Did k q t.1 (wp t) (ln t) x.m (.told n) r := by
    cases hE with
    | untold h o =>
      exfalso
      rcases hcnt with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1 fun st hst o ins hm => by
          obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
          · rw [h] at hst; cases hst
          · rw [h, List.mem_singleton] at hst; subst hst; exact (hq _ hm).elim
      · refine o fun st hst fp v hm hfix a hi => ?_
        obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
        · rw [h] at hst; cases hst
        · rw [h, List.mem_singleton] at hst; subst hst
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          obtain ⟨e, he⟩ := h1 j _ (by rw [h]; exact hj)
          exact V.heard he hfix hi
    | wrong hx' _ _ =>
      unfold Looks at hx'
      rw [hx] at hx'
      cases hx' with
      | plain _ h => exact h
      | bad h | met h | tcBad h | tc h => cases h
  cases hd with
  | @told _ v v' =>
    have hU := (upto V L (u := t) (j := (P t).length) le_rfl).1
    have hrd := hU.round
    have hpp := (upto V L (u := t) (j := (P t).length) le_rfl).2
    rw [List.drop_eq_nil_of_le (L t).path.split.2.le, List.filterMap_nil, List.nil_append, hF] at hpp
    rw [notes_at V.set hpp, hm] at hrd
    have hrd : round_ t.1 (runs t) (P t).length = m := by omega
    rcases hcnt with ⟨h1, -⟩ | ⟨-, h1⟩
    · refine h1 fun st hst o ins hm => ?_
      rw [List.mem_singleton.1 hst] at hm; simp at hm
    refine ho ⟨fun st hst o ins hm => ?_, ?_⟩
    · rw [List.mem_singleton.1 hst] at hm; simp at hm
    rw [hx]
    have key {j o : Nat} {u : Val} (hj : j < 2) (ho : o = answerAt + 8 * j) (hy : (([.acc ⟨by_ t.1 answerAt 8, .read .weak .ret v⟩, .acc ⟨by_ t.1 (answerAt + 8) 8, .read .weak .ret v'⟩] : List (Ev Loc))[j]?) = some (.acc ⟨by_ t.1 o 8, .read .weak .ret u⟩)) : ∃ x, u = .num x ∧ x % 2 ^ 64 = n / 2 ^ (64 * j) % 2 ^ 64 := by
      obtain ⟨e, he⟩ := h1 j _ hy
      obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id V.he
      have h9 := load_num V.ha (e := e) (fp := by_ t.1 o 8) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) (by simp [Exec.fp, he, Ev.fp]) (n / 2 ^ (64 * j)) (fun w l i hrf hl => ?_) fun l hl => by
        obtain ⟨p, rfl, -⟩ := mem_by.1 hl
        rw [show H.space (sm t.1 p) = .shared by rw [hsp, sm_eq]; rfl]; rfl
      · obtain ⟨x, hx, hxy⟩ := h9
        rw [show H.rv e = u by simp [Exec.rv, Exec.acc?, he, Op.rv?]] at hx
        rw [show (by_ t.1 o 8).length = 8 by simp [by_]] at hxy
        exact ⟨x, hx, by rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]; exact hxy⟩
      · obtain ⟨i0, hw⟩ := told_source V L hC (by omega) rfl hrun hrd he (by rcases j with _ | _ | j <;> [exact .inl ho; exact .inr ho; omega]) hrf
        obtain ⟨hi, rfl⟩ := by_at.1 hl
        refine ⟨8 * j + i, n, by simp [Exec.wv, hw, Exec.acc?, h3], ?_, ?_⟩
        · rw [show H.fp w = by_ t.1 answerAt 16 by simp [Exec.fp, hw], by_at]
          exact ⟨by omega, by rw [ho, Nat.add_assoc]⟩
        · rw [pow_add, ← Nat.div_div_eq_div_mul, show (256 : Nat) ^ (8 * j) = 2 ^ (64 * j) by rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; ring]
    intro j fp u hj
    simp only [List.getElem?_cons_zero, Option.bind_some] at hj
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Ev.acc.injEq, Access.mk.injEq, Op.read.injEq, true_and] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact key (j := 0) (by omega) rfl rfl
    · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Ev.acc.injEq, Access.mk.injEq, Op.read.injEq, true_and] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact key (j := 1) (by omega) rfl rfl
    · simp at hj
end
end Lachesis.FA4Causal
