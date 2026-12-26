import Kernels.FA4Causal.Count

/-! # The entries of a trace are in order, and each tile ends with its note -/

namespace Lachesis.FA4Causal
open Front

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l : Nat}

/-- A place in a trace: the tile, its part, the number. -/
abbrev Place := Nat × Nat × Nat
def Place.le (a b : Place) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)
abbrev Entry.place (x : Entry) : Place := (x.t, x.j, x.s)
abbrev Entry.next (x : Entry) : Place := (x.t, x.j, x.s + 1)

theorem Place.le.trans {a b c : Place} (h : a.le b) (h' : b.le c) : a.le c := by unfold Place.le at *; omega
theorem lt_iff {x y : Entry} : x.lt y ↔ x.next.le y.place := by unfold Entry.lt Place.le; simp only; omega

/-- That a thread notes an answer; that it reads one. -/
def Note (a : Act) : Prop := a = .arrive noted 0
def Told_ (a : Act) : Prop := ∃ r, a = .told r

/-- `F` runs from place `a` to place `b`, and holds neither note nor answer nor handle. -/
def Span (a b : Place) (F : List Entry) : Prop := F.Pairwise Entry.lt ∧ ∀ x ∈ F, a.le x.place ∧ x.next.le b ∧ ¬(Note x.act ∨ Told_ x.act ∨ x.act = .handle)

theorem Span.nil {a b : Place} : Span a b [] := ⟨.nil, by simp⟩
theorem Span.append {a b b' c : Place} {F G : List Entry} (h : Span a b F) (hb : b.le b') (h' : Span b' c G) (hab : a.le b') (hbc : b'.le c) : Span a c (F ++ G) :=
  ⟨List.pairwise_append.2 ⟨h.1, h'.1, fun x hx y hy => lt_iff.2 (((h.2 x hx).2.1.trans hb).trans (h'.2 y hy).1)⟩, fun x hx => (List.mem_append.1 hx).elim
    (fun hx => let ⟨h1, h2, h3⟩ := h.2 x hx; ⟨h1, (h2.trans hb).trans hbc, h3⟩) fun hx => let ⟨h1, h2, h3⟩ := h'.2 x hx; ⟨hab.trans h1, h2, h3⟩⟩
theorem Span.cons {a c : Place} {x : Entry} {F : List Entry} (h1 : a.le x.place) (hn : ¬(Note x.act ∨ Told_ x.act ∨ x.act = .handle)) (h : Span x.next c F) (h2 : x.next.le c) : Span a c (x :: F) := by
  refine ⟨List.pairwise_cons.2 ⟨fun y hy => lt_iff.2 (h.2 y hy).1, h.1⟩, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨h1, h2, hn⟩
  · obtain ⟨h3, h4, h5⟩ := h.2 y hy
    refine ⟨(h1.trans ?_).trans h3, h4, h5⟩
    unfold Place.le; simp
theorem Span.wide {a b a' b' : Place} {F : List Entry} (h : Span a b F) (ha : a'.le a) (hb : b.le b') : Span a' b' F := ⟨h.1, fun x hx => let ⟨h1, h2, h3⟩ := h.2 x hx; ⟨ha.trans h1, h2.trans hb, h3⟩⟩
theorem Span.only {a b : Place} {p : Prop} [Decidable p] {F : List Entry} (h : Span a b F) : Span a b (only p F) := by unfold FA4Causal.only; split <;> [exact h; exact .nil]
/-- Two stretches, the second from the place of its first entry. -/
theorem Span.app {a c : Place} {y : Entry} {F G : List Entry} (h : Span a y.place F) (h' : Span y.place c (y :: G)) (h1 : a.le y.place) (h2 : y.place.le c) : Span a c (F ++ y :: G) :=
  h.append (by unfold Place.le; simp) h' h1 h2
theorem Span.appLast {a c : Place} {y : Entry} {F G : List Entry} {p : Prop} [Decidable p] (h : Span a y.place F) (h' : Span y.place c (FA4Causal.only p (y :: G))) (h1 : a.le y.place) (h2 : y.place.le c) : Span a c (F ++ FA4Causal.only p (y :: G)) :=
  h.append (by unfold Place.le; simp) h' h1 h2

/-- Places compared. -/
macro "pl" : tactic => `(tactic| (unfold Place.le; dsimp only [Entry.place, Entry.next]; omega))
/-- An action that is no note. -/
macro "nn" : tactic => `(tactic| (unfold Note Told_; simp [noted, answered, ready, tail_, heeded, sent, laid, qFull, kFull] <;> omega))
macro "span" : tactic => `(tactic| ((try simp only [List.append_assoc, List.cons_append, List.nil_append]); repeat' first | exact Span.nil | refine Span.cons (by pl) (by nn) ?_ (by pl) | refine Span.app ?_ ?_ (by pl) (by pl) | refine Span.appLast ?_ ?_ (by pl) (by pl) | refine Span.only ?_))

theorem Span.run {f : Nat → Nat → List Entry} {t : Nat} (h : ∀ j m, Span (t, j, 0) (t, j + 1, 0) (f j m)) : ∀ n j m, Span (t, j, 0) (t, j + n, 0) (FA4Causal.run f n j m)
  | 0, _, _ => .nil
  | n + 1, j, m => .append (b := (t, j + 1, 0)) (b' := (t, j + 1, 0)) (h j m) (by pl) ((Span.run h n (j + 1) (m + mets (f j m))).wide (a' := (t, j + 1, 0)) (b' := (t, j + (n + 1), 0)) (by pl) (by pl)) (by pl) (by pl)

theorem span_bring (t j s i : Nat) (y : Input) (row : Int) (h b p0 p1 p2 : Nat) : Span (t + 1, j, s) (t + 1, j, s + 8) (bring W w l t j s i y row h b p0 p1 p2) := by
  unfold bring; span
theorem span_bringQ (t s u : Nat) (row : Int) (h b p0 p1 p2 : Nat) : Span (t + 1, 0, s) (t + 1, 0, s + 8) (bringQ W w l t s u row h b p0 p1 p2) := by
  unfold bringQ; span

theorem span_part14 (t j : Nat) : Span (t + 1, j, 0) (t + 1, j + 1, 0) (part14 k q c W w l t j) := by
  unfold part14; dsimp only
  split
  · rename_i h; subst h
    refine .append (b := (t + 1, 0, 28)) (b' := (t + 1, 0, 30)) (.append (b := (t + 1, 0, 18)) (b' := (t + 1, 0, 20)) (.append (b' := (t + 1, 0, 10)) (span_bring ..) ?_ (span_bringQ ..) ?_ ?_) ?_ (span_bringQ ..) ?_ ?_) ?_ ((span_bring ..).wide (b' := (t + 1, 0 + 1, 0)) (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) ?_) ?_ ?_ <;> pl
  · refine .append (b' := (t + 1, j, 30)) (span_bring ..) ?_ ((span_bring ..).wide (b' := (t + 1, j + 1, 0)) (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) ?_) ?_ ?_ <;> pl

/-- A tile's entries: in order, and at the end the answer is waited for, read and noted. -/
def TileOk (W : World) (t : Nat) (F : List Entry) : Prop := ∃ G j s, F = G ++ answer W t j s ∧ Span (t + 1, 0, 0) (t + 1, j, s) G

theorem TileOk.of {t j s : Nat} {F : List Entry} (h : Span (t + 1, 0, 0) (t + 1, j, s) F) : TileOk W t (F ++ answer W t j s) := ⟨F, j, s, rfl, h⟩

theorem ends15 (t m : Nat) : TileOk W t (step15 W t m) := by
  have := TileOk.of (W := W) (t := t) (j := 0) (s := 0) (F := []) .nil
  exact this
theorem ends13 (t m : Nat) : TileOk W t (step13 k q c W t m) := by
  unfold step13; dsimp only; refine .of ?_; span
theorem ends14 (t m : Nat) : TileOk W t (step14 k q c W w l t m) := by
  unfold step14; dsimp only
  simp only [List.append_assoc]
  have h1 := Span.run (fun j _ => span_part14 (k := k) (q := q) (c := c) (W := W) (w := w) (l := l) t j) (W.n k q c t) 0 m
  rw [Nat.zero_add] at h1
  have h2 : Span (t + 1, W.n k q c t, 0) (t + 1, W.n k q c t, 4) ([⟨t + 1, W.n k q c t, 0, .wait noted (odd t)⟩] ++ (only (l = 0) [⟨t + 1, W.n k q c t, 1, .arrive answered 16⟩] ++ ([⟨t + 1, W.n k q c t, 2, .elect 652⟩] ++ only (l = W.lead w) [⟨t + 1, W.n k q c t, 3, .ask⟩]))) := by span
  have := TileOk.of (W := W) (h1.append (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) h2 (by pl) (by pl))
  simpa only [List.append_assoc] using this

/-- Entries numbered one after another. -/
theorem span_range {t j s : Nat} {f : Nat → Act} (hn : ∀ i, ¬(Note (f i) ∨ Told_ (f i) ∨ f i = .handle)) : ∀ n, Span (t, j, s) (t, j, s + n) ((List.range n).map fun i => ⟨t, j, s + i, f i⟩)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    refine .append (b' := (t, j, s + n)) (span_range hn n) (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) (.cons ?_ (hn n) .nil ?_) ?_ ?_ <;> pl
theorem span_eight (t j s u st : Nat) : Span (t + 1, j, s) (t + 1, j, s + 8) (eight W w l t j s u st) := .only (span_range (fun _ => by nn) 8)
theorem span_six (t j s u st x y : Nat) (acc : Bool) : Span (t + 1, j, s) (t + 1, j, s + (y - x)) (six W w l t j s u st x y acc) := .only (span_range (fun _ => by nn) _)
theorem span_done (t j s p o : Nat) : Span (t + 1, j, s) (t + 1, j, s + 2) (done_ W w l t j s p o) := by unfold done_; span
/-- Stretches of a tile's part, end to end. -/
theorem Span.join {t j s s' s'' e : Nat} {F G : List Entry} (h : Span (t, j, s) (t, j, s') F) (h' : Span (t, j, s'') (t, j, e) G) (h1 : s ≤ s'') (h2 : s' ≤ s'') (h3 : s'' ≤ e) : Span (t, j, s) (t, j, e) (F ++ G) :=
  h.append (by pl) h' (by pl) (by pl)

theorem span_weigh (t j s u st g : Nat) (acc : Bool) (p0 p1 p2 p3 : Nat) (v : Bool) : Span (t + 1, j, s) (t + 1, j, s + 16) (weigh W w l t j s u st g acc p0 p1 p2 p3 v) := by
  unfold weigh
  refine (Span.join (s'' := s + 14) (Span.join (e := s + 14) (s' := s + 12) (s'' := s + 12) (Span.join (s'' := s + 6) (s' := s + 6) ?_ (span_six ..) ?_ ?_ ?_) (Span.wide (a := (t + 1, j, s + 12)) (b := (t + 1, j, s + 14)) (by span) (by pl) (by pl)) ?_ ?_ ?_) (span_six ..) ?_ ?_ ?_)
  case refine_1 => cases v <;> span
  all_goals omega

theorem span_part12 (t j : Nat) : Span (t + 1, j, 0) (t + 1, j + 1, 0) (part12 k q c W w l t j) := by
  unfold part12; dsimp only
  split
  · rename_i h; subst h
    refine Span.wide (a := (t + 1, 0, 0)) (b := (t + 1, 0, 44)) ?_ (by pl) (by pl)
    simp only [List.append_assoc]
    refine .join (s' := 7) (s'' := 10) (by span) (.join (s'' := 20) (span_eight ..) (.join (s'' := 22) (span_done ..) (.join (s' := 26) (s'' := 30) (by span) (.join (s'' := 40) (span_eight ..) (.join (s'' := 42) (span_done ..) (span_done ..) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_ <;> omega
  · refine Span.wide (a := (t + 1, j, 0)) (b := (t + 1, j, 68)) ?_ (by pl) (by pl)
    simp only [List.append_assoc]
    refine .join (s' := 2) (s'' := 2) (by span) (.join (s'' := 20) (span_weigh ..) (.join (s' := 24) (s'' := 24) (by span) (.join (s'' := 32) (span_eight ..) (.join (s'' := 34) (span_done ..) (.join (s'' := 52) (span_weigh ..) (.join (s'' := 54) (span_done ..)
      (.join (s' := 55) (s'' := 55) (by span) (.join (s'' := 64) (span_eight ..) (.join (s'' := 66) (span_done ..) (span_done ..) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_ <;> omega
theorem ends12 (t m : Nat) : TileOk W t (step12 k q c W w l t m) := by
  unfold step12; dsimp only
  simp only [List.append_assoc]
  have h1 := Span.run (fun j _ => span_part12 (k := k) (q := q) (c := c) (W := W) (w := w) (l := l) t j) (W.n k q c t) 0 m
  rw [Nat.zero_add] at h1
  generalize W.n k q c t = n at h1 ⊢
  simp only [← List.append_assoc]
  refine .of (s := 48) ?_
  simp only [List.append_assoc]
  refine h1.append (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) (.join (s'' := 2) (span_done ..) (.join (s'' := 4) (span_done ..) (.join (s' := 6) (s'' := 6) (by span) (.join (s'' := 24) (span_weigh ..) (.join (s'' := 26) (span_done ..) (.join (s'' := 44) (span_weigh ..) (.join (s'' := 46) (span_done ..) (span_done ..) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) (by pl) (by pl) <;> omega

theorem span_soft (hw : w < 8) (t j g v : Nat) (p : Nat → Nat) : Span (t + 1, j, 1) (t + 1, j, 24) (soft W w l t j g v p) := by
  unfold soft; dsimp only
  split <;> span
theorem span_part0 (hw : w < 8) (t j : Nat) : Span (t + 1, j, 0) (t + 1, j + 1, 0) (part0 k q c W w l t j) := by
  unfold part0; dsimp only
  split
  · rename_i h; subst h
    exact .cons (by pl) (by nn) ((span_soft hw ..).wide (by pl) (by pl)) (by pl)
  · exact (span_soft hw ..).wide (by pl) (by pl)
theorem ends0 (hw : w < 8) (t m : Nat) : TileOk W t (step0 k q c W w l t m) := by
  unfold step0; dsimp only
  have h1 := Span.run (fun j _ => span_part0 (k := k) (q := q) (c := c) (W := W) (l := l) hw t j) (W.n k q c t) 0 m
  rw [Nat.zero_add] at h1
  refine .of (s := 3) (h1.append (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) ?_ (by pl) (by pl)); span

theorem span_again (t j s a : Nat) (p : List (Nat × Nat)) : Span (t + 1, j, s) (t + 1, j, s + 2 * p.length) (again t j s a p) := by
  unfold again
  have key : ∀ (p : List (Nat × Nat)) (n : Nat), Span (t + 1, j, s + 2 * n) (t + 1, j, s + 2 * (n + p.length)) ((p.zipIdx n).flatMap fun ((p0, p1), i) => [⟨t + 1, j, s + 2 * i, .tcld p0 (a + 16 * i) 16⟩, ⟨t + 1, j, s + 2 * i + 1, .tcst p1 (a + 16 * i) 16⟩]) := by
    intro p
    induction p with
    | nil => intro n; exact .nil
    | cons x p ih =>
      intro n
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
      refine .join (s' := s + 2 * (n + 1)) (s'' := s + 2 * (n + 1)) (by span) ((ih (n + 1)).wide (by pl) (by pl)) ?_ ?_ ?_ <;> omega
  simpa using key p 0
theorem span_scale (t j u m p0 p1 p2 p3 : Nat) (hu : u < 2) (p : List (Nat × Nat)) (hp : p.length ≤ 10) : Span (t + 1, j, 50 * u) (t + 1, j, 50 * u + 29) (scale_ W w t j u m p0 p1 p2 p3 p) := by
  unfold scale_; dsimp only
  split
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine .cons (by pl) (by nn) (.cons (by pl) (by nn) (.cons (by pl) (by nn) (.cons (by pl) (by nn) (.cons (by pl) (by nn) (.join (s'' := 50 * u + 25) (span_again ..) (by span) ?_ ?_ ?_) ?_) ?_) ?_) ?_) ?_
    all_goals first | pl | omega | (dsimp only; omega)
  · span
theorem span_part8 (t j m : Nat) : Span (t + 1, j, 0) (t + 1, j + 1, 0) (part8 W w t j m) := by
  unfold part8; dsimp only
  split
  · rename_i h; subst h; exact Span.wide (a := (t + 1, 0, 0)) (b := (t + 1, 0, 4)) (by span) (by pl) (by pl)
  · exact Span.wide (a := (t + 1, j, 0)) (b := (t + 1, j, 79)) (.join (s'' := 50) (span_scale (u := 0) (hu := by decide) (hp := by decide) ..) (span_scale (u := 1) (hu := by decide) (hp := by decide) ..) (by omega) (by omega) (by omega)) (by pl) (by pl)
theorem span_lay (t n u p0 p1 : Nat) (hu : u < 2) (p : List Nat) (hp : p.length ≤ 11) : Span (t + 1, n, 50 * u) (t + 1, n, 50 * u + 45) (layOut w t n u p0 p1 p) := by
  unfold layOut; dsimp only
  have key : ∀ (p : List Nat) (n' : Nat), Span (t + 1, n, 50 * u + 7 + 3 * n') (t + 1, n, 50 * u + 7 + 3 * (n' + p.length)) ((p.zipIdx n').flatMap fun (p, i) => [⟨t + 1, n, 50 * u + 7 + 3 * i, .tcld p (256 + 128 * u + 16 * i) 16⟩, ⟨t + 1, n, 50 * u + 8 + 3 * i, .stv fun l => pieceAt u (rowOf w l) (2 * i)⟩, ⟨t + 1, n, 50 * u + 9 + 3 * i, .stv fun l => pieceAt u (rowOf w l) (2 * i + 1)⟩]) := by
    intro p
    induction p with
    | nil => intro n; exact .nil
    | cons x p ih =>
      intro n'
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
      refine .join (s' := 50 * u + 7 + 3 * (n' + 1)) (s'' := 50 * u + 7 + 3 * (n' + 1)) (by span) ((ih (n' + 1)).wide (by pl) (by pl)) ?_ ?_ ?_ <;> omega
  simp only [List.append_assoc]
  refine .join (s' := 50 * u + 7) (s'' := 50 * u + 7) (by span) (.join (s'' := 50 * u + 40) ((key p 0).wide (by pl) (by pl)) (by span) ?_ (le_refl _) ?_) ?_ ?_ ?_ <;> omega
theorem ends8 (t m : Nat) : TileOk W t (step8 k q c W w l t m) := by
  unfold step8; dsimp only
  have h1 := Span.run (fun j m => span_part8 (W := W) (w := w) t j m) (W.n k q c t) 0 m
  rw [Nat.zero_add] at h1
  generalize W.n k q c t = n at h1 ⊢
  refine .of (s := 102) ?_
  simp only [List.append_assoc]
  refine h1.append (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) (.join (s'' := 50) (span_lay (u := 0) (hu := by decide) (hp := by decide) ..) (.join (s'' := 100) (span_lay (u := 1) (hu := by decide) (hp := by decide) ..) (by span) ?_ ?_ ?_) ?_ ?_ ?_) (by pl) (by pl) <;> omega

theorem tile_ok (hw : w < 16) (t m : Nat) : TileOk W t (step k q c W w l t m) := by
  unfold step
  split_ifs
  exacts [ends0 ‹_› t m, ends8 .., ends12 .., ends13 .., ends14 .., ends15 ..]

theorem span_start : Span (0, 0, 0) (0, 24, 0) (start W w l) := by
  unfold start
  by_cases h : w = 0
  · subst h
    simp only [↓reduceIte, inits, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, Nat.not_succ_le_zero, List.append_nil]
    span
  · simp only [h, ↓reduceIte, List.append_nil]
    split <;> span
/-- What comes before the tiles: in order; the handle is read by warp 12 alone, in one place. -/
theorem before_ok : (before W w l).Pairwise Entry.lt ∧ ∀ x ∈ before W w l, x.t = 0 ∧ x.j ≤ 30 ∧ ¬Note x.act ∧ ¬Told_ x.act ∧ (x.act = .handle → w = 12 ∧ x.j = 30 ∧ x.s = 2) := by
  have key {F : List Entry} (h : Span (0, 30, 0) (0, 31, 0) F) : (start W w l ++ F).Pairwise Entry.lt ∧ ∀ x ∈ start W w l ++ F, x.t = 0 ∧ x.j ≤ 30 ∧ ¬Note x.act ∧ ¬Told_ x.act ∧ (x.act = .handle → w = 12 ∧ x.j = 30 ∧ x.s = 2) := by
    have h' : Span (0, 0, 0) (0, 31, 0) (start W w l ++ F) := .append (b' := (0, 30, 0)) span_start (by pl) h (by pl) (by pl)
    refine ⟨h'.1, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h'.2 x hx
    unfold Place.le at h1 h2; dsimp only [Entry.place, Entry.next] at h1 h2
    exact ⟨by omega, by omega, fun h => h3 (.inl h), fun h => h3 (.inr (.inl h)), fun h => (h3 (.inr (.inr h))).elim⟩
  unfold before
  split_ifs with h1 h2 h3
  · exact key (by unfold start0; span)
  · exact key (by unfold start8; span)
  · have h' : Span (0, 0, 0) (0, 30, 2) (start W w l ++ [⟨0, 30, 0, .alloc 746⟩, ⟨0, 30, 1, .bar 747 2 416 true⟩]) := .append (b' := (0, 30, 0)) span_start (by pl) (by span) (by pl) (by pl)
    have e : start W w l ++ start12 = (start W w l ++ [⟨0, 30, 0, .alloc 746⟩, ⟨0, 30, 1, .bar 747 2 416 true⟩]) ++ [⟨0, 30, 2, .handle⟩, ⟨0, 30, 3, .shfl 753 (fun _ => descK (qAt 1)) 0⟩] := by rw [List.append_assoc]; rfl
    rw [e]
    refine ⟨List.pairwise_append.2 ⟨h'.1, by simp [Entry.lt], fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have := (h'.2 x hx).2.1
      unfold Place.le at this; dsimp only [Entry.next] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> (unfold Entry.lt; dsimp only; omega)
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h1, h2, h3⟩ := h'.2 x hx
        unfold Place.le at h1 h2; dsimp only [Entry.place, Entry.next] at h1 h2
        exact ⟨by omega, by omega, fun h => h3 (.inl h), fun h => h3 (.inr (.inl h)), fun h => (h3 (.inr (.inr h))).elim⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> refine ⟨rfl, by decide, nofun, nofun, ?_⟩
        · exact fun _ => ⟨h3, rfl, rfl⟩
        · nofun
  · exact key .nil
theorem span_fin (hw : w < 16) : Span (W.T + 1, 0, 0) (W.T + 2, 0, 0) (fin k q c W w l) := by
  unfold fin
  split_ifs
  · unfold fin0; span
  · unfold fin8; span
  · unfold fin12; span
  · unfold fin14; dsimp only; span
  · exact .nil

/-! ## The whole -/

/-- The tiles of a trace, one after another. -/
theorem span_tiles (hw : w < 16) : ∀ n t m, (run (step k q c W w l) n t m).Pairwise Entry.lt ∧ ∀ x ∈ run (step k q c W w l) n t m, t + 1 ≤ x.t ∧ x.t ≤ t + n
  | 0, _, _ => ⟨.nil, by simp [run]⟩
  | n + 1, t, m => by
    obtain ⟨G, j, s, e, hG⟩ := tile_ok (k := k) (q := q) (c := c) (W := W) (l := l) hw t m
    obtain ⟨h1, h2⟩ := span_tiles hw n (t + 1) (m + mets (step k q c W w l t m))
    have h3 : ∀ x ∈ step k q c W w l t m, x.t = t + 1 := by
      intro x hx
      rw [e] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨a, b, -⟩ := hG.2 x hx
        unfold Place.le at a b; dsimp only [Entry.place, Entry.next] at a b; omega
      · simp only [answer, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have h4 : (step k q c W w l t m).Pairwise Entry.lt := by
      rw [e]
      refine List.pairwise_append.2 ⟨hG.1, by unfold answer; simp [Entry.lt], fun x hx y hy => ?_⟩
      have h1 := (hG.2 x hx).2.1
      unfold Place.le at h1; dsimp only [Entry.next] at h1
      simp only [answer, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> (unfold Entry.lt; dsimp only; omega)
    unfold run
    refine ⟨List.pairwise_append.2 ⟨h4, h1, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have := h3 x hx; have := (h2 y hy).1; exact .inl (by omega)
    · rcases List.mem_append.1 hx with hx | hx
      · have := h3 x hx; omega
      · have := h2 x hx; omega

/-- **The entries of a trace are in order.** -/
theorem asc (hw : w < 16) : (prog k q c W w l).Pairwise Entry.lt := by
  obtain ⟨h1, h2⟩ := span_tiles (k := k) (q := q) (c := c) (W := W) (l := l) hw W.T 0 (mets (before W w l))
  have h3 := before_ok (W := W) (w := w) (l := l)
  have h4 := span_fin (k := k) (q := q) (c := c) (W := W) (l := l) hw
  have h5 : ∀ x ∈ before W w l, x.t = 0 := fun x hx => (h3.2 x hx).1
  have h6 : ∀ x ∈ fin k q c W w l, x.t = W.T + 1 := fun x hx => by
    obtain ⟨a, b, -⟩ := h4.2 x hx; unfold Place.le at a b; dsimp only [Entry.place, Entry.next] at a b; omega
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨h3.1, h1, fun x hx y hy => ?_⟩, h4.1, fun x hx y hy => ?_⟩
  · have := h5 x hx; have := (h2 y hy).1; exact .inl (by omega)
  · have := h6 y hy
    rcases List.mem_append.1 hx with hx | hx
    · have := h5 x hx; exact .inl (by omega)
    · have := (h2 x hx).2; exact .inl (by omega)

def isNote : Act → Bool | .arrive o tx => o == 2344 && tx == 0 | _ => false
theorem note_iff {a : Act} : Note a ↔ isNote a = true := by
  unfold Note isNote noted; cases a <;> simp
/-- How many notes are in a list. -/
def notes (F : List Entry) : Nat := (F.filter fun x => isNote x.act).length
theorem notes_append (F G : List Entry) : notes (F ++ G) = notes F + notes G := by unfold notes; rw [List.filter_append, List.length_append]
theorem notes_none {F : List Entry} (h : ∀ x ∈ F, ¬Note x.act) : notes F = 0 := by
  unfold notes; rw [List.filter_eq_nil_iff.2 fun x hx => by rw [← note_iff]; exact h x hx]; rfl

theorem Span.pre {a b : Place} {F F1 F2 : List Entry} {x : Entry} (h : Span a b F) (e : F = F1 ++ x :: F2) : notes F1 = 0 := notes_none fun y hy hn => (h.2 y (by rw [e]; simp [hy])).2.2 (.inl hn)

/-- After an entry that reads an answer nothing in the tile meets or reads one. -/
def Rest_ (x : Entry) (F2 : List Entry) : Prop := ∀ r, x.act = .told r → ∀ y ∈ F2, y.t = x.t → y.act.site = none ∧ ¬Told_ y.act

theorem tile_notes (hw : w < 16) (t m : Nat) : notes (step k q c W w l t m) = 1 ∧ ∀ F1 x F2, step k q c W w l t m = F1 ++ x :: F2 → x.t = t + 1 ∧ notes F1 = 0 ∧ Rest_ x F2 ∧ (∀ r, x.act = .told r → r = W.resp t) := by
  obtain ⟨G, j, s, e, hG⟩ := tile_ok (k := k) (q := q) (c := c) (W := W) (l := l) hw t m
  have h0 : notes G = 0 := notes_none fun x hx hn => (hG.2 x hx).2.2 (.inl hn)
  rw [e]
  refine ⟨by rw [notes_append, h0]; rfl, fun F1 x F2 h => ?_⟩
  rcases List.append_eq_append_iff.1 h with ⟨as, rfl, h6⟩ | ⟨bs, rfl, h6⟩
  · rw [notes_append, h0]
    unfold answer at h6
    unfold Rest_ Told_
    rcases as with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, as⟩⟩⟩⟩ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff, reduceCtorEq, and_false] at h6
    · obtain ⟨rfl, rfl⟩ := h6; refine ⟨rfl, rfl, nofun, nofun⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h6
      refine ⟨rfl, rfl, fun _ _ y hy _ => ?_, fun r h => by cases h; rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact ⟨rfl, nofun⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h6; refine ⟨rfl, rfl, nofun, nofun⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h6; refine ⟨rfl, rfl, nofun, nofun⟩
  · cases bs with
    | nil =>
      rw [List.append_nil] at h0
      rw [List.nil_append] at h6
      unfold answer at h6
      simp only [List.cons.injEq] at h6
      obtain ⟨rfl, rfl⟩ := h6
      exact ⟨rfl, h0, nofun, nofun⟩
    | cons y bs =>
      rw [List.cons_append] at h6; cases h6
      obtain ⟨a, b, hn⟩ := hG.2 x (by simp)
      refine ⟨?_, hG.pre rfl, fun r hr => (hn (.inr (.inl ⟨r, hr⟩))).elim, fun r hr => (hn (.inr (.inl ⟨r, hr⟩))).elim⟩
      unfold Place.le at a b; dsimp only [Entry.place, Entry.next] at a b; omega

theorem run_notes (hw : w < 16) : ∀ n t m, notes (run (step k q c W w l) n t m) = n ∧ ∀ F1 x F2, run (step k q c W w l) n t m = F1 ++ x :: F2 → t + 1 ≤ x.t ∧ x.t ≤ t + n ∧ notes F1 + t + 1 = x.t ∧ Rest_ x F2 ∧ (∀ r, x.act = .told r → r = W.resp (x.t - 1))
  | 0, _, _ => ⟨rfl, fun F1 x F2 h => by simp [run] at h⟩
  | n + 1, t, m => by
    obtain ⟨h1, h2⟩ := tile_notes (k := k) (q := q) (c := c) (W := W) (l := l) hw t m
    obtain ⟨h3, h4⟩ := run_notes hw n (t + 1) (m + mets (step k q c W w l t m))
    unfold run
    refine ⟨by rw [notes_append, h1, h3]; omega, fun F1 x F2 h => ?_⟩
    rcases List.append_eq_append_iff.1 h with ⟨as, h5, h6⟩ | ⟨bs, h5, h6⟩
    · obtain ⟨a, b, e, e', e''⟩ := h4 as x F2 h6
      rw [h5, notes_append, h1]; exact ⟨by omega, by omega, by omega, e', e''⟩
    · cases bs with
      | nil =>
        rw [List.append_nil] at h5; rw [List.nil_append] at h6
        obtain ⟨a, b, e, e', e''⟩ := h4 [] x F2 h6.symm
        rw [← h5, h1]; change 0 + _ + _ = _ at e; exact ⟨by omega, by omega, by omega, e', e''⟩
      | cons y bs =>
        rw [List.cons_append] at h6; cases h6
        obtain ⟨a, b, e', e''⟩ := h2 F1 x bs h5
        refine ⟨by omega, by omega, by omega, fun r hr y hy ht => ?_, by rw [a]; exact e''⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact e' r hr y hy ht
        · have := ((span_tiles (k := k) (q := q) (c := c) (W := W) (l := l) hw n (t + 1) (m + mets (step k q c W w l t m))).2 y hy).1; omega

/-- **Before an entry of the block's tile `t` a thread has noted `t` answers.** -/
theorem notes_before (hw : w < 16) {F1 F2 : List Entry} {x : Entry} (h : prog k q c W w l = F1 ++ x :: F2) : notes F1 = min (x.t - 1) W.T := by
  obtain ⟨h1, h2⟩ := run_notes (k := k) (q := q) (c := c) (W := W) (l := l) hw W.T 0 (mets (before W w l))
  have h3 := before_ok (W := W) (w := w) (l := l)
  have h4 := span_fin (k := k) (q := q) (c := c) (W := W) (l := l) hw
  have h0 : notes (before W w l) = 0 := notes_none fun x hx => (h3.2 x hx).2.2.1
  unfold prog at h
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨as, rfl, h6⟩ | ⟨bs, h5, h6⟩
  · rcases List.append_eq_append_iff.1 h6 with ⟨as, rfl, h7⟩ | ⟨bs, h5, h7⟩
    · have e := (h4.2 x (by rw [h7]; simp)).1
      have e' := (h4.2 x (by rw [h7]; simp)).2.1
      have := h4.pre h7
      unfold Place.le at e e'; dsimp only [Entry.place, Entry.next] at e e'
      rw [notes_append, notes_append]; omega
    · cases bs with
      | nil =>
        rw [List.append_nil] at h5; rw [List.nil_append] at h7
        have e := (h4.2 x (by rw [← h7]; simp)).1
        unfold Place.le at e; dsimp only [Entry.place] at e
        rw [notes_append, ← h5]; omega
      | cons y bs =>
        rw [List.cons_append] at h7; cases h7
        obtain ⟨a, b, e, -⟩ := h2 as x bs h5
        rw [notes_append]; omega
  · cases bs with
    | nil =>
      rw [List.append_nil] at h5; rw [List.nil_append] at h6
      subst h5
      have : 1 ≤ x.t := by
        rcases List.append_eq_cons_iff.1 h6.symm with ⟨h7, h8⟩ | ⟨as, h7, h8⟩
        · have e := (h4.2 x (by rw [h8]; simp)).1
          unfold Place.le at e; dsimp only [Entry.place] at e; omega
        · exact (h2 [] x as h7).1
      rcases List.append_eq_cons_iff.1 h6.symm with ⟨h7, h8⟩ | ⟨as, h7, h8⟩
      · have hT : W.T = 0 := by rw [h7] at h1; exact h1.symm
        omega
      · have := (h2 [] x as h7).2.2.1
        change 0 + _ + _ = _ at this; omega
    | cons y bs =>
      rw [List.cons_append] at h6; cases h6
      have e := (h3.2 x (by rw [h5]; simp)).1
      have : notes F1 = 0 := notes_none fun y hy => (h3.2 y (by rw [h5]; simp [hy])).2.2.1
      omega

/-- **What a thread reads of the scheduler in tile `t`** is the answer `t`, and in that tile it meets no more. -/
theorem told_at (hw : w < 16) {F1 F2 : List Entry} {x : Entry} {r : Nat} (h : prog k q c W w l = F1 ++ x :: F2) (hr : x.act = .told r) : 1 ≤ x.t ∧ x.t ≤ W.T ∧ r = W.resp (x.t - 1) ∧ ∀ y ∈ F2, y.t = x.t → y.act.site = none ∧ ¬Told_ y.act := by
  obtain ⟨h1, h2⟩ := run_notes (k := k) (q := q) (c := c) (W := W) (l := l) hw W.T 0 (mets (before W w l))
  have h3 := before_ok (W := W) (w := w) (l := l)
  have h4 := span_fin (k := k) (q := q) (c := c) (W := W) (l := l) hw
  unfold prog at h
  have hx (F : List Entry) (a b : Place) (hF : Span a b F) (hx : x ∈ F) : False := (hF.2 x hx).2.2 (.inr (.inl ⟨r, hr⟩))
  rcases List.append_eq_append_iff.1 h with ⟨as, rfl, h6⟩ | ⟨bs, h5, h6⟩
  · exact (hx _ _ _ h4 (by rw [h6]; simp)).elim
  · cases bs with
    | nil => exact (hx _ _ _ h4 (by rw [List.nil_append] at h6; rw [← h6]; simp)).elim
    | cons y bs =>
      rw [List.cons_append] at h6; cases h6
      rcases List.append_eq_append_iff.1 h5 with ⟨as, rfl, h7⟩ | ⟨cs, h7, h8⟩
      · obtain ⟨a, b, -, e', e''⟩ := h2 as x bs h7
        refine ⟨by omega, by omega, e'' r hr, fun y hy ht => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact e' r hr y hy ht
        · have := (h4.2 y hy).1; unfold Place.le at this; dsimp only [Entry.place] at this; omega
      · cases cs with
        | nil =>
          rw [List.nil_append] at h8
          obtain ⟨a, b, -, e', e''⟩ := h2 [] x bs h8.symm
          refine ⟨by omega, by omega, e'' r hr, fun y hy ht => ?_⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact e' r hr y hy ht
          · have := (h4.2 y hy).1; unfold Place.le at this; dsimp only [Entry.place] at this; omega
        | cons z cs => rw [List.cons_append] at h8; cases h8; exact ((h3.2 x (by rw [h7]; simp)).2.2.2.1 ⟨r, hr⟩).elim

theorem run_no_handle (hw : w < 16) {n t m : Nat} {x : Entry} (hx : x ∈ run (step k q c W w l) n t m) : x.act ≠ .handle := by
  obtain ⟨i, m', -, -, hx⟩ := mem_run hx
  obtain ⟨G, j, s, e, hG⟩ := tile_ok (k := k) (q := q) (c := c) (W := W) (l := l) hw i m'
  rw [e] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact fun h => (hG.2 x hx).2.2 (.inr (.inr h))
  · simp only [answer, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> nofun

/-! ## The clock -/

/-- The time of an entry: before the tiles 0, but for the reading of the handle and what comes after it; in a tile its meetings, then the answer. -/
def clock (w : Nat) (x : Entry) : Nat := if x.t = 0 then (if w = 12 ∧ x.j = 30 then x.s - 1 else 0) else 2 * x.t + (match x.act with | .told _ => 2 | _ => 1)

/-- That memory tells a thread what steers it. -/
def Tells (a : Act) : Prop := (∃ r, a = .told r) ∨ a = .handle

/-- What meets after such a reading does so later. -/
theorem clock_lt (hw : w < 16) {F1 F2 : List Entry} {x y : Entry} (h : prog k q c W w l = F1 ++ x :: F2) (hx : Tells x.act) (hy : y ∈ F2) (hs : y.act.site.isSome) : clock w x < clock w y := by
  have hlt : x.lt y := by
    have := asc (k := k) (q := q) (c := c) (W := W) (l := l) hw
    rw [h, List.pairwise_append] at this
    exact (List.pairwise_cons.1 this.2.1).1 y hy
  have hy1 : clock w y = if y.t = 0 then (if w = 12 ∧ y.j = 30 then y.s - 1 else 0) else 2 * y.t + 1 := by
    unfold clock; cases e : y.act <;> rw [e] at hs <;> first | rfl | cases hs
  rw [hy1]
  rcases hx with ⟨r, hr⟩ | hr
  · obtain ⟨h1, h2, -, h3⟩ := told_at hw h hr
    have hne : y.t ≠ x.t := fun e => by rw [(h3 y hy e).1] at hs; cases hs
    unfold clock; unfold Entry.lt at hlt; rw [hr, ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only; omega
  · have hm : x ∈ prog k q c W w l := by rw [h]; simp
    have hym : y ∈ prog k q c W w l := by rw [h]; simp [hy]
    have hb : x ∈ before W w l := by
      unfold prog at hm
      rcases List.mem_append.1 hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · exact (run_no_handle hw hm hr).elim
      · exact ((span_fin hw).2 x hm |>.2.2 (.inr (.inr hr))).elim
    obtain ⟨h1, -, -, -, h2⟩ := (before_ok (W := W) (w := w) (l := l)).2 x hb
    obtain ⟨h3, h4, h5⟩ := h2 hr
    have hyb : y.t = 0 → y.j ≤ 30 := fun e => by
      unfold prog at hym
      rcases List.mem_append.1 hym with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact ((before_ok (W := W) (w := w) (l := l)).2 y hm).2.1
        · have := ((span_tiles hw W.T 0 (mets (before W w l))).2 y hm).1; omega
      · have := ((span_fin hw).2 y hm).1; unfold Place.le at this; dsimp only [Entry.place] at this; omega
    unfold clock; unfold Entry.lt at hlt
    rw [ite_eq_left h1, ite_eq_left ⟨h3, h4⟩, h5]
    split
    · have := hyb ‹_›
      rw [ite_eq_left ⟨h3, by omega⟩]; omega
    · omega
/-- Meetings that come later in a list are not earlier by the clock. -/
theorem clock_le {x y : Entry} (h : x.lt y) (hx : x.act.site.isSome) (hy : y.act.site.isSome) (hb : y.t = 0 → y.j ≤ 30) (hb' : x.t = 0 → w = 12 → x.s ≤ 3 ∨ x.j < 30) : clock w x ≤ clock w y := by
  have h1 {x : Entry} (hs : x.act.site.isSome) : clock w x = if x.t = 0 then (if w = 12 ∧ x.j = 30 then x.s - 1 else 0) else 2 * x.t + 1 := by
    unfold clock; cases e : x.act <;> rw [e] at hs <;> first | rfl | cases hs
  rw [h1 hx, h1 hy]
  unfold Entry.lt at h
  split_ifs <;> omega

theorem early (hw : w < 16) {x : Entry} (hx : x ∈ prog k q c W w l) (h0 : x.t = 0) : x.j ≤ 30 ∧ (w = 12 → x.s ≤ 3 ∨ x.j < 30) := by
  have hb : x ∈ before W w l := by
    unfold prog at hx
    rcases List.mem_append.1 hx with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact hm
      · have := ((span_tiles hw W.T 0 (mets (before W w l))).2 x hm).1; omega
    · have := ((span_fin hw).2 x hm).1; unfold Place.le at this; dsimp only [Entry.place] at this; omega
  refine ⟨((before_ok (W := W) (w := w) (l := l)).2 x hb).2.1, fun e => ?_⟩
  subst e
  rcases List.mem_append.1 hb with h | h
  · have := (span_start.2 x h).2.1; unfold Place.le at this; dsimp only [Entry.next] at this; omega
  · simp only [start12, Nat.lt_irrefl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, show ¬12 < 8 by decide] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp

theorem clock_mono (hw : w < 16) {x y : Entry} (hx : x ∈ prog k q c W w l) (hy : y ∈ prog k q c W w l) (h : x.lt y) (hs : x.act.site.isSome) (hs' : y.act.site.isSome) : clock w x ≤ clock w y :=
  clock_le h hs hs' (fun e => (early hw hy e).1) fun e => (early hw hx e).2

end Lachesis.FA4Causal
