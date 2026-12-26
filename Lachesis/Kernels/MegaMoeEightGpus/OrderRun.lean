import Kernels.MegaMoeEightGpus.Run
import Kernels.MegaMoeEightGpus.OrderCause

/-!
# The launches of a run: whose an event is, where a thread starts, that it ends with its exit

What the order of a rank's launches rests on (`Order.lean`), read off the records that a run's threads issued. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-! ## Records -/
section
variable {R L : Type} [DecidableEq R] {env : Env R L} {s u z : TState R} {rs : List (StepOut L)} {r : StepOut L}

/-- The step that made a record. -/
theorem issues_at : ∀ {rs : List (StepOut L)} {s : TState R}, Issues env s rs z → ∀ {n : Nat} {r}, rs[n]? = some r →
    ∃ a b, Issues env s (rs.take n) a ∧ Next env a r b ∧ Issues env b (rs.drop (n + 1)) z
  | [], _, _, _, _, h => by simp at h
  | q :: rs, s, ⟨v, h1, h2⟩, 0, r, h => by cases h; exact ⟨s, v, rfl, h1, h2⟩
  | q :: rs, s, ⟨v, h1, h2⟩, n + 1, r, h => by
    obtain ⟨a, b, h3, h4, h5⟩ := issues_at h2 (by simpa using h)
    exact ⟨a, b, ⟨v, h1, h3⟩, h4, h5⟩

/-- A line that has a step does not fail. -/
theorem _root_.Lachesis.Next.valid (h : Next env s r u) {q v} (hv : Valid env s q v) : Valid env s r u := by
  rcases h with h | h
  · exact h
  · cases h with
    | error _ _ st => exact (st _ _ hv).elim
    | unset _ st => exact (st _ _ hv).elim

/-- An exit is a thread's last. -/
theorem _root_.Lachesis.Next.exits (h : Next env s r u) {st : List (Ev L)} (hs : st ∈ r.own) (hx : Ev.exit ∈ st) : Exited env u := by
  have key : ∀ {s b : TState R} {q : StepOut L}, Valid env s q b → st ∈ q.own → Exited env b := fun v hq => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
    exact (v.rare hk).1 hx
  rcases h with h | h
  · exact key h hs
  · cases h with
    | error => simp [StepOut.fail] at hs; subst hs; simp at hx
    | unset _ _ _ d _ =>
      rcases List.mem_append.1 hs with hs | hs
      · have := key d hs; exact this
      · simp at hs; subst hs; simp at hx

/-- Where the text exits under no guard, an exit's record is the exit alone. -/
theorem _root_.Lachesis.Next.exit_alone (hn : env.NoCancel) (hu : ∀ g, (g, Instr.exit) ∈ env.code → g = none) (h : Next env s r u) {st : List (Ev L)} (hs : st ∈ r.own) (hx : Ev.exit ∈ st) : r = ⟨[[.exit]], []⟩ := by
  have key : ∀ {s b : TState R} {q : StepOut L}, Valid env s q b → st ∈ q.own → env.code[s.pc]? = some (none, .exit) := fun {s b q} v hq => by
    unfold Valid at v
    split at v
    · rename_i g i hl
      obtain ⟨_, _, v⟩ := v
      have he : i = .exit := by
        by_contra he
        have := step_common (fun a mb cm e => hn g a mb cm (e ▸ List.mem_of_getElem? hl)) he v st hq _ hx
        simp at this
      subst he
      rw [hl, hu g (List.mem_of_getElem? hl)]
    · exact v.elim
  rcases h with h | h
  · have hl := key h hs
    obtain ⟨_, _, h⟩ := valid_line hl h
    simp [Instr.step] at h; exact h.1.symm
  · cases h with
    | error => simp [StepOut.fail] at hs; subst hs; simp at hx
    | unset _ no _ d _ =>
      rcases List.mem_append.1 hs with hs | hs
      · have hl := key d hs
        refine (no ⟨[[.exit]], []⟩ { s with pc := env.code.length } ?_).elim
        unfold Valid; rw [show env.code[s.pc]? = _ from hl]
        exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
      · simp at hs; subst hs; simp at hx

theorem _root_.Lachesis.Next.noCancel (hn : env.NoCancel) (h : Next env s r u) : r.NoCancel := by
  rcases h with h | h
  · exact h.noCancel hn
  · cases h with
    | error => intro st hs x; simp [StepOut.fail] at hs; subst hs; simp
    | unset _ _ _ d _ =>
      intro st hs x
      rcases List.mem_append.1 hs with hs | hs
      · exact d.noCancel hn st hs x
      · simp at hs; subst hs; simp

theorem _root_.Lachesis.Exited.no_more (h : Exited env s) (hr : Issues env s rs z) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_, h1, -⟩ := hr
    have hn : env.code[s.pc]? = none := h
    rcases h1 with h1 | h1
    · simp [Valid, hn] at h1
    · cases h1 <;> simp_all
end

/-! ## The program's launches -/

/-- A launch's call and its rank. -/
def callOf (n : Nat) : Nat := n / 16
def rankOf (n : Nat) : Nat := n % 8

theorem writer_call {j r : Nat} (hr : r < 8) : callOf (writer j r) = j ∧ rankOf (writer j r) = r := by unfold callOf rankOf writer; omega
theorem kernel_call {j r : Nat} (hr : r < 8) : callOf (kernel j r) = j ∧ rankOf (kernel j r) = r := by unfold callOf rankOf kernel; omega
theorem launch_cases (n : Nat) : n = writer (callOf n) (rankOf n) ∨ n = kernel (callOf n) (rankOf n) := by unfold callOf rankOf writer kernel; omega

namespace Run
variable {S : Launches} {C : Calls} (X : Run S C)

include X in
/-- What the program is, launch by launch. -/
theorem launches (κ : Fin S.launches.length) : callOf κ.val < C.rows.length ∧ S.launches[κ].prereqs = earlier (callOf κ.val) (rankOf κ.val) ∧
    ((κ.val = writer (callOf κ.val) (rankOf κ.val) ∧ Writes C (callOf κ.val) (rankOf κ.val) S.launches[κ]) ∨
      (κ.val = kernel (callOf κ.val) (rankOf κ.val) ∧ ∃ n, Runs C (callOf κ.val) (rankOf κ.val) S.launches[κ] n)) := by
  obtain ⟨ds, hc, -, -⟩ := X.hosted
  have hk := κ.isLt
  have hr : rankOf κ.val < 8 := Nat.mod_lt _ (by decide)
  have hj : callOf κ.val < C.rows.length := by have := hc.calls.2; unfold callOf; omega
  have get {n : Nat} {g} (e : κ.val = n) (hg : S.launches[n]? = some g) : S.launches[κ] = g := by
    subst e; rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
  refine ⟨hj, ?_⟩
  rcases launch_cases κ.val with e | e
  · obtain ⟨g, hg, -, hw⟩ := hc.writers _ hj _ hr
    rw [get e hg]; exact ⟨hw.order.1, .inl ⟨e, hw⟩⟩
  · obtain ⟨g, hg, -, hw⟩ := hc.kernels _ _ (List.getElem?_eq_getElem hj) _ hr
    rw [get e hg]; exact ⟨hw.order.1, .inr ⟨e, _, hw⟩⟩

theorem lines_exit : (List.range 6505).all (fun i => match line i with | (_, .tryCancel ..) => false | (some _, .exit) => false | _ => true) = true := by decide +kernel
theorem wlines_exit : (List.range 16).all (fun i => match wline i with | (_, .tryCancel ..) => false | (some _, .exit) => false | _ => true) = true := by decide +kernel

include X in
/-- No text asks for a cancellation, and none exits under a guard. -/
theorem texts_exit (t : Threads S) : ∀ q ∈ (S.prog.env t).code, (∀ a mb cm, q.2 ≠ .tryCancel a mb cm) ∧ (q.2 = .exit → q.1 = none) := by
  obtain ⟨ds, -, ha, hd⟩ := X.hosted
  obtain ⟨w, d, rfl, hD⟩ := Decoded.all hd
  obtain ⟨κ, c, u⟩ := t
  have hb : ∀ q ∈ S.launches[κ].d.body, (∀ a mb cm, q.2 ≠ .tryCancel a mb cm) ∧ (q.2 = .exit → q.1 = none) := by
    have hm := (ha.2.1 _ (List.getElem_mem κ.isLt)).1
    have key {f : Nat → Line} {n : Nat} (h : (List.range n).all (fun i => match f i with | (_, .tryCancel ..) => false | (some _, .exit) => false | _ => true) = true) : ∀ q ∈ (List.range n).map f, (∀ a mb cm, q.2 ≠ .tryCancel a mb cm) ∧ (q.2 = .exit → q.1 = none) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      have := List.all_eq_true.1 h i hi
      generalize f i = q at this ⊢
      obtain ⟨g, i⟩ := q
      refine ⟨fun a mb cm e => ?_, fun e => ?_⟩
      · obtain rfl : i = _ := e; exact nomatch this
      · obtain rfl : i = _ := e
        cases g with | none => rfl | some => exact nomatch this
    rcases List.mem_pair.1 hm with e | e <;> rw [show S.launches[κ].d = _ from e]
    · rw [hD.writer.body]; exact key wlines_exit
    · rw [hD.kernel.body]
      intro q hq
      refine key lines_exit q ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      exact List.mem_map_of_mem (List.mem_range.2 (by have := List.mem_range.1 hi; omega))
  intro q hm
  have hc : (S.prog.env ⟨κ, c, u⟩).code = S.launches[κ].d.body ∨ (S.prog.env ⟨κ, c, u⟩).code = S.launches[κ].d.body ++ [(none, .asyncWait .start), (none, .bra 0)] := by
    show (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).code = _ ∨ (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).code = _
    split
    · exact .inl rfl
    · exact .inr rfl
  rcases hc with hc | hc <;> rw [hc] at hm
  · exact hb _ hm
  · rcases List.mem_append.1 hm with hm | hm
    · exact hb _ hm
    · simp at hm; rcases hm with rfl | rfl <;> simp

include X in
theorem no_cancel (t : Threads S) : (S.prog.env t).NoCancel := fun _ a mb cm h => (X.texts_exit t _ h).1 a mb cm rfl
include X in
theorem exit_free (t : Threads S) : ∀ g, (g, Instr.exit) ∈ (S.prog.env t).code → g = none := fun _ h => (X.texts_exit t _ h).2 rfl

/-! ## Events and records -/

theorem names : ∃ name : X.E → Name (Threads S) Loc, (∀ e, S.prog.evAt X.all (name e) = some ((X.H.ev e).mapE name)) := by
  obtain ⟨name, -, -, h, -⟩ := X.he; exact ⟨name, h⟩
theorem ro : X.H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, -, -, -, h, -⟩ := X.he; exact h
theorem cta (t : Threads S) : X.H.cta t = (t.1.val, t.2.1.val) := by obtain ⟨_, -, -, -, -, h, -⟩ := X.he; rw [h]; rfl
theorem launch (t : Threads S) : X.H.launchOf t = t.1.val := by
  obtain ⟨_, -, -, -, -, -, h, -⟩ := X.he
  unfold launchOf; rw [X.cta, h]; rfl

/-- Where a thread's event stands in its records. -/
theorem own_at {e : X.E} {t : Threads S} {q k x} (h : X.H.ev e = .own t q k x) : ∃ n j, q = (t, n) ∧ ownAt X.all t n k j = some x := by
  obtain ⟨name, hn⟩ := X.names
  have hn := hn e
  rw [h] at hn
  cases hne : name e with
  | init l => rw [hne] at hn; simp [Prog.evAt, Event.mapE] at hn
  | own t' n k' j =>
    rw [hne] at hn
    simp only [Prog.evAt, Event.mapE, Option.map_eq_some_iff, Event.own.injEq] at hn
    obtain ⟨_, h1, rfl, rfl, rfl, rfl⟩ := hn
    exact ⟨n, j, rfl, h1⟩
  | unit t' n u j => rw [hne] at hn; simp [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn

/-- Whose record a unit's work is in. -/
theorem unit_at {e i : X.E} {b : Access Loc X.E .unit} (h : X.H.ev e = .unit i b) : ∃ (t : Threads S) (n u j : Nat) (r : StepOut Loc) (b0 : Access Loc Nat .unit) (x : Ev Loc) (name : X.E → Name (Threads S) Loc), (X.all t)[n]? = some r ∧ (r.unit[u]?).bind (·[j]?) = some b0 ∧
    X.H.ev i = .own t (t, n) 0 x ∧ ownAt X.all t n 0 u = some x ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩ := by
  obtain ⟨name, hn⟩ := X.names
  have h1 := hn e
  rw [h] at h1
  cases hne : name e with
  | init l => rw [hne] at h1; simp [Prog.evAt, Event.mapE] at h1
  | own t n k j => rw [hne] at h1; simp [Prog.evAt, Event.mapE, Option.map_eq_some_iff] at h1
  | unit t n u j =>
    rw [hne] at h1
    simp only [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.unit.injEq] at h1
    obtain ⟨r, hr, b0, hb, hi, hbb⟩ := h1
    have h2 := hn i
    rw [← hi] at h2
    simp only [Prog.evAt, Option.map_eq_some_iff] at h2
    obtain ⟨x, hx, h2⟩ := h2
    cases hv : X.H.ev i with
    | init => rw [hv] at h2; simp [Event.mapE] at h2
    | unit => rw [hv] at h2; simp [Event.mapE] at h2
    | own t' q k x' =>
      rw [hv] at h2; simp only [Event.mapE, Event.own.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      exact ⟨t, n, u, j, r, b0, x, name, hr, Option.bind_eq_some_iff.2 hb, rfl, hx, hbb.symm⟩

theorem po {a b : X.E} {t : Threads S} {i i' k k' x y} (ha : X.H.ev a = .own t (t, i) k x) (hb : X.H.ev b = .own t (t, i') k' y) (h : i < i' ∨ i = i' ∧ k < k') : X.H.po a b := by
  refine ⟨t, _, _, k, k', x, y, ha, hb, ?_⟩
  rw [X.ro]
  rcases h with h | ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩

theorem po_trans {a b c : X.E} (h1 : X.H.po a b) (h2 : X.H.po b c) : X.H.po a c := by
  obtain ⟨t, r, r', k, k', x, y, ha, hb, h1⟩ := h1
  obtain ⟨t', q, q', j, j', x', z, hb', hc, h2⟩ := h2
  rw [hb] at hb'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj hb'
  refine ⟨t, r, q', k, j', x, z, ha, hc, ?_⟩
  simp only [X.ro] at h1 h2 ⊢
  rcases h1 with ⟨h1a, h1b⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨rfl, h2⟩
  · exact .inl ⟨h1a.trans h2a, h1b.trans h2b⟩
  · exact .inl ⟨h1a, h1b⟩
  · exact .inl ⟨h2a, h2b⟩
  · exact .inr ⟨rfl, h1.trans h2⟩

/-- **Event `e` is launch `n`'s**, a thread's or a unit's. -/
def Of (n : Nat) (e : X.E) : Prop := ∃ t : Threads S, X.H.thOf e = some t ∧ t.1.val = n

variable {X}

theorem Of.own {e : X.E} {t : Threads S} {q k x} (h : X.H.ev e = .own t q k x) : X.Of t.1.val e := ⟨t, by simp [thOf, h], rfl⟩

/-- Either a thread's event, or the work of what a thread's event issued. -/
theorem Of.cases {n : Nat} {e : X.E} (h : X.Of n e) : ∃ t : Threads S, t.1.val = n ∧ X.H.thOf e = some t ∧ ((∃ i k x, X.H.ev e = .own t (t, i) k x) ∨ ∃ i b m x, X.H.ev e = .unit i b ∧ X.H.ev i = .own t (t, m) 0 x) := by
  obtain ⟨t, h, ht⟩ := h
  refine ⟨t, ht, h, ?_⟩
  cases he : X.H.ev e with
  | init => simp [thOf, he] at h
  | own t' q k x =>
    obtain rfl : t' = t := by simpa [thOf, he] using h
    obtain ⟨m, _, rfl, -⟩ := X.own_at he
    exact .inl ⟨m, k, x, rfl⟩
  | unit i b =>
    obtain ⟨t', m, _, _, _, _, x, _, -, -, h1, -⟩ := X.unit_at he
    obtain rfl : t' = t := by simpa [thOf, he, h1] using h
    exact .inr ⟨i, b, m, x, rfl, h1⟩

variable (X)

/-! ## Starts and ends -/

theorem entry_line {κ : Fin S.launches.length} (h : S.launches[κ].prereqs ≠ []) (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) :
    (S.prog.env ⟨κ, t⟩).code[(S.prog.env ⟨κ, t⟩).start.pc]? = some (none, .asyncWait .start) := by
  obtain ⟨m, this⟩ : ∃ m, S.prog.env ⟨κ, t⟩ = startAfter { (S.launches[κ].ℓ.env S.launches[κ].d t.1 t.2).map (fun l => (some κ.val, l)) (((S.launches[κ].ℓ.env S.launches[κ].d t.1 t.2)).pair.map fun p => ⟨fun (o, l) => if o = some κ.val then (p.peer l).map (fun l => (some κ.val, l)) else none, (some κ.val, p.hand)⟩) with multi := m } := by
    refine ⟨(S.prog.env ⟨κ, t⟩).multi, ?_⟩
    simp only [Launches.prog]
    split
    · rename_i e; exact absurd (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 e).1) h
    · rfl
  rw [this]
  simp [startAfter, Env.start]

include X in
theorem starts (κ : Fin S.launches.length) (h : 0 < callOf κ.val) : S.launches[κ].prereqs ≠ [] := by
  rw [(X.launches κ).2.1, earlier, ite_eq_right (by omega)]; simp

/-- The first record of a thread whose launch comes after others. -/
theorem first_record {t : Threads S} (h : 0 < callOf t.1.val) {r : StepOut Loc} (hr : (X.all t)[0]? = some r) : r = ⟨[[.asyncWait .start]], []⟩ := by
  obtain ⟨z, hz⟩ := X.issues t
  obtain ⟨a, b, h1, h2, -⟩ := issues_at hz hr
  obtain rfl : a = (S.prog.env t).start := h1
  have hl := entry_line (X.starts t.1 h) t.2
  have v : Valid (S.prog.env t) (S.prog.env t).start ⟨[[.asyncWait .start]], []⟩ (S.prog.env t).start.adv := by
    unfold Valid; rw [hl]; exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
  have := h2.valid v
  unfold Valid at this; rw [hl] at this
  obtain ⟨_, _, e⟩ := this
  cases e; rfl

/-- **Where a thread's work starts**: an event of a launch after others is its thread's start, or comes after it. -/
theorem start_of {n : Nat} {e : X.E} (h : X.Of n e) (hn : 0 < callOf n) : ∃ w : X.E, ∃ t : Threads S, X.H.ev w = .own t (t, 0) 0 (.asyncWait .start) ∧ X.H.thOf e = some t ∧ t.1.val = n ∧ (w = e ∨ X.H.Later w e) := by
  obtain ⟨t, rfl, ht, ⟨i, k, x, he⟩ | ⟨i, b, m, x, he, hi⟩⟩ := h.cases
  · obtain ⟨m, j, hm, hx⟩ := X.own_at he
    obtain rfl : i = m := by simpa using hm
    cases i with
    | zero =>
      simp only [ownAt, Option.bind_eq_some_iff] at hx
      obtain ⟨r, hr, st, hs, hj⟩ := hx
      obtain rfl := X.first_record hn hr
      rcases k with _ | k <;> simp at hs
      subst hs
      rcases j with _ | j <;> simp at hj
      subst hj
      exact ⟨e, t, he, ht, rfl, .inl rfl⟩
    | succ i =>
      have : 0 < (X.all t).length := by
        simp only [ownAt, Option.bind_eq_some_iff] at hx
        obtain ⟨r, hr, -⟩ := hx
        have := (List.getElem?_eq_some_iff.1 hr).1; omega
      have hr := List.getElem?_eq_getElem this
      have e0 := X.first_record hn hr
      obtain ⟨w, hw⟩ := X.back he (i' := 0) (k'' := 0) (j := 0) (z := .asyncWait .start) (.inl (by omega)) (by simp [ownAt, hr, e0])
      exact ⟨w, t, hw, ht, rfl, .inr (.inl (X.po hw he (.inl (by omega))))⟩
  · obtain ⟨t', n', u, _, r, b0, x', _, hr, hu, hi', -⟩ := X.unit_at he
    rw [hi] at hi'
    obtain ⟨rfl, hm, -, rfl⟩ := Event.own.inj hi'
    obtain rfl : m = n' := by simpa using hm
    cases m with
    | zero => obtain rfl := X.first_record hn hr; simp at hu
    | succ m =>
      have : 0 < (X.all t).length := by have := (List.getElem?_eq_some_iff.1 hr).1; omega
      have hr := List.getElem?_eq_getElem this
      have e0 := X.first_record hn hr
      obtain ⟨w, hw⟩ := X.back hi (i' := 0) (k'' := 0) (j := 0) (z := .asyncWait .start) (.inl (by omega)) (by simp [ownAt, hr, e0])
      exact ⟨w, t, hw, ht, rfl, .inr (.inr ⟨i, by simp [issueOf, he], X.po hw hi (.inl (by omega))⟩)⟩

/-- A launch that is waited for has ended with its threads' exits. -/
theorem exit_of {w : X.E} {t : Threads S} (h : X.H.WaitsFor w t) : ∃ e n k, X.H.ev e = .own t (t, n) k .exit := by
  obtain ⟨e, -, ⟨q, k, he⟩ | ⟨t', q, k, r, he, -⟩⟩ := X.ha.gridsEnded.1 w t h
  · obtain ⟨n, _, rfl, -⟩ := X.own_at he
    exact ⟨e, n, k, he⟩
  · obtain ⟨n, j, rfl, hx⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rec, hr, st, hs, hj⟩ := hx
    obtain ⟨z, hz⟩ := X.issues t'
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    exact (h2.noCancel (X.no_cancel t') st (List.mem_of_getElem? hs) r (List.mem_of_getElem? hj)).elim

/-- **Past its exit a thread has nothing, and before it all is there**, its units' work too. -/
theorem all_there {e : X.E} {t : Threads S} {n k} (he : X.H.ev e = .own t (t, n) k .exit) :
    (X.all t).length = n + 1 ∧ (∀ {i k' j z}, ownAt X.all t i k' j = some z → ∃ e', X.H.ev e' = .own t (t, i) k' z) ∧
    ∀ {i : Nat} {r : StepOut Loc} {u j : Nat} {b0 : Access Loc Nat .unit} {x : Ev Loc}, (X.all t)[i]? = some r → (r.unit[u]?).bind (·[j]?) = some b0 → ownAt X.all t i 0 u = some x →
      ∃ (e' i' : X.E) (b : Access Loc X.E .unit), X.H.ev e' = .unit i' b ∧ X.H.ev i' = .own t (t, i) 0 x ∧ ∃ name' : X.E → Name (Threads S) Loc, (⟨b.fp, b.op.mapR name'⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i u)⟩ := by
  obtain ⟨m, j, hm, hx⟩ := X.own_at he
  obtain rfl : n = m := by simpa using hm
  simp only [ownAt, Option.bind_eq_some_iff] at hx
  obtain ⟨rec, hr, st, hs, hj⟩ := hx
  obtain ⟨z, hz⟩ := X.issues t
  obtain ⟨a, b, -, h2, h3⟩ := issues_at hz hr
  have hl : (X.all t).length = n + 1 := by
    have := Exited.no_more (h2.exits (List.mem_of_getElem? hs) (List.mem_of_getElem? hj)) h3
    have h1 := (List.getElem?_eq_some_iff.1 hr).1
    have := congrArg List.length this
    simp at this; omega
  obtain rfl := h2.exit_alone (X.no_cancel t) (X.exit_free t) (List.mem_of_getElem? hs) (List.mem_of_getElem? hj)
  have own {i k' j' z} (h : ownAt X.all t i k' j' = some z) : ∃ e', X.H.ev e' = .own t (t, i) k' z := by
    have hi := h
    simp only [ownAt, Option.bind_eq_some_iff] at hi
    obtain ⟨q, hq, st', hs', hj'⟩ := hi
    have := (List.getElem?_eq_some_iff.1 hq).1
    rcases Nat.lt_or_ge i n with lt | ge
    · exact X.back he (.inl lt) h
    obtain rfl : i = n := by omega
    rw [hr] at hq; cases hq
    rcases k' with _ | k' <;> simp at hs'
    subst hs'
    rcases j' with _ | j' <;> simp at hj'
    subst hj'
    rcases k with _ | k <;> simp at hs
    exact ⟨e, he⟩
  refine ⟨hl, own, fun {i r u j b0 x} h1 h2 h3 => ?_⟩
  obtain ⟨e', he'⟩ := own h3
  exact X.units he' h1 h2 h3

/-! ## A rank's launches, call after call -/

/-- A launch that the start waits for. -/
theorem waits_start {w : X.E} {t t' : Threads S} (hw : X.H.ev w = .own t (t, 0) 0 (.asyncWait .start)) (hc : callOf t'.1.val + 1 = callOf t.1.val) (hr : rankOf t'.1.val = rankOf t.1.val) : X.H.WaitsFor w t' := by
  refine ⟨t, by simp [thOf, hw], .inl ⟨⟨t, _, _, hw⟩, ?_⟩⟩
  show X.H.launchOf t' ∈ S.host.prereqs (X.H.launchOf t)
  rw [X.launch, X.launch]
  have : S.host.prereqs t.1.val = S.launches[t.1].prereqs := by
    show ((S.launches[t.1.val]?).elim [] (·.prereqs)) = _
    rw [List.getElem?_eq_getElem t.1.isLt]; rfl
  rw [this, (X.launches t.1).2.1, earlier, ite_eq_right (by omega), show callOf t.1.val - 1 = callOf t'.1.val by omega, ← hr]
  rcases launch_cases t'.1.val with e | e <;> rw [← e] <;> simp

include X in
/-- Every launch has a thread. -/
theorem a_thread (κ : Fin S.launches.length) : Nonempty (Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) := by
  have : 0 < S.launches[κ].ℓ.nctas ∧ 0 < S.launches[κ].ℓ.nthreads := by
    obtain ⟨-, -, ⟨-, h⟩ | ⟨-, _, h⟩⟩ := X.launches κ
    all_goals
      show 0 < PTX.vol S.launches[κ].ℓ.grid ∧ 0 < PTX.vol S.launches[κ].ℓ.block
      rw [h.grid, h.block]; decide
  exact ⟨⟨0, this.1⟩, ⟨0, this.2⟩⟩

/-- **What a rank did in one call has come to the starts of all its launches of later calls.** -/
theorem come {n : Nat} {a : X.E} (ha : X.Of n a) : ∀ (c : Nat) {w : X.E} {t : Threads S}, callOf t.1.val = c → X.H.ev w = .own t (t, 0) 0 (.asyncWait .start) → callOf n < c → rankOf n = rankOf t.1.val →
    X.H.Come a w ∧ ∃ y, X.H.AfterGrid y w := by
  intro c
  induction c with
  | zero => intro w t _ _ h; omega
  | succ c ih =>
    intro w t hc hw lt hr
    obtain ⟨t', ht', hn⟩ := id ha
    by_cases e : callOf n = c
    · have : X.H.AfterGrid a w := ⟨t', ht', X.waits_start hw (by rw [hn]; omega) (by rw [hn]; exact hr)⟩
      exact ⟨.of this ⟨t, _, _, hw⟩, a, this⟩
    · -- the writer of the call before
      have hlt := t.1.isLt
      have hw8 : writer c (rankOf t.1.val) < S.launches.length := by unfold writer callOf rankOf at *; omega
      obtain ⟨u⟩ := X.a_thread ⟨_, hw8⟩
      have h1 := writer_call (j := c) (r := rankOf t.1.val) (Nat.mod_lt _ (by decide))
      have wt := X.waits_start (t' := ⟨⟨_, hw8⟩, u⟩) hw (by rw [h1.1]; omega) h1.2
      obtain ⟨x, m, k, hx⟩ := X.exit_of wt
      obtain ⟨v, t1, hv, h2, h3, h4⟩ := X.start_of (.own hx) (by rw [h1.1]; omega)
      obtain rfl : t1 = ⟨⟨_, hw8⟩, u⟩ := by simpa [thOf, hx, eq_comm] using h2
      obtain ⟨hC, y, hy⟩ := ih h1.1 hv (by omega) (hr.trans h1.2.symm)
      have hp : X.H.po v x := by
        rcases h4 with rfl | h4 | ⟨i, hi, -⟩
        · rw [hv] at hx; cases hx
        · exact h4
        · simp [issueOf, hx] at hi
      have hg : X.H.AfterGrid x w := ⟨_, by simp [thOf, hx], wt⟩
      exact ⟨hC.next hy hp ⟨_, _, _, hx⟩ hg ⟨t, _, _, hw⟩, x, hg⟩

end Run
end Lachesis.MegaMoeEightGpus
