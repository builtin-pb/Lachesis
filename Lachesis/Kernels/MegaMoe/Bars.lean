import Kernels.MegaMoe.BarFoot

/-!
# The named barriers

Each of the six is a ring of one word: a thread's `m`-th line at it arrives at phase `m` and waits for its end. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

/-- The lines at each barrier. -/
def wgLs : List Nat := [3427, 3580, 4063, 4215, 4702, 4854, 5050, 5142, 5196, 5288, 5346]
def barLs : Nat → List Nat
  | 0 => [280, 310, 867, 1127, 1141, 1159, 1168]
  | 1 => [364, 577, 2758, 5430]
  | 2 => [4903, 5393, 5406, 5419]
  | 9 => [1919, 2346, 2729, 5403, 5922]
  | 3 | 4 => wgLs
  | _ => []
/-- Its threads, counted. -/
def barN : Nat → Nat
  | 1 | 9 => 384
  | 2 => 256
  | _ => 128
/-- Its warps, and each's place. -/
def barW : Nat → List Nat
  | 0 => [0, 1, 2, 3]
  | 1 => [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]
  | 2 => [8, 9, 10, 11, 12, 13, 14, 15]
  | 9 => [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | 3 => [8, 9, 10, 11]
  | 4 => [12, 13, 14, 15]
  | _ => []
/-- The barrier of a line, for a warp. -/
def barOf (p w : Nat) : Nat := bif wgLs.any (Nat.beq p) then 3 + (w - 8) / 4 else ([0, 1, 2, 9].find? fun b => (barLs b).any (Nat.beq p)).getD 0

theorem bars_ok : ((List.range len).all fun p => match line p with
  | (g, .bar b n f) => g.isNone && decide (f = .sync) && Nat.ble 24 p && isAt p b [] (fun w _ _ _ => barOf p w) && isAt p n [] (fun w _ _ _ => barN (barOf p w)) &&
    (List.range 32).all fun j => !(roleAt p).testBit j || ((barLs (barOf p (j / 2))).any (Nat.beq p) && (barW (barOf p (j / 2))).any (Nat.beq (j / 2)) && Nat.blt (barOf p (j / 2)) 16)
  | _ => true) = true := by decide +kernel
/-- A barrier's own warps come to its lines for it. -/
theorem bars_own : ([0, 1, 2, 3, 4, 9].all fun b => (barLs b).all fun p => Nat.ble 24 p && (match (line p).2 with | .bar .. => true | _ => false) && (barW b).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq (barOf p w) b) = true := by decide +kernel

/-- How often a thread has passed the lines `L`. -/
def cntL (L : List Nat) (st : Nat → State) : Nat → Nat
  | 0 => 0
  | i + 1 => cntL L st i + if (st i).pc ∈ L then 1 else 0
theorem cntL_mono {L : List Nat} {st : Nat → State} {i j : Nat} (h : i ≤ j) : cntL L st i ≤ cntL L st j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right ..)
theorem cntL_inj {L : List Nat} {st : Nat → State} {i j : Nat} (hi : (st i).pc ∈ L) (hj : (st j).pc ∈ L) (h : cntL L st i = cntL L st j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := cntL_mono (L := L) (st := st) (show i + 1 ≤ j from h1); simp only [cntL, hi, ite_true] at this; omega
  · exact h1
  · have := cntL_mono (L := L) (st := st) (show j + 1 ≤ i from h1); simp only [cntL, hj, ite_true] at this; omega
theorem cntL_last {L : List Nat} {st : Nat → State} : ∀ {i n : Nat}, cntL L st i = n + 1 → ∃ j < i, (st j).pc ∈ L ∧ cntL L st j = n
  | 0, _, h => by cases h
  | i + 1, n, h => by
    by_cases hi : (st i).pc ∈ L
    · simp only [cntL, hi, ite_true] at h; exact ⟨i, Nat.lt_succ_self i, hi, by omega⟩
    · simp only [cntL, hi, ite_false, Nat.add_zero] at h
      obtain ⟨j, h1, h2⟩ := cntL_last h; exact ⟨j, by omega, h2⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A barrier of a block. -/
structure BW where
  c : Nat
  b : Fin 16

/-- A thread's seat at a barrier. -/
def seatB (b : Nat) (t : Thread k) : Nat := 32 * (barW b).idxOf (wp t) + ln t

abbrev bArr (c : Nat) (b : Fin 16) (v : Val) : Ev Loc := .acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (barN b, none) 0 (barN b) 1) none v⟩
abbrev bWait (c : Nat) (b : Fin 16) (n : Nat) (v : Val) : Ev Loc := .acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past n)) v⟩

namespace World
theorem _root_.Lachesis.MegaMoe.bar_sync {p : Nat} (hp : p < len) {g : Guard Nat} {b n : Src Nat} {f : BarForm Nat} (h : line p = (g, .bar b n f)) : (g, Instr.bar b n f) = (none, .bar b n .sync) := by
  have h1 := List.all_eq_true.1 bars_ok _ (List.mem_range.2 hp)
  rw [h] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [Option.isNone_iff_eq_none.1 h1.1.1.1.1.1, h1.1.1.1.1.2]

/-- What a record at a barrier's line is, where the thread has done it or anything of the barrier is in it. -/
theorem bar_line {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hb : barI (line (W.pc t i)).2 = true) :
    ∃ b : Fin 16, b.val = barOf (W.pc t i) (wp t) ∧ W.pc t i ∈ barLs b ∧ wp t ∈ barW b ∧ 24 ≤ W.pc t i ∧ (Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) → (W.runs t)[i].fails = false →
      ∃ u v, (W.runs t)[i].unit = [] ∧ (W.runs t)[i].own[2]? = some [bArr t.1 b u] ∧ (W.runs t)[i].own[3]? = some [bWait t.1 b u.phase v] ∧ (W.runs t)[i].own.length = 4 ∧ ∀ st ∈ (W.runs t)[i].own.take 2, ∀ e ∈ st, ∀ c' b', Loc.bar c' b' ∉ e.fp) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 bars_ok _ (List.mem_range.2 N.lt)
  obtain ⟨b, n, f, g, hl⟩ : ∃ b n f g, line (W.st t i).pc = (g, .bar b n f) := by
    generalize hl : line (W.pc t i) = l at hb; obtain ⟨g, i0⟩ := l
    cases i0 <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hb
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, h24⟩, h3⟩, h4⟩, h5⟩ := h
  obtain rfl := Option.isNone_iff_eq_none.1 h1
  have h24 : 24 ≤ W.pc t i := h24
  have h6 := List.all_eq_true.1 h5 (2 * wp t + rk t) (List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega))
  have h7 : (roleAt (W.pc t i)).testBit (2 * wp t + rk t) = true := role hi hp h24
  rw [show (W.st t i).pc = W.pc t i from rfl, h7, show (2 * wp t + rk t) / 2 = wp t by have := rk_lt t; omega] at h6
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h6
  obtain ⟨⟨⟨p', h8, h8'⟩, w', h9, h9'⟩, h10⟩ := h6
  subst h8' h9'
  refine ⟨⟨barOf (W.pc t i) (wp t), h10⟩, rfl, h8, h9, h24, fun hv hf => ?_⟩
  obtain ⟨id, vn, c, told, e1, e2, e3, e4⟩ := N.rec_bar hl hv hf
  have e5 := val hi hp rfl h24 _ _ h3 (fun _ => rfl)
  have e6 := val hi hp rfl h24 _ _ h4 (fun _ => rfl)
  have e7 : vn = barN (barOf (W.pc t i) (wp t)) := Option.some.inj (e2.symm.trans e6)
  have e8 : id = ⟨barOf (W.pc t i) (wp t), h10⟩ := by
    unfold TState.barId at e1
    rw [e5] at e1
    simp only [Option.bind_eq_bind, Option.bind_some] at e1
    split at e1
    · cases e1; exact Fin.ext (Nat.mod_eq_of_lt (lt_trans h10 (by decide)))
    · cases e1
  subst e8 e7
  have hN : ∀ b, barN b % 2 ^ 32 = barN b ∧ barN b % 2 ^ 32 ≠ 0 ∧ barN b % 2 ^ 32 % 32 = 0 := fun b => by unfold barN; split <;> decide
  have hc : c = barN (barOf (W.pc t i) (wp t)) := by
    unfold Env.barCount at e3
    rw [ite_eq_right (hN _).2.1, ite_eq_left (hN _).2.2, (hN _).1] at e3
    exact (Option.some.inj e3).symm
  subst hc
  have hw : weight (env k d t) = 1 := by unfold weight; rw [W.set.peers]; split <;> rfl
  rw [hw, (hN _).1] at e4
  refine ⟨told.own 2, told.own 3, by rw [e4], by rw [e4]; rfl, by rw [e4]; rfl, by rw [e4]; rfl, ?_⟩
  rw [e4]
  intro st hst e he c' b' hx
  have hst : st ∈ syncEvs (env k d t) (W.st t i) full (barOf (W.pc t i) (wp t)) false told := hst
  simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl <;> simp only [meetEv, Ev.fp, List.mem_singleton] at hx <;> cases hx
  · subst he; simp only [Ev.fp, List.mem_singleton] at hx; cases hx


/-- Who arrives at, and waits on, a named barrier, and when. -/
def barP (W : World k d C) : Plan BW W.E where
  mode w := .bar (barN w.b) (barN w.b)
  arr w m p a := ∃ (t : Thread k) (i : Nat) (v : Val), i < (W.runs t).length ∧ W.Past t i ∧ t.1.val = w.c ∧ W.pc t i ∈ barLs w.b ∧ wp t ∈ barW w.b ∧ m = cntL (barLs w.b) (W.st t) i ∧ p = seatB w.b t ∧ W.H.ev a = .own t (t, i) 2 (bArr w.c w.b v)
  wait w m q := ∃ (t : Thread k) (i j : Nat) (u v : Val) (a : W.E), m = j + 1 ∧ i < (W.runs t).length ∧ W.Past t i ∧ t.1.val = w.c ∧ W.pc t i ∈ barLs w.b ∧ wp t ∈ barW w.b ∧ j = cntL (barLs w.b) (W.st t) i ∧ W.H.ev a = .own t (t, i) 2 (bArr w.c w.b u) ∧ W.H.ev q = .own t (t, i) 3 (bWait w.c w.b u.phase v)

theorem _root_.Lachesis.MegaMoe.line_bar {b : Nat} {p : Nat} (h : p ∈ barLs b) : 24 ≤ p ∧ barI (line p).2 = true ∧ ∀ w ∈ barW b, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → barOf p w = b := by
  have hb : b ∈ [0, 1, 2, 3, 4, 9] := by
    unfold barLs at h; split at h <;> first | decide | cases h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 bars_own b hb) p h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
  refine ⟨h1.1.1, ?_, fun w hw r hr hrole => ?_⟩
  · have := h1.1.2; generalize (line p).2 = i at this ⊢; cases i <;> first | rfl | cases this
  · have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 w hw) r (List.mem_range.2 hr)
    rw [hrole] at h2; simpa using h2

/-- The record of a thread's line at barrier `b`, if it is valid and does not fail. -/
theorem bar_at {t : Thread k} {i : Nat} {b : Fin 16} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i ∈ barLs b) (h2 : wp t ∈ barW b) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) (hf : (W.runs t)[i].fails = false) :
    ∃ u v, (W.runs t)[i].own[2]? = some [bArr t.1 b u] ∧ (W.runs t)[i].own[3]? = some [bWait t.1 b u.phase v] ∧ (W.runs t)[i].own.length = 4 := by
  obtain ⟨h24, hb, h3⟩ := line_bar h1
  obtain ⟨b', h4, -, -, -, h5⟩ := bar_line hi hp hb
  obtain ⟨u, v, -, h6, h7, h8, -⟩ := h5 hv hf
  obtain rfl : b' = b := Fin.ext (h4.trans (h3 _ h2 _ (rk_lt t) (role hi hp h24)))
  exact ⟨u, v, h6, h7, h8⟩

/-- A barrier line that fails has met, and no more. -/
theorem _root_.Lachesis.MegaMoe.Nx.rec_bar_fail {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {b n : Src Nat} (hl : line s.pc = (none, .bar b n .sync)) (hv : Valid e s r s') (hf : r.fails = true) : ∃ x told, r = ⟨[[meetEv e s full x told], [.fail]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hsy : ((BarForm.sync : BarForm Nat) != BarForm.arrive) = true := by decide
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.bind_some, hsy] at h
  obtain ⟨id, h1, vn, h2, c, h3, h⟩ := h
  obtain ⟨h1, -⟩ := meet_full (by fullmask) h
  split at h1
  · exfalso
    simp only [Option.isSome_some, ↓reduceIte] at h1; rw [← h1] at hf
    simp [StepOut.fails, syncEvs, meetEv, barEvs] at hf
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1; exact ⟨_, _, h1.symm⟩

theorem nb_ev {t : Thread k} {s : State} {r : Rec} {μ : Nat} (h : Lies (env k d t) s μ NB r) {st : List (Ev Loc)} (hst : st ∈ r.own) {x : Ev Loc} (hx : x ∈ st) (hne : ∀ l o y, x ≠ .meet l o y) (c : Nat) (b : BarId) : Loc.bar c b ∉ x.fp := fun hm => by
  cases x with
  | acc y =>
    have hm : Loc.bar c b ∈ y.fp := hm
    rcases h.2 st hst y hx with h | h
    · rw [h, List.mem_singleton] at hm; cases hm
    · exact h _ hm c b rfl
  | meet l o y => exact hne _ _ _ rfl
  | _ => cases hm

/-- Whatever is at a barrier's word is an arrival or a wait of the plan. -/
theorem bar_event {e : W.E} {c : Nat} {b : BarId} (hl : W.H.In e (.bar c b)) (hi : ¬W.H.IsInit e) : (∃ m p, (barP W).arr ⟨c, b⟩ m p e) ∨ ∃ m, (barP W).wait ⟨c, b⟩ m e := by
  cases he : W.H.ev e with
  | init l v => exact absurd ⟨l, v, he⟩ hi
  | unit i0 y =>
    exfalso
    obtain ⟨t, n, u, j, rc, b0, x, h1, h2, h3, h4, h5, h6⟩ := unit_pos he
    obtain ⟨hil, hrc⟩ := List.getElem?_eq_some_iff.1 h1
    subst hrc
    have hm : Loc.bar c b ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    have N := W.nx h1
    have hv : Valid (env k d t) (W.st t n) (W.runs t)[n] (W.st t (n + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · exfalso; rw [(N.fails rfl hf).1] at h2; cases h2
    obtain ⟨us, hu, hj⟩ := Option.bind_eq_some_iff.1 h2
    by_cases hb : barI (line (W.pc t n)).2 = true
    · exfalso
      have hp := past_of h3
      obtain ⟨g', b1, n1, f1, hl'⟩ : ∃ g b m f, line (W.st t n).pc = (g, .bar b m f) := by
        generalize hl : line (W.pc t n) = l at hb; obtain ⟨g, i0⟩ := l
        cases i0 <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hb
      cases hf : (W.runs t)[n].fails with
      | true =>
        obtain ⟨x', told, h6⟩ := N.rec_bar_fail (hl'.trans (bar_sync N.lt hl')) hv hf
        rw [h6] at hu; cases hu
      | false =>
        obtain ⟨b', -, -, -, -, h5⟩ := bar_line hil hp hb
        obtain ⟨_, _, h6, -⟩ := h5 hv hf
        rw [h6] at hu; cases hu
    · have hF := footB W.set rfl (Bool.eq_false_iff.2 hb) hv
      rw [h5] at hm
      exact hF.1 us (List.mem_of_getElem? hu) b0 (List.mem_of_getElem? hj) _ hm c b rfl
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos he
    have hm : Loc.bar c b ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hl
    have hxf : x ≠ .fail := by rintro rfl; cases hm
    have hv := valid_of_ev he hxf hr
    have hp := past_of he
    obtain ⟨hil, hrc⟩ := List.getElem?_eq_some_iff.1 hr
    subst hrc
    obtain ⟨st, hst, hn⟩ := Option.bind_eq_some_iff.1 hx
    have hst' := List.mem_of_getElem? hst
    have hn' := List.mem_of_getElem? hn
    have hnm : ∀ l o y, x ≠ .meet l o y := by
      rintro l o y rfl
      obtain ⟨-, rfl, -⟩ := meets_at hr ⟨j, n, hx⟩
      cases List.mem_singleton.1 hm
    by_cases hb : barI (line (W.pc t i)).2 = true
    swap
    · exact absurd hm (nb_ev (footB W.set rfl (Bool.eq_false_iff.2 hb) hv) hst' hn' hnm c b)
    obtain ⟨b', h4, h1, h2, h24, h5⟩ := bar_line hil hp hb
    cases hf : (W.runs t)[i].fails with
    | true =>
      exfalso
      obtain ⟨g', b1, n1, f1, hl'⟩ : ∃ g b n f, line (W.st t i).pc = (g, .bar b n f) := by
        generalize hl : line (W.pc t i) = l at hb; obtain ⟨g, i0⟩ := l
        cases i0 <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hb
      have hl2 := bar_sync (W.nx hr).lt hl'
      obtain ⟨x', told, h6⟩ := (W.nx hr).rec_bar_fail (hl'.trans hl2) hv hf
      rw [h6] at hst'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst'
      rcases hst' with rfl | rfl <;> rw [List.mem_singleton] at hn'
      · exact hnm _ _ _ hn'
      · exact hxf hn'
    | false =>
      obtain ⟨u, v, -, g2, g3, g4, g5⟩ := h5 hv hf
      have hj : j < 4 := by rw [← g4]; exact (List.getElem?_eq_some_iff.1 hst).1
      have hcase : j < 2 ∨ j = 2 ∨ j = 3 := by omega
      rcases hcase with hj | rfl | rfl
      · exact absurd hm (g5 st (by rw [List.mem_iff_getElem?]; exact ⟨j, by rw [List.getElem?_take]; simp [hj, hst]⟩) x hn' c b)
      · rw [g2] at hst; cases hst
        cases n with
        | succ n => simp at hn
        | zero =>
          cases hn
          rw [Ev.fp, List.mem_singleton] at hm; cases hm
          exact .inl ⟨_, _, t, i, u, hil, hp, rfl, h1, h2, rfl, rfl, he⟩
      · rw [g3] at hst; cases hst
        cases n with
        | succ n => simp at hn
        | zero =>
          cases hn
          rw [Ev.fp, List.mem_singleton] at hm; cases hm
          obtain ⟨a, ha⟩ : ∃ a, W.H.ev a = .own t (t, i) 2 (bArr t.1 b u) :=
            W.back he (.inr ⟨rfl, by decide⟩) (z := bArr t.1 b u) (j := 0) (own_of hr |>.2 (by rw [g2]; rfl))
          exact .inr ⟨_, t, i, _, u, v, a, rfl, hil, hp, rfl, h1, h2, rfl, ha, he⟩

theorem bar_init {c : Nat} {b : BarId} : ∀ e, ¬W.H.IsInit e → W.H.In e (.bar c b) → ∃ z, W.H.IsInit z ∧ W.H.In z (.bar c b) := by
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => ¬W.H.IsInit e → W.H.In e (.bar c b) → ∃ z, W.H.IsInit z ∧ W.H.In z (.bar c b)) (fun e ih hi hl => ?_) e
  have hr : W.H.Reads e := by
    rcases bar_event hl hi with ⟨m, p, t, i, v, -, -, -, -, -, -, -, D⟩ | ⟨m, t, i, j, u, v, a, -, -, -, -, -, -, -, -, D⟩ <;> simp [Exec.Reads, Exec.acc?, D, Op.reads]
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total e _ hr hl
  by_cases h : W.H.IsInit w
  · exact ⟨w, h, (W.ha.wf.rf_wf _ _ _ hw).2.2.1⟩
  · exact ih w (.single (.inr (.inr ⟨_, hw⟩))) h h (W.ha.wf.rf_wf _ _ _ hw).2.2.1

theorem bar_word {e : W.E} {c : Nat} {b : BarId} (hl : W.H.In e (.bar c b)) (hi : ¬W.H.IsInit e) : ∃ z, (barP W).Word W.H ⟨c, b⟩ z := by
  obtain ⟨z0, ⟨l, v, hz⟩, hzl⟩ := bar_init e hi hl
  obtain rfl : l = .bar c b := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hzl
  have in_z {l : Loc} : W.H.In z0 l ↔ l = .bar c b := by simp [Exec.In, Exec.fp, hz]
  have one {a : W.E} (hi : ¬W.H.IsInit a) (h : W.H.In a (.bar c b)) : W.H.SameFp a z0 ∧ W.H.obj a := by
    rcases bar_event h hi with ⟨m, p, t, i, v, -, -, -, -, -, -, -, D⟩ | ⟨m, t, i, j, u, v, a, -, -, -, -, -, -, -, -, D⟩ <;> exact ⟨fun l => by rw [in_z]; simp [Exec.In, Exec.fp, D, Ev.fp], by simp [Exec.obj, Exec.acc?, D, Op.obj, Upd.obj, Cond.obj]⟩
  have arr {a : W.E} (h : (barP W).Arr ⟨c, b⟩ a) : ¬W.H.IsInit a ∧ W.H.In a (.bar c b) := by
    obtain ⟨m, p, t, i, v, -, -, -, -, -, -, -, D⟩ := h
    exact ⟨not_init_own D, by simp [Exec.In, Exec.fp, D, Ev.fp]⟩
  refine ⟨z0, ⟨_, hzl⟩, by simp [Exec.Writes, hz], by simp [Exec.Reads, Exec.acc?, hz], ?_, ?_, fun b _ _ _ _ => .inl ⟨_, _, hz⟩, fun a h => (one (arr h).1 (arr h).2).1, ?_, ?_⟩
  · change _ = Val.bar ⟨[], _, _, _⟩
    simp [Exec.wv, hz, W.he.initial_value hz, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro a ha ⟨l, h1, h2⟩ _
    rw [in_z] at h2; subst h2
    by_cases hi : W.H.IsInit a
    · obtain ⟨l', v', ha'⟩ := hi
      obtain rfl : l' = .bar c b := by simpa [Exec.In, Exec.fp, ha', eq_comm] using h1
      obtain ⟨name, inj, -, hn, -⟩ := id W.he
      refine .inr (.inl (inj ?_))
      have key {e : W.E} {v : Val} (h : W.H.ev e = .init (.bar c b) v) : name e = .init (.bar c b) := by
        have h1 := hn e; rw [h] at h1
        cases h2 : name e with
        | init l => rw [h2] at h1; simp [Prog.evAt, Event.mapE] at h1; rw [h1.1]
        | own t i k j => rw [h2] at h1; simp only [Prog.evAt, Option.map_eq_some_iff] at h1; obtain ⟨_, -, h1⟩ := h1; cases h1
        | unit t n u j => rw [h2] at h1; simp [Prog.evAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Event.mapE] at h1
      rw [key ha', key hz]
    · rcases bar_event h1 hi with ⟨m, p, h⟩ | ⟨m, t, i, j, u, v, a, -, -, -, -, -, -, -, -, D⟩
      · exact .inr (.inr ⟨m, p, h⟩)
      · simp [Exec.Writes, Exec.acc?, D, Op.writes] at ha
  · rintro q ⟨m, t, i, j, u, v, a, -, -, -, -, -, -, -, -, D⟩
    exact (one (not_init_own D) (by simp [Exec.In, Exec.fp, D, Ev.fp])).1
  · intro a h b' hr _ hf hi
    obtain ⟨h1, h2⟩ := one (arr h).1 (arr h).2
    obtain ⟨h3, h4⟩ := one hi ((hf _).2 (in_z.2 rfl))
    exact .inr ⟨h2, h4, fun l => (h1 l).trans (h3 l).symm⟩

theorem seatB_inj {b : Fin 16} {t u : Thread k} (hc : t.1.val = u.1.val) (ht : wp t ∈ barW b) (hu : wp u ∈ barW b) (h : seatB b t = seatB b u) : t = u := by
  unfold seatB at h
  have h1 := ln_lt t; have h2 := ln_lt u
  refine thr_ext hc ?_ (by omega)
  have h3 : (barW b).idxOf (wp t) = (barW b).idxOf (wp u) := by omega
  exact (List.idxOf_inj ht).1 h3

theorem bar_back {t : Thread k} {i : Nat} {b : Fin 16} {q : W.E} {j n : Nat} {y : Ev Loc} (hq : W.H.ev q = .own t (t, i) j y) (h1 : wp t ∈ barW b) (hc : cntL (barLs b) (W.st t) i = n + 1) : ∃ i' < i, ∃ (u v : Val) (a q' : W.E), W.H.ev a = .own t (t, i') 2 (bArr t.1 b u) ∧ W.H.ev q' = .own t (t, i') 3 (bWait t.1 b u.phase v) ∧ (barP W).wait ⟨t.1, b⟩ (n + 1) q' := by
  have hp := past_of hq
  obtain ⟨i0, _, rc, h, hr, -⟩ := own_pos hq
  cases h
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨i', h2, h3, h4⟩ := cntL_last hc
  have hi' : i' < (W.runs t).length := by omega
  have hr' := List.getElem?_eq_getElem hi'
  have hd : W.Done t i' := hp i' h2
  have hf := W.all_good hr' (by obtain ⟨-, hb, -⟩ := line_bar h3; change (line (W.st t i').pc).2.mask.isSome; generalize (line (W.st t i').pc).2 = l at hb; cases l <;> first | rfl | cases hb) hd (hp.mono h2.le)
  have hv : Valid (env k d t) (W.st t i') (W.runs t)[i'] (W.st t (i' + 1)) := by
    have N := W.nx hr'
    rcases N.next with hv | hf'
    · exact hv
    · exfalso; rw [(N.fails rfl hf').1] at hf; cases hf
  obtain ⟨u, v, g2, g3, -⟩ := bar_at hi' (hp.mono h2.le) h3 h1 hv hf
  obtain ⟨a, ha⟩ := hd ((own_of hr').2 (by rw [g2]; rfl) : ownAt W.runs t i' 2 0 = some (bArr t.1 b u))
  obtain ⟨q', hq'⟩ := hd ((own_of hr').2 (by rw [g3]; rfl) : ownAt W.runs t i' 3 0 = some (bWait t.1 b u.phase v))
  exact ⟨i', h2, u, v, a, q', ha, hq', t, i', n, u, v, a, rfl, hi', hp.mono h2.le, rfl, h3, h1, h4.symm, ha, hq'⟩

/-- A record with an event past the meeting has the barrier's two. -/
theorem bar_stage {t : Thread k} {i j : Nat} {b : Fin 16} {e : W.E} {x : Ev Loc} (D : W.H.ev e = .own t (t, i) j x) (hj : 2 ≤ j) (h1 : W.pc t i ∈ barLs b) (hw : wp t ∈ barW b) (hx : x ≠ .fail) : ∃ rc, (W.runs t)[i]? = some rc ∧ ∃ u v, rc.own[2]? = some [bArr t.1 b u] ∧ rc.own[3]? = some [bWait t.1 b u.phase v] := by
  obtain ⟨_, n, rc, e, hr, hn⟩ := own_pos D
  cases e
  have hv := valid_of_ev D hx hr
  have hp := past_of D
  obtain ⟨hil, hrc⟩ := List.getElem?_eq_some_iff.1 hr
  subst hrc
  obtain ⟨-, hb, -⟩ := line_bar h1
  cases hf : (W.runs t)[i].fails with
  | false =>
    obtain ⟨u, v, h2, h3, -⟩ := bar_at hil hp h1 hw hv hf
    exact ⟨_, hr, u, v, h2, h3⟩
  | true =>
    exfalso
    obtain ⟨g', b1, n1, f1, hl'⟩ : ∃ g b n f, line (W.st t i).pc = (g, .bar b n f) := by
      change barI (line (W.st t i).pc).2 = true at hb
      generalize line (W.st t i).pc = l at hb; obtain ⟨g, i0⟩ := l
      cases i0 <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hb
    obtain ⟨x', told, h6⟩ := (W.nx hr).rec_bar_fail (hl'.trans (bar_sync (W.nx hr).lt hl')) hv hf
    rw [h6] at hn
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm] at hn; simp at hn

theorem bar_rules (W : World k d C) : (barP W).Rules W.H where
  finite := W.he.finite_noninitial
  valid w := by change 0 < barN w.b; unfold barN; split <;> decide
  word w h := by
    obtain ⟨c, b⟩ := w
    obtain ⟨e, ⟨m, p, t, i, v, -, -, -, -, -, -, -, D⟩ | ⟨m, t, i, j, u, v, a, -, -, -, -, -, -, -, -, D⟩⟩ := h <;>
      exact bar_word (e := e) (by simp [Exec.In, Exec.fp, D, Ev.fp]) (not_init_own D)
  bounds {w m p a} h := by
    obtain ⟨t, i, v, -, -, -, h1, hw, -, rfl, -⟩ := h
    change seatB w.b t < barN w.b
    have h2 : (barW w.b).idxOf (wp t) < (barW w.b).length := List.idxOf_lt_length_iff.2 hw
    have h3 : 32 * (barW w.b).length ≤ barN w.b := by unfold barW barN; split <;> split <;> simp_all
    have := ln_lt t
    unfold seatB; omega
  unique {w m p a b} h h' := by
    obtain ⟨t, i, v, hi, hp, hc, h1, hw, hm, hs, D⟩ := h
    obtain ⟨t', i', v', hi', hp', hc', h1', hw', hm', hs', D'⟩ := h'
    obtain rfl := seatB_inj (hc.trans hc'.symm) hw hw' (hs.symm.trans hs')
    obtain rfl := cntL_inj h1 h1' (hm.symm.trans hm')
    obtain ⟨rc, hr, _, _, h2, -⟩ := bar_stage D le_rfl h1 hw (by simp)
    exact own_one hr h2 D D'
  seat {w m p j r a} h h' := by
    obtain ⟨t, i, v, hi, hp, hc, h1, hw, hm, hs, D⟩ := h
    obtain ⟨t', i', v', hi', hp', hc', h1', hw', hm', hs', D'⟩ := h'
    cases D.symm.trans D'
    exact ⟨hm.trans hm'.symm, hs.trans hs'.symm⟩
  update {w m p a} h := by
    obtain ⟨t, i, v, -, -, -, -, -, -, -, D⟩ := h
    exact ⟨.thread, .release, .cta, none, v, by simp [Exec.acc?, D]; rfl, trivial⟩
  test {w m q} h := by
    obtain ⟨t, i, j, u, v, a, rfl, hi, hp, hc, h1, hw, hj, ha, hq⟩ := h
    refine .inr ⟨rfl, j, _, a, rfl, ⟨t, i, u, hi, hp, hc, h1, hw, hj, rfl, ha⟩, ?_, ?_⟩
    · exact W.ha.base_cause (path ha hq (.inr ⟨rfl, by decide⟩) (by simp [Exec.tcgen05, ha]) (by simp [Exec.tcgen05, hq])) (proxy_own ha (by simp)) (proxy_own hq (by simp))
    · exact ⟨t, (t, i), 3, [.bar w.c w.b], .acquire, .cta, v, by rw [hq]; simp [Exec.rv, Exec.acc?, ha, Op.rv?]⟩
  reuse {w m p a} h E1 := by
    obtain ⟨t, i, v, hi, hp, hc, h1, hw, hm, hs, D⟩ := h
    obtain ⟨i', h2, u, v', a', q', ha, hq', h3⟩ := bar_back D hw hm.symm
    obtain ⟨c, b⟩ := w
    cases hc
    exact ⟨q', h3, holds_ hq' D h2 (.inl ⟨rfl, _, _, _, _, _, rfl⟩)⟩
  floor {w j q} _ h := by cases h
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.bar_rules
