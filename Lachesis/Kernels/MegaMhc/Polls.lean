import Kernels.MegaMhc.Counters

/-! # What a poll of a counter has seen

A token of Mix and a ticket of Norm begin with a wait for their tile's counter to be zero. The thread's own block has registered there before its first barrier, so a zero shows every arrival, registration and the subtraction of the launch, each synchronizing where it releases (`Ways.Asks.arrived`, `Ways.Asks.heard`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The counter that a leg waits for. -/
def Tag.asks : Tag → Option Which
  | .tok .. => some .ofMix
  | .tick .. => some .ofNorm
  | _ => none
/-- A line that waits for a word to be zero, acquiring at `.gpu` scope. -/
def polls : Instr Nat → Bool
  | .spin (.strong .acquire .gpu) (.sp .global) 4 d _ [(.setp .ne 32 false, p, [.reg d', .imm 0])] p' true => decide (p ≠ d ∧ d = d' ∧ p = p')
  | _ => false
noncomputable def Item.asked (it : Item) : Option (Nat × Term × Option Term × Bool × Bool) := match it.place with
  | some (.gl false n a) => bif isCount a then some (n, a, it.args.head?, it.on.isNone, polls (lines it.pc).2) else none
  | _ => none

set_option maxRecDepth 100000 in
theorem asks_all : (Tag.all.all fun t => decide (t.log.items.filterMap Item.asked = t.asks.toList.map fun c => (4, (Glo.count c).term, some (Glo.count c).term, true, true))) = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- It is the first line of the leg that touches a buffer. -/
theorem asks_first : (Tag.all.all fun t => t.asks.isNone || t.log.items.all fun it => !it.asked.isSome || t.log.items.all fun it' => match it'.place with
    | some (.gl _ _ a') => isCount a' || Nat.blt it.o it'.o
    | some .scale => Nat.blt it.o it'.o
    | _ => true) = true := by decide +kernel

theorem Item.asked_of {it : Item} {n : Nat} {a : Term} {b : Option Term} {c d : Bool} (h : it.asked = some (n, a, b, c, d)) : it.place = some (.gl false n a) ∧ it.args.head? = b ∧ it.on.isNone = c ∧ polls (lines it.pc).2 = d := by
  unfold Item.asked at h
  split at h
  · next n a hp =>
    cases hb : isCount a <;> rw [hb] at h <;> simp only [Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, h1, h2, h3⟩ := h; exact ⟨hp, h1, h2, h3⟩
  · cases h

theorem Tag.item_asks {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {n : Nat} {c : Which} (hp : it.place = some (.gl false n (Glo.count c).term)) :
    ∃ c', t.asks = some c' ∧ (Glo.count c').term = (Glo.count c).term ∧ it.asked = some (4, (Glo.count c').term, some (Glo.count c').term, true, true) := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 asks_all t (Tag.mem_all t h))
  have h2 : it.asked = some (n, (Glo.count c).term, it.args.head?, it.on.isNone, polls (lines it.pc).2) := by unfold Item.asked; rw [hp]; rfl
  have h3 := List.mem_filterMap.2 ⟨it, hi, h2⟩
  rw [h1] at h3
  cases hc : t.asks with
  | none => rw [hc] at h3; cases h3
  | some c' =>
    rw [hc] at h3
    have h3 := List.mem_singleton.1 h3
    exact ⟨c', rfl, (congrArg (·.2.1) h3).symm, h2.trans (congrArg some h3)⟩

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The step that waits for a counter: the item `it` of the thread's leg `j`. -/
structure Ways.Asks (u : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (c : Which) : Prop where
  tag : W.tag u j = some x
  asks : x.1.asks = some c
  item : it ∈ x.1.log.items
  line : it.asked = some (4, (Glo.count c).term, some (Glo.count c).term, true, true)

variable {W} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {c : Which}

theorem Ways.Asks.counts (h : W.Asks u j x it c) : Counts (W.who u) (j + (W.who u).skip) x false (c.word (W.who u) x.2) := by
  have hw := Who.at_of (W.fits u).w h.tag
  have hg : (false, 4, Glo.count c) ∈ x.1.heap := by
    have := h.asks
    obtain ⟨t, a⟩ := x
    cases t <;> simp only [Tag.asks, reduceCtorEq, Option.some.injEq] at this <;> subst this <;> simp [Tag.heap]
  obtain ⟨m, v, h1, h2, h3, -⟩ := HeapUse.counts hw (HeapUse.line (rows := 0) (v := 0) hg rfl (by norm_num) rfl rfl)
  have : (Glo.count c).off (W.who u) x.2 = 128 * c.word (W.who u) x.2 := rfl
  obtain rfl : c.word (W.who u) x.2 = m := by omega
  exact h1

/-- What it records. -/
theorem Ways.Asks.record (h : W.Asks u j x it c) {r : Rec} (hr : (X.all u)[W.base u j + it.o]? = some r) (hh : X.Here u (W.base u j + it.o)) :
    ∃ v v', r = ⟨[[.acc ⟨glw ⟨S, u.1⟩ .counters (128 * c.word (W.who u) x.2) 4, .read (.strong .acquire .gpu) (.test zero) v⟩], [.acc ⟨glw ⟨S, u.1⟩ .counters (128 * c.word (W.who u) x.2) 4, .read (.strong .acquire .gpu) (.wait zero) v'⟩]], []⟩ := by
  have f := W.fits u
  have H := X.setup u.1
  obtain ⟨hp, hargs, hon, hby⟩ := Item.asked_of h.line
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have I := (W.leg u h.tag (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it h.item le_rfl hi
  have A := I.at_ (W.coded u) ((W.tape u).next hr) (Option.isNone_iff_eq_none.1 hon)
  have hg : (false, 4, Glo.count c) ∈ x.1.heap := by
    have := h.asks
    obtain ⟨t, a⟩ := x
    cases t <;> simp only [Tag.asks, reduceCtorEq, Option.some.injEq] at this <;> subst this <;> simp [Tag.heap]
  obtain ⟨hf, hb⟩ := heap_range f (Who.at_of f.w h.tag) hg
  rw [W.rows_eq] at hb
  have hm : (Buf.counters.addr (Job.ℓ ⟨S, u.1⟩) + 128 * c.word (W.who u) x.2) % 4 = 0 := H.multiple (b := .counters) rfl (by omega)
  obtain ⟨ts, hts⟩ : ∃ ts, it.args = (Glo.count c).term :: ts := by
    cases ha : it.args with
    | nil => rw [ha] at hargs; cases hargs
    | cons t ts => rw [ha] at hargs; cases hargs; exact ⟨ts, rfl⟩
  rw [hts, List.map_cons, Term.eval_given (fun v hv => W.val_low u h.tag hv) (Glo.given _), Glo.eval H (W.words u) f hf hb] at A
  generalize (lines it.pc).2 = l at A hby
  unfold polls at hby
  split at hby
  · obtain ⟨hne, rfl, rfl⟩ := of_decide_eq_true hby
    obtain ⟨v, v', _, e, -⟩ := A.spin_global H hne hb hm
    exact ⟨v, v', e⟩
  · cases hby

/-- An event of that line. -/
theorem On.own {q : X.E} {i k m : Nat} {cnd : Use .thread} {v : Val} (h : X.H.ev q = .own u (u, i) k (.acc ⟨glw ⟨S, u.1⟩ .counters (128 * m) 4, .read (.strong .acquire .gpu) cnd v⟩)) : On X m q where
  scope := by simp [Exec.scope?, Exec.acc?, h, Op.mapR, Op.scope?]
  gen := proxy_own h (by simp)
  fp := (Exec.fp_own h).trans (glw_byte X _ _)
  far := fun i a he => by rw [h] at he; cases he
  plain := ⟨by simp [Exec.tcgen05, h], by simp [Exec.issueOf, h]⟩
  at_ := ⟨u, by simp [Exec.thOf, h], Exec.address_own h⟩

/-- **A wait for the counter `m` that is over**: the event `q` of the thread's step `i`, which read zero. -/
def Ways.Asked (_ : Ways X) (u : Threads S) (i m : Nat) (q : X.E) : Prop :=
  X.H.ev q = .own u (u, i) 1 (.acc ⟨glw ⟨S, u.1⟩ .counters (128 * m) 4, .read (.strong .acquire .gpu) (.wait zero) (.num 0)⟩)

/-- What reads the word whole reads what the additions make it. -/
theorem Ways.count_reader {m : Nat} (hm : m < 32768) {q : X.E} (hq : On X m q) (rd : X.H.Reads q) : Reader X.H (cntw S m) (W.adders m) 0 q :=
  .host rd hq.fp (fun a ha => by obtain ⟨κ, p, h⟩ := W.mem_adders.1 ha; exact (h.on.strong hq).atomic)
    (fun w l ww hl iw => by by_cases hi : X.H.IsInit w; exacts [.inr hi, .inl (W.mem_adders.2 (W.count_write hi ww hl iw))])
    (fun w l h1 h2 h3 => count_init X hm h1 h2 h3) X.ha

theorem Ways.Asks.word_lt (h : W.Asks u j x it c) : c.word (W.who u) x.2 < 32768 := by
  have hr := (W.fits u).rows
  have h1 := h.counts
  generalize c.word (W.who u) x.2 = m at h1
  cases h1 with
  | ofMix n hn => have := token_lt' hn; omega
  | ofNorm n hw hj hf hx =>
    have := of_decide_eq_true (Bool.and_eq_true_iff.1 hf).2
    unfold Who.tasks at this; omega

/-- **A thread past the wait has read a zero.** -/
theorem Ways.Asks.asked (h : W.Asks u j x it c) {e : X.E} {i k : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) (hi : W.base u j + it.o < i) : ∃ q, W.Asked u (W.base u j + it.o) (c.word (W.who u) x.2) q := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  have hr' := List.getElem?_eq_getElem (hi.trans hl)
  obtain ⟨v, v', e1⟩ := h.record hr' ((Run.here he).mono hi.le)
  obtain ⟨q, hq⟩ := X.back he (.inl hi) (k'' := 1) (j := 0) (by unfold ownAt; rw [hr', e1]; rfl)
  refine ⟨q, ?_⟩
  have R := W.count_reader h.word_lt (On.own hq) (by simp [Exec.Reads, Exec.acc?, hq, Op.mapR, Op.reads])
  have h1 := R.value (W.count_tally h.word_lt) X.ha
  have h2 := X.ha.blocks_answers hq rfl
  rw [show X.H.rv q = v' by simp [Exec.rv, Exec.acc?, hq, Op.rv?]] at h1
  obtain ⟨n, hn⟩ : ∃ n, ∑ a ∈ seen X.H (W.adders (c.word (W.who u) x.2)) q, W.adding (c.word (W.who u) x.2) a = n := ⟨_, rfl⟩
  rw [hn] at h1
  subst h1
  have h3 : (0 + n) % 2 ^ 32 = 0 := by
    simp only [Op.answers, zero_eval, beq_iff_eq, Option.some.injEq] at h2
    omega
  rw [h3] at hq
  exact hq

/-- **The block has registered** at the counter it waits for, before its first barrier. -/
theorem Ways.Asks.registered (h : W.Asks u j x it c) (hs : x.2.tk < 2 ^ 24) :
    ∃ (v : Threads S) (j' : Nat) (a : Spot) (o : Nat) (c' : Which), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ j' + (W.who v).skip ≤ 5 ∧ W.Counting v j' a o c' ∧ c'.red = false ∧ c'.word (W.who v) a = c.word (W.who u) x.2 ∧ (W.who v).seat a c' < ones (rowsAt S u.1) (c.word (W.who u) x.2) := by
  have f := W.fits u
  have hr := f.rows
  have hb := f.b
  have rows : ∀ v : Threads S, v.1 = u.1 → (W.who v).rows = (W.who u).rows := fun v hv => by rw [W.rows_eq, W.rows_eq, hv]
  have fin : ∀ {g n : Nat}, g % 148 = (W.who u).b → g < 2 ^ 21 → n ≤ 5 →
      (∀ v : Who, v.rows = (W.who u).rows → v.head + 113664 * (g / 113664) = g → ∃ a o c', v.Told a n o c' ∧ c'.word v a = c.word (W.who u) x.2 ∧ c'.red = false ∧ c' ≠ .mix ∧ c' ≠ .norm) →
      ∃ (v : Threads S) (j' : Nat) (a : Spot) (o : Nat) (c' : Which), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ j' + (W.who v).skip ≤ 5 ∧ W.Counting v j' a o c' ∧ c'.red = false ∧ c'.word (W.who v) a = c.word (W.who u) x.2 ∧ (W.who v).seat a c' < ones (rowsAt S u.1) (c.word (W.who u) x.2) := by
    intro g n h1 h2 h4 h5
    obtain ⟨v, e1, e2, e3, e4⟩ := W.thread u.1 (b := (W.who u).b) (w := g / 148 % 768 / 32) (l := g / 148 % 32) hb (by omega) (by omega)
    obtain ⟨a, o, c', h6, h7, h3⟩ := h5 (W.who v) (rows v e1) (by unfold Who.head Who.tid; rw [e2, e3, e4]; omega)
    obtain ⟨j', a', h8, h9, h10, h11⟩ := W.counting_of h6
    refine ⟨v, j', a', o, _, e1, ?_, by omega, h9, h3.1, h10.trans h7, ?_⟩
    · rw [← W.isB, ← W.isB, e2]
    · have h12 := h6.tile (W.fits v)
      rw [h11, rowsAt_eq, ← W.rows_eq, ← rows v e1, ← h7]
      exact lt_of_le_of_ne h12.2.1 fun e => (h12.2.2.1.1 e).elim h3.2.1 h3.2.2
  have h1 := h.counts
  generalize c.word (W.who u) x.2 = m at h1 fin ⊢
  cases h1 with
  | ofMix n hn hw hj hx =>
    have ht := token_lt' hn
    unfold Who.token at ht
    have em : 16384 + (W.who u).token n / 64 = 16384 + ((W.who u).b + 148 * n) / 16 := by
      have e : ∀ g i, i < 4 → (4 * g + i) / 64 = g / 16 := by omega
      unfold Who.token
      rw [show 4 * (W.who u).b + ((W.who u).w - 16) + 592 * n = 4 * ((W.who u).b + 148 * n) + ((W.who u).w - 16) by omega, e _ _ (by omega)]
    rw [em] at fin ⊢
    refine fin (g := (W.who u).b + 148 * n) (n := 3) (by omega) (by omega) (by omega) fun v e1 e2 => ⟨⟨⟨0, 0, 0, 0⟩, 0⟩, _, _, .mixR (((W.who u).b + 148 * n) / 113664) (by unfold Who.mixes; omega), ?_, rfl, nofun, nofun⟩
    simp only [Which.word, e2]
  | ofNorm n hw hj hf hx =>
    have ht := of_decide_eq_true (Bool.and_eq_true_iff.1 hf).2
    rw [hx] at hs
    generalize (W.who u).tk n = k at hs ht fin ⊢
    have ek : (W.who u).task k = 4 * ((W.who u).b + 148 * (k / 4)) + k % 4 := by unfold Who.task; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have em : (W.who u).task k / 3 / 32 = ((W.who u).b + 148 * (k / 4)) / 24 := by
      have e : ∀ g i, i < 4 → (4 * g + i) / 3 / 32 = g / 24 := by omega
      rw [ek, e _ _ (Nat.mod_lt _ (by norm_num))]
    rw [ek] at ht
    unfold Who.tasks at ht
    rw [em] at fin ⊢
    refine fin (g := (W.who u).b + 148 * (k / 4)) (n := 5) (by omega) (by omega) (by omega) fun v e1 e2 => ⟨⟨⟨0, 0, 0, 0⟩, 0⟩, _, _, .normR (((W.who u).b + 148 * (k / 4)) / 113664) (by unfold Who.norms Who.tasks; omega) _ rfl, ?_, rfl, nofun, nofun⟩
    simp only [Which.word, e2]

/-- A line that waits comes after the thread's first block barrier and its waits for other launches. -/
theorem Ways.Asks.late (h : W.Asks u j x it c) : W.gate u < W.base u j + it.o ∧ W.clear u ≤ W.base u j + it.o := by
  have h1 : 7 ≤ j + (W.who u).skip := by
    have h0 := h.counts
    generalize c.word (W.who u) x.2 = m at h0
    cases h0 with
    | ofMix n hn hw hj => omega
    | ofNorm n hw hj => unfold Who.tickAt at hj; split_ifs at hj <;> omega
  have hs := W.skip_le u
  obtain ⟨y, hy⟩ := W.tag_whole u h.tag (i := 6 - (W.who u).skip) (by omega)
  have h2 := W.base_next u hy
  have h3 : W.base u (6 - (W.who u).skip + 1) ≤ W.base u j := Route.base_mono _ (by omega)
  have h4 : W.base u (2 - (W.who u).skip) ≤ W.base u j := Route.base_mono _ (by omega)
  have h5 := W.kept_len u hy
  unfold Ways.gate Ways.clear
  omega

/-- **A wait that has read zero has heard every seat**: each arrival, registration and the subtraction of its launch at that counter is there, observed, and synchronizes with it where it releases. -/
theorem Ways.Asks.arrived (h : W.Asks u j x it c) (hs : x.2.tk < 2 ^ 24) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (c.word (W.who u) x.2) q) {p : Nat} (hp : p ≤ ones (rowsAt S u.1) (c.word (W.who u) x.2)) :
    ∃ e, W.Fills u.1 (c.word (W.who u) x.2) p e ∧ X.H.Before e q ∧ X.H.Obs e q ∧ (X.H.rel e → X.H.Sync e q) := by
  obtain ⟨hg, hc⟩ := h.late
  unfold Ways.Asked at hq
  have O := On.own hq
  obtain ⟨g1, g2, g3, g4, -⟩ := poll hq
  obtain ⟨v, j', a, o, c', h1, h2, h3, h4, h5, h6, h7⟩ := h.registered hs
  -- the registration
  obtain ⟨q0, k0, y0, h8, h9, h10⟩ := W.opened hq hg
  obtain ⟨⟨h11, h12⟩, h13⟩ := h10 v h1 h2
  have hlt : W.base v j' + o < W.gate v := by
    obtain ⟨t, ht, -, ho⟩ := h4.within
    have e1 := W.base_next v ht
    have e2 : W.base v (j' + 1) ≤ W.gate v := Route.base_mono _ (by omega)
    change o < _ at ho; simp only at e1; omega
  obtain ⟨e, F, hf⟩ := h4.there (hlt.trans_le h11) (h12.mono hlt)
  have hκ : v.1.val = u.1.val := congrArg Fin.val h1
  rw [h6, hκ] at F
  have reg : e ≠ q ∧ X.H.Cause e q := by
    obtain ⟨u', i', red, hu', ha'⟩ := F.add
    have hb : X.H.BasePath e q := by
      obtain ⟨r, -, hr, -⟩ := Run.own_pos hf.step.choose_spec.choose_spec.choose_spec
      have hR := h4.record hr (h12.mono hlt.le)
      rw [h5] at hR
      have := hR.add hr hf (h4.only (by rw [h6, hκ]; exact F)).2
      cases this with
      | own hown =>
        exact (h13 hown hlt (by simp [Exec.tcgen05, hown])).trans (Run.path h8 hq (.inl hg) (.inl h9) (.inl (by simp [Exec.tcgen05, hq])))
    obtain ⟨s, hsm⟩ := cnt_address X
    obtain ⟨_, -, a1⟩ := F.on.at_
    obtain ⟨_, -, a2⟩ := O.at_
    exact ⟨X.ha.base_ne hb, X.ha.base_cause hb F.on.gen O.gen (by rw [a1, a2, hsm, hsm])⟩
  obtain ⟨e', F', b1, b2⟩ := (W.balance h.word_lt).arrived X.ha (W.count_reader h.word_lt O g1) g2 g3 F h7 (.inl reg)
    (fun i hi p a ha p' hp' => let ⟨b, h1, h2⟩ := W.before_whole ha hi (.inl ⟨_, _, hq⟩) hc O p' hp'; ⟨b, h1, .inl h2⟩) (by simp [Exec.rv, Exec.acc?, hq, Op.rv?]) p hp
  obtain ⟨b3, b4⟩ := b2 (F'.on.strong O)
  exact ⟨e', F', b1, b3, b4⟩

/-- **What a wait has heard**, by the line: each step that adds to its counter in its launch is there, before it, and one that releases is followed by it in causality. -/
theorem Ways.Asks.heard (h : W.Asks u j x it c) (hs : x.2.tk < 2 ^ 24) {q : X.E} (hq : W.Asked u (W.base u j + it.o) (c.word (W.who u) x.2) q)
    {v : Threads S} {j' : Nat} {a : Spot} {o : Nat} {c' : Which} (hv : v.1 = u.1) (hc : W.Counting v j' a o c') (hw : c'.word (W.who v) a = c.word (W.who u) x.2) :
    ∃ e, X.From e v (W.base v j' + o) ∧ X.H.Before e q ∧ X.H.Obs e q ∧ (c'.red = true → X.H.Sync e q ∧ X.H.BasePath e q) := by
  have h1 := (hc.told.tile (W.fits v)).2.1
  have hq' := hq
  unfold Ways.Asked at hq'
  have hκ : v.1.val = u.1.val := congrArg Fin.val hv
  obtain ⟨e, F, b1, b2, b3⟩ := h.arrived hs hq (p := (W.who v).seat a c') (by rw [← hw, ← hκ, rowsAt_eq, ← W.rows_eq]; exact h1)
  rw [← hw, ← hκ] at F
  obtain ⟨h2, h3⟩ := hc.only F
  refine ⟨e, h2, b1, b2, fun hr => ?_⟩
  obtain ⟨i0, k, z, h4⟩ := h2.step
  obtain ⟨r, -, hr', -⟩ := Run.own_pos h4
  have hR := (hc.record hr' (Run.here h4)).add hr' h2 h3
  have h5 := b3 (hR.adds.2.2.2.2.2 hr)
  refine ⟨h5, h5.base ?_ ?_⟩
  · rw [hr] at hR; cases hR with | unit _ h => simp [Exec.IsRestrictedFence, h]
  · simp [Exec.IsRestrictedFence, hq']
end
end Lachesis.MegaMhc
