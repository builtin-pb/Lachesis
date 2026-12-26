import Kernels.MegaMoeEightGpus.Ranks.Board

/-!
# What ranks that announce to one another know

In every call each rank announces an amount to each word of every rank (`announce`) and waits at its own words until all have (`poll`); it does its work, tells each rank that it has done what it does in that rank's memory (`done`), so that the other can go on (`fetch`); it sets its words back (`clear`; several threads may store the same 0), and meets the others at a barrier: it tells each that it leaves the call (`leave`) and waits until all have told it (`wait`). `Ranks.Alone` is what one rank's launch must show alone, whatever the others do; `Ranks.good` then gives the rounds of all words, for any number of ranks, words and calls. So a rank that has seen all announcements has seen the right total, and whatever a rank did before it announced comes before what the others do after; and nobody announces too early for the next call or clears too late. -/

namespace Lachesis.Exec

open Classical Finset

variable {I : Ids} {E Q P : Type} {G : Exec I E} {R : ℕ}

/-- The words by kind, and who adds to each: every rank to a total and to a word of the barrier; to a word `ready d s` its owner (`false`) and rank `s`. -/
inductive Ranks.Word (R : ℕ) (Q P : Type)
  | total (d : Fin R) (q : Q)
  | ready (d s : Fin R)
  | signal (d : Fin R) (p : P)

/-- **The words and who uses them.** Rank `d` has the words `total d q`, a word `ready d s` for the work that rank `s` does for it, and the barrier's words `signal d p`; `call p e` is the call that uses the latter's word `p` for its round `e`. -/
structure Ranks (G : Exec I E) (R : ℕ) (Q P : Type) where
  total : Fin R → Q → List I.Loc
  ready : Fin R → Fin R → List I.Loc
  signal : Fin R → P → List I.Loc
  /-- What rank `r` does in call `j`. -/
  act : ℕ → Fin R → E → Prop
  /-- In call `j` rank `s` announces `count j s d q` to word `q` of rank `d`; rank `d` waits until all have, and clears the word. -/
  announce : ℕ → Fin R → Fin R → Q → E → Prop
  poll : ℕ → Fin R → Q → E → Prop
  clear : ℕ → Fin R → Q → E → Prop
  /-- In call `j` rank `d` adds `owe` to the word it has for rank `s`, which adds 1 when it has done its part; `d` finds the word at 0. -/
  owes : ℕ → Fin R → Fin R → E → Prop
  done : ℕ → Fin R → Fin R → E → Prop
  fetch : ℕ → Fin R → Fin R → E → Prop
  /-- Rank `s` tells rank `d` that it is through with call `j`; rank `d` has heard it of all. -/
  leave : ℕ → Fin R → Fin R → E → Prop
  wait : ℕ → Fin R → E → Prop
  /-- In call `j` rank `d` reads its word `ω`, whatever it finds. -/
  look : ℕ → Fin R → Ranks.Word R Q P → E → Prop
  count : ℕ → Fin R → Fin R → Q → ℕ
  call : P → ℕ → ℕ
  step : ℕ → ℕ
  base : P → ℕ → ℕ
  owe : ℕ

def Ranks.Party (R : ℕ) (Q P : Type) : Ranks.Word R Q P → Type | .ready .. => Bool | _ => Fin R

instance {R : ℕ} {Q P : Type} : ∀ ω : Ranks.Word R Q P, Fintype (Ranks.Party R Q P ω)
  | .ready .. => inferInstanceAs (Fintype Bool)
  | .total .. | .signal .. => inferInstanceAs (Fintype (Fin R))

namespace Ranks

variable (T : Ranks G R Q P)

/-- All the words on one board. -/
def board : Board G (Word R Q P) (Party R Q P) where
  fp | .total d q => T.total d q | .ready d s => T.ready d s | .signal d p => T.signal d p
  part
    | .total d q => fun e s => T.announce e s d q
    | .ready d s => fun e (b : Bool) => if b then T.done e s d else T.owes e d s
    | .signal d p => fun e s => T.leave (T.call p e) s d
  amount
    | .total d q => fun e s => 2 ^ 32 + T.count e s d q
    | .ready .. => fun _ (b : Bool) => if b then 1 else T.owe
    | .signal _ p => fun e _ => T.step (T.call p e)
  sure | .ready .. => fun (b : Bool) => b = false | .total .. | .signal .. => fun _ => False
  ear
    | .total d q => fun e => T.poll e d q
    | .ready d s => fun e => T.fetch e d s
    | .signal d p => fun e => T.wait (T.call p e) d
  look
    | .total d q => fun e => T.look e d (.total d q)
    | .ready d s => fun e => T.look e d (.ready d s)
    | .signal d p => fun e => T.look (T.call p e) d (.signal d p)
  wipe | .total d q => fun e => T.clear e d q | .ready .. | .signal .. => fun _ _ => False
  base | .signal _ p => T.base p | .total .. | .ready .. => fun _ => 0
  scope _ := .sys

/-- In call `j` rank `r` uses the word `ω` by `x`. -/
def Used (j : ℕ) (r : Fin R) : Word R Q P → E → Prop
  | .total d q, x => T.announce j r d q x ∨ r = d ∧ (T.poll j d q x ∨ T.look j d (.total d q) x ∨ T.clear j d q x)
  | .ready d s, x => r = s ∧ T.done j s d x ∨ r = d ∧ (T.owes j d s x ∨ T.fetch j d s x ∨ T.look j d (.ready d s) x)
  | .signal d p, x => (∃ e, T.call p e = j) ∧ (T.leave j r d x ∨ r = d ∧ (T.wait j d x ∨ T.look j d (.signal d p) x))

variable (fin : Set.Finite {e | ¬G.IsInit e})

/-- The waits before `y` have been told: each has seen its whole round. -/
abbrev Heard (y : E) : Prop := (T.board.tally fin).Heard T.board.full y

/-- **What each launch shows alone** of the order of its own events. -/
structure Alone : Prop where
  /-- Whoever uses a word acts for its own rank, in that call. -/
  announces : ∀ {j s d q a}, T.announce j s d q a → T.act j s a
  polls : ∀ {j d q p}, T.poll j d q p → T.act j d p
  clears : ∀ {j d q z}, T.clear j d q z → T.act j d z
  opens : ∀ {j d s a}, T.owes j d s a → T.act j d a
  dones : ∀ {j s d a}, T.done j s d a → T.act j s a
  fetches : ∀ {j d s r}, T.fetch j d s r → T.act j d r
  leaves : ∀ {j s d a}, T.leave j s d a → T.act j s a
  waits : ∀ {j d r}, T.wait j d r → T.act j d r
  looks : ∀ {j d ω r}, T.look j d ω r → T.act j d r
  /-- A rank's calls follow one another: a launch's start is between them, and before it the wait at the end of the call before. -/
  after : ∀ {j r y}, T.act (j + 1) r y → (∃ w, T.wait j r w) ∧ ∀ x, T.act j r x → G.Crosses x y
  /-- A rank leaves a call once it has cleared its words, has opened those that others add to, and has done its part for all. -/
  cleared : ∀ {j r d a}, T.leave j r d a → ∀ q, (∃ z, T.clear j r q z) ∧ ∀ z, T.clear j r q z → G.Ahead z a
  opened : ∀ {j r d a}, T.leave j r d a → ∀ s, ∃ b, T.owes j r s b
  finished : ∀ {j r d a}, T.leave j r d a → ∀ d', ∃ b, T.done j r d' b ∧ G.Ahead b a
  /-- It clears a word once it has seen the announcements, and nobody of its launch looks at the word again. -/
  polled : ∀ {j r q z}, T.clear j r q z → (∃ p, T.poll j r q p ∧ G.Prior p z) ∧ ∀ p, T.poll j r q p ∨ T.look j r (.total r q) p → G.ComesTo p z
  /-- It does its part, and leaves, once it has seen all announcements for one word at least. -/
  begun : ∀ {j r d b}, T.done j r d b ∨ T.leave j r d b → ∃ q p, T.poll j r q p ∧ G.HeldBy p b
  /-- The barrier uses a word a call, and every round adds up. -/
  word : ∀ j, ∃ p e, T.call p e = j
  turns : ∀ p, StrictMono (T.call p)
  sums : ∀ p e d, T.base p (e + 1) % 2 ^ (8 * (T.signal d p).length) = (T.base p e + R * T.step (T.call p e)) % 2 ^ (8 * (T.signal d p).length)
  even : ∀ d s, (T.owe + 1) % 2 ^ (8 * (T.ready d s).length) = 0

variable {T fin} (K : T.board.Kept) (A : T.Alone) (h : G.Admitted)

theorem Heard.later {T : Ranks G R Q P} {x y : E} (hh : T.Heard fin y) (h : G.Prior x y) : T.Heard fin x := fun ω e r hr hl => hh ω e r hr (hl.later.prior h)
theorem Heard.comes {T : Ranks G R Q P} {x y : E} (hh : T.Heard fin y) (h : G.ComesTo x y) : T.Heard fin x := fun ω e r hr hl => hh ω e r hr (h.2 r hl)

/-- What a rank did in a call comes before all of its later calls. -/
theorem Alone.before (A : T.Alone) {j j' : ℕ} {r : Fin R} {y : E} (hy : T.act j' r y) (hlt : j < j') : (∃ w, T.wait j r w) ∧ ∀ x, T.act j r x → G.Crosses x y := by
  induction j', hlt using Nat.le_induction generalizing y with
  | base => exact A.after hy
  | succ n _ ih =>
    obtain ⟨⟨w, hw⟩, hc⟩ := A.after hy
    have hwy := hc w (A.waits hw)
    obtain ⟨h1, h2⟩ := ih (A.waits hw)
    exact ⟨h1, fun x hx => (h2 x hx).on hwy.1 hwy.2.1⟩

section
include K

/-- What a wait has been told of. -/
theorem told_by {ω : Word R Q P} {e : ℕ} {r y : E} (hh : T.Heard fin y) (hr : T.board.ear ω e r) (hl : G.Prior r y) (s : Party R Q P ω) :
    ∃ a, T.board.part ω e s a ∧ G.Obs a r ∧ G.BaseEdge a r ∧ G.InTime a r := K.of_told hr (hh ω e r hr hl) s

include A in
/-- **Whoever is in a later call comes after every rank's leaving**: its own rank waited at the end of that call for all ranks. -/
theorem past {e j' : ℕ} {r : Fin R} {y : E} (hy : T.act j' r y) (hlt : e < j') (hh : T.Heard fin y) (d : Fin R) :
    ∃ a, T.leave e d r a ∧ G.Crosses a y := by
  obtain ⟨⟨w, hw⟩, hcr⟩ := A.before hy hlt
  have hc := hcr w (A.waits hw)
  obtain ⟨p, e₀, rfl⟩ := A.word e
  obtain ⟨a, ha, -, he, hla⟩ := told_by K (ω := .signal r p) (e := e₀) hh hw hc.2.1 d
  exact ⟨a, ha, hc.from_ (.single he) hla⟩

include A in
theorem past_clear {e j' : ℕ} {r : Fin R} {y : E} (hy : T.act j' r y) (hlt : e < j') (hh : T.Heard fin y) (d : Fin R) (q : Q) :
    (∃ z, T.clear e d q z) ∧ ∀ z, T.clear e d q z → G.ComesTo z y := by
  obtain ⟨a, ha, hc⟩ := past K A hy hlt hh d
  obtain ⟨hz, hza⟩ := A.cleared ha q
  exact ⟨hz, fun z hz => (hza z hz).crosses hc⟩

include A in
/-- An announcement, or a sight of all, comes before the clearing that ends its call: by way of a wait. -/
theorem to_clear {e : ℕ} {d : Fin R} {q : Q} {x z : E} (hx : T.board.Uses (.total d q) e x) (hz : T.clear e d q z) (hh : T.Heard fin z) :
    (∃ p, T.poll e d q p ∧ G.ComesTo p z ∧ G.Prior p z ∧ G.Obs x p ∧ G.InTime x p) ∨ G.ComesTo x z := by
  obtain ⟨⟨p, hp, h2⟩, hpoll⟩ := A.polled hz
  rcases hx with ⟨s, hx⟩ | hx
  · obtain ⟨a, ha, ho, -, hla⟩ := told_by K (ω := .total d q) (e := e) hh hp h2 s
    obtain rfl := K.one (ω := .total d q) hx ha
    exact .inl ⟨p, hp, hpoll p (.inl hp), h2, ho, hla⟩
  · exact .inr (hpoll x hx)

include A in
/-- What rank `d` did in a call comes before what another does for it, or tells it, or does or tells anybody, in a later one: that begins with `d`'s announcement. -/
theorem to_done {e e' : ℕ} {d s d' : Fin R} {x y : E} (hx : T.act e d x) (hy : T.done e' s d' y ∨ T.leave e' s d' y) (hlt : e < e') (hh : T.Heard fin y) : G.Crosses x y := by
  obtain ⟨q, p, hp, h1, h2⟩ := A.begun hy
  obtain ⟨a, ha, -, he, hla⟩ := told_by K (ω := .total s q) (e := e') hh hp h2 d
  exact ((A.before (A.announces ha) hlt).2 x hx).on (.head he h1) (hla.prior h2)

omit K in
/-- An act of rank `d` in a call, or what others do for it or tell it: `d` has waited at the end of each earlier call before that. -/
def Near (T : Ranks G R Q P) (e : ℕ) (d : Fin R) (y : E) : Prop := T.act e d y ∨ ∃ s, T.done e s d y ∨ T.leave e s d y

include A in
theorem near {e e' : ℕ} {d : Fin R} {x y : E} (hx : T.act e d x) (hy : T.Near e' d y) (hlt : e < e') (hh : T.Heard fin y) : G.Crosses x y := by
  rcases hy with hy | ⟨s, hy⟩
  exacts [(A.before hy hlt).2 x hx, to_done K A hx hy hlt hh]

include A in
theorem waited {e e' : ℕ} {d : Fin R} {y : E} (hy : T.Near e' d y) (hlt : e < e') (hh : T.Heard fin y) : ∃ w, T.wait e d w ∧ G.Crosses w y := by
  obtain ⟨w, hw⟩ : ∃ w, T.wait e d w := by
    rcases hy with hy | ⟨s, hs⟩
    · exact (A.before hy hlt).1
    · obtain ⟨q, p, hp, h1, h2⟩ := A.begun hs
      obtain ⟨a, ha, -, -, hla⟩ := told_by K (ω := .total s q) (e := e') hh hp h2 d
      exact (A.before (A.announces ha) hlt).1
  exact ⟨w, hw, near K A (A.waits hw) hy hlt hh⟩

include A in
theorem near_signal {d : Fin R} {p : P} {e : ℕ} {y : E} (hy : T.board.Uses (.signal d p) e y) : T.Near (T.call p e) d y :=
  hy.symm.imp (·.elim (A.waits ·) (A.looks ·)) fun ⟨s, hs⟩ => ⟨s, .inr hs⟩

include A in
theorem near_ready {d s : Fin R} {e : ℕ} {x : E} (hx : T.board.Uses (.ready d s) e x) : T.act e d x ∨ T.done e s d x := by
  rcases hx with ⟨_ | _, hx⟩ | hx
  exacts [.inl (A.opens hx), .inr hx, .inl (hx.elim (A.fetches ·) (A.looks ·))]

include A in
/-- The uses of a word of the barrier in a round come before those of a later one. -/
theorem barrier {d : Fin R} {p : P} {e e' : ℕ} {x y : E} (hx : T.board.Uses (.signal d p) e x) (hy : T.board.Uses (.signal d p) e' y) (hlt : e < e') (hh : T.Heard fin y) : G.Crosses x y := by
  obtain ⟨w, hw, hwy⟩ := waited K A (near_signal K A hy) (A.turns p hlt) hh
  rcases hx with ⟨s, hs⟩ | hx
  · obtain ⟨a', ha', -, he, hla⟩ := told_by K (ω := .signal d p) (e := e) hh hw hwy.2.1 s
    obtain rfl := K.one (ω := .signal d p) hs ha'
    exact hwy.from_ (.single he) hla
  · exact near K A (hx.elim (A.waits ·) (A.looks ·)) (near_signal K A hy) (A.turns p hlt) hh

include A in
/-- The uses of a word by which one rank waits for another's work, in a call, come before those of a later one. -/
theorem readied {d s : Fin R} {e e' : ℕ} {x y : E} (hx : T.board.Uses (.ready d s) e x) (hy : T.board.Uses (.ready d s) e' y) (hlt : e < e') (hh : T.Heard fin y) : G.ComesTo x y := by
  have hy : T.Near e' d y := (near_ready K A hy).imp_right fun hy => ⟨s, .inl hy⟩
  rcases near_ready K A hx with hx | hx
  · exact (near K A hx hy hlt hh).comes
  · -- rank `s` had done its part before it left, and `d` has heard it leave
    obtain ⟨w, hw, hwy⟩ := waited K A hy hlt hh
    obtain ⟨p, e₀, rfl⟩ := A.word e
    obtain ⟨a, ha, -, he, hla⟩ := told_by K (ω := .signal d p) (e := e₀) hh hw hwy.2.1 s
    obtain ⟨b, hb, h1⟩ := A.finished ha d
    obtain rfl := K.one (ω := .ready d s) (s := true) (e := T.call p e₀) hx hb
    exact h1.crosses (hwy.from_ (.single he) hla)

/-- A clearing is a thread's own store. -/
theorem clear_generic {e : ℕ} {d : Fin R} {q : Q} {z : E} (hz : T.clear e d q z) : G.proxy z = .generic := by
  obtain ⟨⟨_, _, _, _, hv, -⟩, -⟩ := K.clears (ω := .total d q) (e := e) hz; exact proxy_own hv

theorem use_generic {ω : Word R Q P} {n : ℕ} {x : E} (hx : (T.board.tally fin).Use ω n x) : G.proxy x = .generic := by
  rcases hx with ⟨e, -, hu⟩ | ⟨e, -, hz⟩
  · exact (K.uses_ev (e := e) (hu.imp_left (K.mem_add fin).1)).2.1
  · cases ω with
    | total d q => exact clear_generic K hz
    | _ => exact hz.elim

include A h in
/-- **The uses of every word come in order**, once the waits before the later one have been told. -/
theorem order {ω : Word R Q P} {n m : ℕ} {x y : E} (hx : (T.board.tally fin).Use ω n x) (hy : (T.board.tally fin).Use ω m y) (hnm : n < m) (hh : T.Heard fin y) : T.Heard fin x ∧ G.Cause x y := by
  have px := use_generic K hx
  have py := use_generic K hy
  have comes (hc : G.ComesTo x y) : T.Heard fin x ∧ G.Cause x y := ⟨hh.comes hc, hc.1.cause h px py⟩
  have use {ω n x} (hx : (T.board.tally fin).Use ω n x) (hw : ∀ d q, ω ≠ .total d q) : ∃ e, n = 2 * e ∧ T.board.Uses ω e x := by
    rcases hx with ⟨e, rfl, hu⟩ | ⟨_, _, hz⟩
    · exact ⟨e, rfl, hu.imp_left (K.mem_add fin).1⟩
    · cases ω with
      | total d q => exact (hw d q rfl).elim
      | _ => exact hz.elim
  cases ω with
  | ready d s =>
    obtain ⟨e, rfl, ux⟩ := use hx (by simp)
    obtain ⟨e', rfl, uy⟩ := use hy (by simp)
    exact comes (readied K A ux uy (by omega) hh)
  | signal d p =>
    obtain ⟨e, rfl, ux⟩ := use hx (by simp)
    obtain ⟨e', rfl, uy⟩ := use hy (by simp)
    exact comes (barrier K A ux uy (by omega) hh).comes
  | total d q =>
    -- the call that `x` is of has been cleared before `y`, or by it
    have clr {e} (hem : 2 * e + 1 ≤ m) : (∃ z, T.clear e d q z ∧ (z = y ∨ G.ComesTo z y)) ∧ (2 * e + 1 < m → ∀ z, T.clear e d q z → G.ComesTo z y) := by
      rcases hy with ⟨e', rfl, hu⟩ | ⟨e', rfl, hz⟩
      · obtain ⟨r, hr⟩ : ∃ r, T.act e' r y := by
          rcases hu with hu | hu
          · obtain ⟨s, hs⟩ := (K.mem_add fin).1 hu; exact ⟨s, A.announces hs⟩
          · exact ⟨d, hu.elim (A.polls ·) (A.looks ·)⟩
        obtain ⟨⟨z, hz⟩, hc⟩ := past_clear K A hr (show e < e' by omega) hh d q
        exact ⟨⟨z, hz, .inr (hc z hz)⟩, fun _ => hc⟩
      · rcases Nat.lt_or_eq_of_le (show e ≤ e' by omega) with hlt | rfl
        · obtain ⟨⟨z, hz⟩, hc⟩ := past_clear K A (A.clears hz) hlt hh d q
          exact ⟨⟨z, hz, .inr (hc z hz)⟩, fun _ => hc⟩
        · exact ⟨⟨y, hz, .inl rfl⟩, by omega⟩
    rcases hx with ⟨e, rfl, hu⟩ | ⟨e, rfl, hz⟩
    · have hu : T.board.Uses (.total d q) e x := hu.imp_left (K.mem_add fin).1
      obtain ⟨z, hz, hzy⟩ := (clr (e := e) (by omega)).1
      have hhz : T.Heard fin z := hzy.elim (· ▸ hh) hh.comes
      rcases to_clear K A hu hz hhz with ⟨p, hp, hpz, hlp, ho, hla⟩ | hxz
      · have hpy : G.ComesTo p y := hzy.elim (· ▸ hpz) (hpz.trans ·)
        exact ⟨hh.later (hla.prior (hzy.elim (· ▸ hlp) fun hc => hc.2 p hlp)), ho.cause h hpy.1 (K.uses_ev (ω := .total d q) (e := e) (.inr (.inl hp))).2.1 py⟩
      · exact comes (hzy.elim (· ▸ hxz) (hxz.trans ·))
    · exact comes ((clr (e := e) (by omega)).2 (by omega) x hz)

include A h in
/-- **The rounds of all the ranks' words**, whatever else the program does. -/
theorem good (irrefl : ∀ x, ¬G.InTime x x) (h0 : 0 < R) : (T.board.tally fin).Good T.board.full := by
  refine K.good fin h irrefl (fun ω n m x y hx hy hnm hh => (order K A h hx hy hnm hh).imp_right .inl) fun ω e x hx hh => ?_
  replace hh : T.Heard fin _ := hh
  cases ω with
  | total d q =>
    left
    obtain ⟨r, hr⟩ : ∃ r, T.act (e + 1) r x := by
      rcases hx with ⟨s, hs⟩ | hu
      exacts [⟨s, A.announces hs⟩, ⟨d, hu.elim (A.polls ·) (A.looks ·)⟩]
    exact (past_clear K A hr (Nat.lt_succ_self e) hh d q).1
  | ready d s =>
    right
    obtain ⟨r, hr⟩ : ∃ r, T.act (e + 1) r x := (near_ready K A hx).elim (⟨d, ·⟩) (⟨s, A.dones ·⟩)
    refine ⟨fun b => ?_, ⟨true⟩, ?_⟩
    · cases b with
      | true =>
        obtain ⟨a, ha, hc⟩ := past K A hr (Nat.lt_succ_self e) hh s
        obtain ⟨b, hb, -⟩ := A.finished ha d
        exact ⟨b, (K.mem_add fin (ω := .ready d s)).2 ⟨true, hb⟩, hb⟩
      | false =>
        obtain ⟨a, ha, hc⟩ := past K A hr (Nat.lt_succ_self e) hh d
        obtain ⟨b, hb⟩ := A.opened ha s
        exact ⟨b, (K.mem_add fin (ω := .ready d s)).2 ⟨false, hb⟩, hb⟩
    · have : ∑ b : Bool, (if b then 1 else T.owe) = T.owe + 1 := by simp [Nat.add_comm]
      exact (Nat.zero_mod _).trans (((congrArg (· % _) ((Nat.zero_add _).trans this)).trans (A.even d s)).symm)
  | signal d p =>
    right
    refine ⟨fun s => ?_, ⟨(⟨0, h0⟩ : Fin R)⟩, ?_⟩
    · obtain ⟨w, hw, hwx⟩ := waited K A (near_signal K A hx) (A.turns p (Nat.lt_succ_self e)) hh
      obtain ⟨b, hb, -⟩ := told_by K (ω := .signal d p) (e := e) hh hw hwx.2.1 s
      exact ⟨b, (K.mem_add fin (ω := .signal d p)).2 ⟨s, hb⟩, hb⟩
    · refine (A.sums p e d).trans (congrArg (· % _) ?_)
      have : ∑ _s : Fin R, T.step (T.call p e) = R * T.step (T.call p e) := by simp
      exact congrArg _ this.symm

end

section
variable (g : (T.board.tally fin).Good T.board.full)
include K h g

/-- Everybody's waits have been told. -/
theorem heard (y : E) : T.Heard fin y := fun _ _ _ hr _ => g.told h fin hr

/-- **Who has seen all announcements has seen the right total**, and each announcement comes before it with all that came before that. -/
theorem told {j : ℕ} {d : Fin R} {q : Q} {p : E} (hp : T.poll j d q p) :
    G.rv p = .num ((∑ s, (2 ^ 32 + T.count j s d q)) % 2 ^ (8 * (T.total d q).length)) ∧ ∀ s, ∃ a, T.announce j s d q a ∧ G.Obs a p ∧ G.BaseEdge a p := by
  have hr : (T.board.tally fin).wait (.total d q) j p := hp
  obtain ⟨hf, hrel⟩ := g.told h fin hr
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨hh, all⟩ := g.seen h fin p
    obtain ⟨S, hS, hv, -, hall⟩ := all (.total d q) j (.inr (.inl hr))
    obtain ⟨-, rfl⟩ := g.tight _ _ _ hr hh S hS (fun a ha hc => hall a ha (.inr ⟨fun e => g.waits _ _ p (.inl hr) (e ▸ (g.adds _ _ a ha).1), hc⟩)) hv
    rw [hv, K.whole_sum fin hf]
    exact congrArg (fun n => Val.num (n % _)) (Nat.zero_add _)
  · obtain ⟨a, haA, ha⟩ := hf s
    exact ⟨a, ha, K.edge (ω := .total d q) (e := j) ha hp (hrel a haA)⟩

/-- **Who finds a rank's word at 0 comes after all that the rank did for it** in this call. -/
theorem fetched {j : ℕ} {d s : Fin R} {r : E} (hr : T.fetch j d s r) : ∃ b, T.done j s d b ∧ G.Obs b r ∧ G.BaseEdge b r := by
  obtain ⟨hf, hrel⟩ := g.told h fin (ω := .ready d s) (e := j) (r := r) hr
  obtain ⟨b, hbA, hb⟩ := hf true
  exact ⟨b, hb, K.edge (ω := .ready d s) (e := j) (s := true) hb hr (hrel b hbA)⟩

/-- **Who has passed the ranks' barrier comes after every rank's leaving.** -/
theorem passed {p : P} {e : ℕ} {d s : Fin R} {r : E} (hr : T.wait (T.call p e) d r) : ∃ b, T.leave (T.call p e) s d b ∧ G.Obs b r ∧ G.BaseEdge b r := by
  obtain ⟨hf, hrel⟩ := g.told h fin (ω := .signal d p) (e := e) (r := r) hr
  obtain ⟨b, hbA, hb⟩ := hf s
  exact ⟨b, hb, K.edge (ω := .signal d p) (e := e) (s := s) hb hr (hrel b hbA)⟩

include A in
/-- **Every two uses of a word are in causality order**, or they are atomic with each other, or both clear it. -/
theorem apart {ω : Word R Q P} {n m : ℕ} {x y : E} (hx : (T.board.tally fin).Use ω n x) (hy : (T.board.tally fin).Use ω m y) :
    G.Cause x y ∨ G.Cause y x ∨ G.AtomicWith x y ∨ G.SameWrite x y := by
  have all := heard K h g
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact .inl (order K A h hx hy hlt (all _)).2
  · right; right
    rcases hx with ⟨e, rfl, hx⟩ | ⟨e, rfl, hx⟩ <;> rcases hy with ⟨e', he, hy⟩ | ⟨e', he, hy⟩
    · exact .inl (g.atomic _ _ _ _ _ hx hy)
    · omega
    · omega
    · obtain rfl : e = e' := by omega
      right
      obtain ⟨⟨_, _, _, _, e1, f1⟩, -⟩ := K.clears hx
      obtain ⟨⟨_, _, _, _, e2, f2⟩, -⟩ := K.clears hy
      exact ⟨by simp [WriteOnly, Writes, Reads, acc?, e1, Op.writes, Op.reads], by simp [WriteOnly, Writes, Reads, acc?, e2, Op.writes, Op.reads], f1.trans f2.symm, by simp [wv, acc?, e1, e2], by simp [wv, acc?, e1]⟩
  · exact .inr (.inl (order K A h hy hx hlt (all _)).2)

end
end Ranks
end Lachesis.Exec
