import Kernels.MegaMhc.Joins

/-! # Which legs a thread runs, one after the other

`Who.sched` says it of each thread by its place, the launch's sizes, whether its warp elects it, and the tickets that it hears: the wait of a later call, five legs of preparing, its role's loop, and the end, which for Norm's warps goes by tickets. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- A thread, by what its way depends on: its block, warp and lane, the parameters' words by their numbers (`par`), and what it hears, the first column of the block's Tensor Memory and its tickets. -/
structure Who where
  late : Bool
  b : Nat
  w : Nat
  l : Nat
  el : Bool
  base : Nat
  tk : Nat → Nat
  prm : Nat → Nat

/-- Where a leg finds the thread: the numbers that change, and the ticket. -/
structure Spot extends Vars Nat where
  tk : Nat

namespace Who
variable (u : Who)

def rows : Nat := u.prm 264
def iters : Nat := u.prm 214
def tid : Nat := 32 * u.w + u.l
def tiles : Nat := (u.rows + 63) / 64
/-- The groups of four rows that Mix works on, and the tasks of Norm and their groups. -/
def mixes : Nat := (u.rows + 3) / 4
def tasks : Nat := 3 * ((u.rows + 1) / 2)
def norms : Nat := (u.tasks + 3) / 4
/-- The first group that the thread prepares, and how many of `n` are its. -/
def head : Nat := 148 * u.tid + u.b
def shares (n : Nat) : Nat := (n + 113663 - u.head) / 113664
/-- The splits of the block. -/
def splits : Nat := (20 * u.tiles + 147 - u.b) / 148
/-- The tokens of a warp of Mix. -/
def token (i : Nat) : Nat := 4 * u.b + (u.w - 16) + 592 * i
def tokens : Nat := (u.rows + 591 - u.token 0) / 592
/-- The task of a ticket, and that there is one. -/
def task (n : Nat) : Nat := (n / 4 * 592 + (n % 4 + 4 * u.b)) % 2 ^ 32
def good (n : Nat) : Bool := decide (u.task n < u.tasks)
def fine : Nat → Bool
  | 0 => true
  | n + 1 => fine n && u.good (u.tk n)

/-- The numbers below 1000 of a leg, as Paths.lean has them. -/
def low (a : Spot) : Valuation
  | 0 => u.tid | 1 => u.l | 2 => u.b | 3 => u.w | 4 => u.base | 5 => u.head | 6 => u.tiles | 7 => u.mixes | 8 => u.norms
  | 9 => a.d | 10 => u.task a.tk | 11 => u.task a.tk / 3 | 13 => a.d / 20 | 14 => a.d % 20 | 15 => a.tk | 16 => a.tok | 17 => a.pass | 18 => a.bit
  | v => u.prm v

/-- The spots: at a split, with a phase or without, and at a token. -/
def split (q : Nat) (bit : Nat := 0) : Spot := ⟨⟨u.b + 148 * q, u.token 0, 0, bit⟩, 0⟩
def spell (i r : Nat) : Spot := ⟨⟨u.b, u.token i, r, 0⟩, 0⟩
def start : Spot := ⟨⟨0, u.token 0, 0, 0⟩, 0⟩
/-- After the role's loop. -/
def done : Spot := if u.w < 16 then u.split (if u.w < 2 ∧ u.el = false then 0 else u.splits) else u.spell (if u.w < 20 then u.tokens else 0) 0

def goes : Tag :=
  if u.w = 0 ∨ u.w = 1 then .go u.w (if u.el then if u.splits = 0 then 1 else 0 else 2)
  else if u.w = 2 then .go 2 (if u.splits = 0 then 1 else 0)
  else if u.w = 3 then .go 3 (if u.splits = 0 then 2 else if u.el then 0 else 1)
  else if u.w < 12 then .go (4 + u.w / 4) (if u.splits = 0 then 1 else 0)
  else if u.w < 16 then .go 4 (if u.splits = 0 then 1 else 0)
  else if u.w < 20 then .go 7 (if u.tokens = 0 then 1 else 0)
  else .go 8 0

/-- The wait, and the lines up to the role's loop. -/
def early : Nat → Tag
  | 0 => .wait
  | 1 => .first (min u.w 4) (if u.w < 3 then u.el else true)
  | 2 => .mix (decide (u.head < u.tiles))
  | 3 => .mixR (u.shares u.mixes)
  | 4 => .norm (decide (u.head < u.tiles))
  | 5 => .normR (u.shares u.norms)
  | _ => u.goes

/-- The class of a lane of Mix, by what it loads and adds. -/
def lane : Nat := if u.l < 4 then 0 else if u.l < 8 then 1 else if u.l < 20 then 2 else if u.l < 24 then 3 else 4

/-- The loop of the thread's role: how many legs, and each. A split of warp 2 and of Post's has six: before, four hidden blocks, after. -/
def turns : Nat :=
  if u.w = 0 ∨ u.w = 1 then if u.el then u.splits else 0
  else if u.w = 2 then 6 * u.splits
  else if u.w = 3 then u.splits
  else if u.w < 12 then 6 * u.splits
  else if u.w < 16 then u.splits
  else if u.w < 20 then (u.iters + 1) * u.tokens
  else 0
def last (q : Nat) : Bool := decide (q + 1 = u.splits)
def turn (i : Nat) : Tag × Spot :=
  if u.w = 0 then (.res (i % 2) (u.last i), u.split i)
  else if u.w = 1 then (.fn (u.last i), u.split i)
  else if u.w = 2 then
    if i % 6 = 0 then (.mulP (i / 6 % 4), u.split (i / 6))
    else if i % 6 = 5 then (.mulE u.el (i / 6 % 4) (u.last (i / 6)), u.split (i / 6) (i / 6 / 2 % 2))
    else (.mulK u.el (i / 6 % 2) (i % 6 - 1), u.split (i / 6) (i / 6 / 2 % 2))
  else if u.w = 3 then (.coef u.el (u.last i) (i % 4), u.split i)
  else if u.w < 12 then
    if i % 6 = 0 then (.postP (u.w / 4 - 1) u.el (i / 6 % 4), u.split (i / 6))
    else if i % 6 = 5 then (.postE (u.w / 4 - 1) u.el (i / 6 % 4) (decide (u.l % 4 ≠ 0)) (u.last (i / 6)), u.split (i / 6) (i / 6 / 2 % 2))
    else (.postK (u.w / 4 - 1) u.el (i / 6 % 2) (i % 6 - 1), u.split (i / 6) (i / 6 / 2 % 2))
  else if u.w < 16 then (.drain (decide (u.w = 12)) u.el (i % 4) (decide (15 < u.l)) (u.last i), u.split i)
  else
    let t := i / (u.iters + 1)
    let r := i % (u.iters + 1)
    (if r = 0 then .tok u.lane (decide (u.iters < 2)) else if r = u.iters then .tokE (decide (23 < u.l)) (decide (t + 1 = u.tokens)) else .pass (decide (r + 1 = u.iters)), u.spell t r)

/-- The class of a lane of Norm, by whether the pair has its second row. -/
def pair (n : Nat) : Nat := if 2 * (u.task n / 3) + 1 < u.rows then (if u.l = 0 then 0 else if u.l = 1 then 2 else 4) else if u.l = 0 then 1 else 3
/-- Norm's end: tickets as long as they have tasks, then the last meeting. -/
def round (n : Nat) : Option (Tag × Spot) :=
  if u.fine n then some (if u.good (u.tk n) then .tick (u.task (u.tk n) % 3) (u.pair (u.tk n)) else .tickEnd (decide (u.l = 0)), { u.done with tk := u.tk n })
  else if u.fine (n - 1) then some (.fin, u.done) else if u.fine (n - 2) then some (.exit, u.done) else none
def gate : Nat → Option (Tag × Spot)
  | 0 => some (if u.tasks ≤ 4 * u.b then .outN else .goN, u.done)
  | n + 1 => if u.tasks ≤ 4 * u.b then if n = 0 then some (.exit, u.done) else none else u.round n
def tail (j : Nat) : Option (Tag × Spot) :=
  if u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20 then if j = 0 then some (if u.w = 3 then .out3 else .out, u.done) else if j = 1 then some (.exit, u.done) else none
  else if u.w < 12 then if j = 0 then some (.postOut (u.w / 4 - 1), u.done) else u.gate (j - 1)
  else u.gate j

def sched (j : Nat) : Option (Tag × Spot) :=
  if j < 7 then some (u.early j, u.start) else if j - 7 < u.turns then some (u.turn (j - 7)) else u.tail (j - 7 - u.turns)

/-- The leg of a name and its numbers. -/
noncomputable def leg (x : Tag × Spot) : Leg := x.1.leg (u.low x.2)
/-- The first leg of a first call is the second. -/
def skip : Nat := if u.late then 0 else 1
noncomputable def route : Route := fun j => (u.sched (j + u.skip)).map u.leg

/-- What the contract says of the sizes. -/
structure Fits : Prop where
  b : u.b < 148
  w : u.w < 24
  l : u.l < 32
  rows : 1 ≤ u.rows ∧ u.rows ≤ 2 ^ 20
  iters : 1 ≤ u.iters ∧ u.iters < 2 ^ 31

variable {u : Who}

theorem low_same (a b : Spot) {v : Nat} (h : v < 9 ∨ 200 ≤ v ∧ v < 1000) : u.low b v = u.low a v := by
  rcases h with h | ⟨h, _⟩
  · interval_cases v <;> rfl
  · obtain ⟨n, rfl⟩ : ∃ n, v = n + 19 := ⟨v - 19, by omega⟩
    rfl

/-- That one leg may follow another, as it finds the thread. -/
structure Links (u : Who) (x y : Tag × Spot) : Prop where
  next : x.1.next y.1 = true
  spot : y.2.toVars = x.1.frame.eval (u.low x.2)
  phase : y.1.phased.eval (u.low x.2) = x.2.bit

theorem Links.sees {x y : Tag × Spot} (h : Links u x y) : Sees (u.low x.2) (u.low y.2) (x.1.frame.eval (u.low x.2)) :=
  h.spot ▸ ⟨rfl, rfl, rfl, rfl, fun _ hv => low_same _ _ hv⟩

theorem add32 {ρ : Valuation} {x : Term} {n : Nat} (h : x.eval ρ + n < 2 ^ 32) : (Term.binary (.add 32) x (.lit n)).eval ρ = x.eval ρ + n := by
  have : (Term.binary (.add 32) x (.lit n)).eval ρ = (x.eval ρ + n) % 2 ^ 32 := rfl
  rw [this, Nat.mod_eq_of_lt h]

theorem splits_le (f : Fits u) : u.b + 148 * u.splits + 148 < 2 ^ 32 := by
  have := f.rows; have := f.b; unfold splits tiles; omega

theorem links {t t' : Tag} {d tok pass bit k d' tok' pass' bit' k' : Nat} (hn : t.next t' = true)
    (h : ∀ ρ : Valuation, ρ 2 = u.b → ρ 9 = d → ρ 16 = tok → ρ 17 = pass → ρ 18 = bit →
      d' = t.frame.d.eval ρ ∧ tok' = t.frame.tok.eval ρ ∧ pass' = t.frame.pass.eval ρ ∧ bit' = t.frame.bit.eval ρ ∧ t'.phased.eval ρ = bit) : Links u (t, ⟨⟨d, tok, pass, bit⟩, k⟩) (t', ⟨⟨d', tok', pass', bit'⟩, k'⟩) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h (u.low ⟨⟨d, tok, pass, bit⟩, k⟩) rfl rfl rfl rfl rfl
  exact ⟨hn, by simp only [Vars.eval, h1, h2, h3, h4], h5⟩

theorem step_mod {K : Nat} (hK : 0 < K) (i : Nat) : (i + 1) % K = (if i % K + 1 = K then 0 else i % K + 1) ∧ (i + 1) / K = if i % K + 1 = K then i / K + 1 else i / K := by
  have h1 := Nat.div_add_mod i K
  have h2 := Nat.mod_lt i hK
  split
  · next h =>
    have : i + 1 = K * (i / K + 1) := by rw [Nat.mul_add]; omega
    rw [this]
    exact ⟨Nat.mul_mod_right .., Nat.mul_div_cancel_left _ hK⟩
  · next h =>
    have : i + 1 = K * (i / K) + (i % K + 1) := by omega
    have hl : i % K + 1 < K := by omega
    exact ⟨by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hl], by rw [this, Nat.mul_add_div hK, Nat.div_eq_of_lt hl, Nat.add_zero]⟩

theorem token_next (i : Nat) : u.token (i + 1) = u.token i + 592 := by unfold token; omega

theorem token_lt (f : Fits u) {i : Nat} (hi : i < u.tokens) : u.token i < u.rows := by
  have := f.rows; have := f.b; have := f.w; unfold tokens at hi; unfold token at *; omega

theorem links_pass (f : Fits u) {i : Nat} (hi : i + 1 < (u.iters + 1) * u.tokens) {x y : Tag × Spot}
    (hx : x = (if i % (u.iters + 1) = 0 then .tok u.lane (decide (u.iters < 2)) else if i % (u.iters + 1) = u.iters then .tokE (decide (23 < u.l)) (decide (i / (u.iters + 1) + 1 = u.tokens)) else .pass (decide (i % (u.iters + 1) + 1 = u.iters)), u.spell (i / (u.iters + 1)) (i % (u.iters + 1))))
    (hy : y = (if (i + 1) % (u.iters + 1) = 0 then .tok u.lane (decide (u.iters < 2)) else if (i + 1) % (u.iters + 1) = u.iters then .tokE (decide (23 < u.l)) (decide ((i + 1) / (u.iters + 1) + 1 = u.tokens)) else .pass (decide ((i + 1) % (u.iters + 1) + 1 = u.iters)), u.spell ((i + 1) / (u.iters + 1)) ((i + 1) % (u.iters + 1)))) :
    Links u x y := by
  have hn := f.iters
  have hK : 0 < u.iters + 1 := Nat.succ_pos _
  have hr := f.rows
  have ht : i / (u.iters + 1) < u.tokens := (Nat.div_lt_iff_lt_mul hK).2 (by rw [Nat.mul_comm]; omega)
  have ht' : (i + 1) / (u.iters + 1) < u.tokens := (Nat.div_lt_iff_lt_mul hK).2 (by rw [Nat.mul_comm]; omega)
  have htk := token_lt f ht
  obtain ⟨h1, h2⟩ := step_mod hK i
  have h3 := Nat.mod_lt i hK
  subst hx hy
  rw [h2] at ht'
  rw [h1, h2]
  generalize i % (u.iters + 1) = r at *
  generalize i / (u.iters + 1) = t at *
  by_cases hr : r = u.iters
  · subst hr
    simp only [ite_true, show ¬u.iters = 0 by omega, ite_false] at ht' ⊢
    rw [show decide (t + 1 = u.tokens) = false from decide_eq_false (by omega)]
    refine links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => ?_
    simp only [Tag.frame, Tag.phased]
    rw [add32 (by simp only [Term.eval, h16]; omega)]
    simp [Term.eval, h9, h16, h17, h18, token_next]
  · simp only [show ¬r + 1 = u.iters + 1 by omega, ite_false, Nat.succ_ne_zero] at ht' ⊢
    by_cases h0 : r = 0
    · subst h0
      by_cases h1 : u.iters = 1
      · simp only [h1, ite_true]
        exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp [Tag.frame, Tag.phased, Term.eval, h9, h16, h18]
      · simp only [ite_true, show ¬0 + 1 = u.iters by omega, ite_false, show ¬u.iters < 2 by omega, decide_false]
        exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp [Tag.frame, Tag.phased, Term.eval, h9, h16, h18]
    · simp only [h0, hr, ite_false]
      by_cases h1 : r + 1 = u.iters
      · simp only [h1, ite_true, decide_true]
        refine links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => ?_
        simp only [Tag.frame, Tag.phased]
        rw [add32 (by simp only [Term.eval, h17]; omega)]
        simp [Term.eval, h9, h16, h17, h18, h1]
      · simp only [h1, ite_false, decide_false]
        refine links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => ?_
        simp only [Tag.frame, Tag.phased]
        rw [add32 (by simp only [Term.eval, h17]; omega)]
        simp [Term.eval, h9, h16, h17, h18]

theorem links_turn (f : Fits u) {i : Nat} (hi : i + 1 < u.turns) : Links u (u.turn i) (u.turn (i + 1)) := by
  have hs := splits_le f
  have hw := f.w
  have hl : ∀ q, q + 1 < u.splits → u.last q = false := fun q hq => decide_eq_false (by omega)
  unfold turns at hi
  unfold turn
  by_cases h0 : u.w = 0
  · simp only [h0, true_or, ite_true] at hi ⊢
    split at hi
    · rw [hl i (by omega)]
      refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
      simp only [Tag.frame, Tag.phased]
      rw [add32 (by simp only [Term.eval, h9]; omega)]
      simp [Term.eval, h9, h16, h17, h18]; omega
    · omega
  by_cases h1 : u.w = 1
  · simp only [h1, or_true, ite_true, Nat.one_ne_zero, ite_false] at hi ⊢
    split at hi
    · rw [hl i (by omega)]
      refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
      simp only [Tag.frame, Tag.phased]
      rw [add32 (by simp only [Term.eval, h9]; omega)]
      simp [Term.eval, h9, h16, h17, h18]; omega
    · omega
  by_cases h3 : u.w = 3
  · simp only [h3] at hi ⊢
    simp only [Nat.reduceEqDiff, or_self, ite_false, ite_true] at hi ⊢
    rw [hl i (by omega)]
    refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
    simp only [Tag.frame, Tag.phased]
    rw [add32 (by simp only [Term.eval, h9]; omega)]
    simp [Term.eval, h9, h16, h17, h18]; omega
  simp only [h0, h1, h3, or_self, ite_false] at hi ⊢
  by_cases h12 : 12 ≤ u.w ∧ u.w < 16
  · have a1 : ¬u.w = 2 := by omega
    have a2 : ¬u.w < 12 := by omega
    simp only [a1, a2, h12.2, ite_false, ite_true] at hi ⊢
    rw [hl i (by omega)]
    refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
    simp only [Tag.frame, Tag.phased]
    rw [add32 (by simp only [Term.eval, h9]; omega)]
    simp [Term.eval, h9, h16, h17, h18]; omega
  by_cases h16 : 12 ≤ u.w
  · have a1 : ¬u.w = 2 := by omega
    have a2 : ¬u.w < 12 := by omega
    have a3 : ¬u.w < 16 := by omega
    simp only [a1, a2, a3, ite_false] at hi ⊢
    split at hi
    · exact links_pass f hi rfl rfl
    · omega
  have hk : i + 1 < 6 * u.splits := by split at hi <;> [exact hi; (split at hi <;> [exact hi; omega])]
  clear hi
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ i = 6 * q + r := ⟨i / 6, i % 6, Nat.mod_lt _ (by decide), (Nat.div_add_mod ..).symm⟩
  have b1 : (6 * q + r) % 6 = r := by omega
  have b2 : (6 * q + r) / 6 = q := by omega
  by_cases hr5 : r = 5
  · subst hr5
    have b3 : (6 * q + 5 + 1) % 6 = 0 := by omega
    have b4 : (6 * q + 5 + 1) / 6 = q + 1 := by omega
    simp only [b1, b2, b3, b4]
    split
    · rw [hl q (by omega)]
      refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
      simp only [Tag.frame, Tag.phased]
      rw [add32 (by simp only [Term.eval, h9]; omega)]
      simp [Term.eval, h9, h16, h17, h18]; omega
    · have a2 : u.w < 12 := by omega
      simp only [a2, ite_true]
      rw [hl q (by omega)]
      refine links (by simp [Tag.next]; try omega) fun ρ h2 h9 h16 h17 h18 => ?_
      simp only [Tag.frame, Tag.phased]
      rw [add32 (by simp only [Term.eval, h9]; omega)]
      simp [Term.eval, h9, h16, h17, h18]; omega
  · have b3 : (6 * q + r + 1) % 6 = r + 1 := by omega
    have b4 : (6 * q + r + 1) / 6 = q := by omega
    simp only [b1, b2, b3, b4]
    split
    · interval_cases r <;> first | exact absurd rfl hr5 | exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp [Tag.frame, Tag.phased, Term.eval, h9, h16, h17, h18]; try omega
    · have a2 : u.w < 12 := by omega
      simp only [a2, ite_true]
      interval_cases r <;> first | exact absurd rfl hr5 | exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp [Tag.frame, Tag.phased, Term.eval, h9, h16, h17, h18]; try omega

theorem links_early (j : Nat) (hj : j < 6) : Links u (u.early j, u.start) (u.early (j + 1), u.start) := by
  have hg : ∃ r v, u.goes = .go r v := by unfold goes; (repeat' split) <;> exact ⟨_, _, rfl⟩
  obtain ⟨r, v, hg⟩ := hg
  interval_cases j <;> simp only [early, hg] <;> exact links rfl fun ρ h2 h9 h16 h17 h18 => by simp [Tag.frame, Tag.phased, Term.eval, h9, h16, h17, h18]

theorem links_first (h : 0 < u.turns) (f : Fits u) : Links u (u.goes, u.start) (u.turn 0) := by
  have hw := f.w
  have key : ∀ {t : Tag} {r v : Nat} {tok : Nat} (_ : tok = u.token 0), (Tag.go r v).next t = true → t.phased = .var 18 → Links u (.go r v, u.start) (t, ⟨⟨u.b, tok, 0, 0⟩, 0⟩) :=
    fun ht hn hp => links hn fun ρ h2 h9 h16 h17 h18 => by rw [hp, ht]; simp [Tag.frame, Term.eval, h2, h16, h18]
  unfold turns at h
  unfold goes turn
  by_cases h0 : u.w = 0
  · simp only [h0, true_or, ite_true] at h ⊢
    split at h
    · next he => rw [ite_eq_left he, ite_eq_right (by omega)]; exact key rfl (by simp [Tag.next]) rfl
    · omega
  by_cases h1 : u.w = 1
  · simp only [h1, or_true, ite_true, Nat.one_ne_zero, ite_false] at h ⊢
    split at h
    · next he => rw [ite_eq_left he, ite_eq_right (by omega)]; exact key rfl (by simp [Tag.next]) rfl
    · omega
  by_cases h2 : u.w = 2
  · simp only [h2] at h ⊢
    simp only [Nat.reduceEqDiff, or_self, ite_false, ite_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h ⊢
    rw [ite_eq_right (by omega)]; exact key rfl (by simp [Tag.next]) rfl
  by_cases h3 : u.w = 3
  · simp only [h3] at h ⊢
    simp only [Nat.reduceEqDiff, or_self, ite_false, ite_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h ⊢
    rw [ite_eq_right (by omega)]; refine key rfl ?_ rfl
    cases u.el <;> simp [Tag.next]
  simp only [h0, h1, h2, h3, or_self, ite_false] at h ⊢
  by_cases h12 : u.w < 12
  · simp only [h12, ite_true] at h ⊢
    rw [ite_eq_right (by omega)]; refine key rfl ?_ rfl
    obtain h | h : u.w / 4 = 1 ∨ u.w / 4 = 2 := by omega
    all_goals rw [h]; simp [Tag.next]
  by_cases h16 : u.w < 16
  · simp only [h12, h16, ite_true, ite_false] at h ⊢
    rw [ite_eq_right (by omega)]; exact key rfl (by simp [Tag.next]) rfl
  simp only [h12, h16, ite_false] at h ⊢
  split at h
  · next h20 =>
    have : u.tokens ≠ 0 := by rintro h0; simp [h0] at h
    rw [ite_eq_left h20, ite_eq_right this]
    exact key (by simp) (by simp [Tag.next]) (by simp [Tag.phased])
  · omega

/-- What comes after the role's loop. -/
theorem tail_zero : ∃ t, u.tail 0 = some (t, u.done) ∧
    t = if u.w = 3 then .out3 else if u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20 then .out else if u.w < 12 then .postOut (u.w / 4 - 1) else if u.tasks ≤ 4 * u.b then .outN else .goN := by
  unfold tail gate
  by_cases h3 : u.w = 3
  · simp [h3]
  by_cases h4 : u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20
  · simp [h3, h4]
  by_cases h12 : u.w < 12 <;> simp [h3, h4, h12]

theorem links_none (h : u.turns = 0) (f : Fits u) {y : Tag × Spot} (hy : u.tail 0 = some y) : Links u (u.goes, u.start) y := by
  have hw := f.w
  have hn := f.iters
  obtain ⟨t, h1, h2⟩ := u.tail_zero
  cases h1.symm.trans hy
  clear h1 hy
  have key : ∀ {t : Tag} {r v : Nat} {s : Spot} (_ : s = ⟨⟨u.b, u.token 0, 0, 0⟩, 0⟩), (Tag.go r v).next t = true → t.phased = .var 18 → Links u (.go r v, u.start) (t, s) :=
    fun ht hn hp => ht ▸ links hn fun ρ h2 h9 h16 h17 h18 => by rw [hp]; simp [Tag.frame, Term.eval, h2, h16, h18]
  unfold turns at h
  unfold goes done
  subst h2
  by_cases h0 : u.w = 0
  · simp only [h0] at h ⊢
    cases he : u.el <;> simp [he] at h ⊢
    · exact key (by simp [split]) (by simp [Tag.next]) rfl
    · rw [ite_eq_left h]; exact key (by simp [split, h]) (by simp [Tag.next]) rfl
  by_cases h1 : u.w = 1
  · simp only [h1] at h ⊢
    cases he : u.el <;> simp [he] at h ⊢
    · exact key (by simp [split]) (by simp [Tag.next]) rfl
    · rw [ite_eq_left h]; exact key (by simp [split, h]) (by simp [Tag.next]) rfl
  by_cases h2 : u.w = 2
  · simp only [h2] at h ⊢
    simp at h ⊢
    rw [ite_eq_left h]; exact key (by simp [split, h]) (by simp [Tag.next]) rfl
  by_cases h3 : u.w = 3
  · simp only [h3] at h ⊢
    simp at h ⊢
    rw [ite_eq_left h]; exact key (by simp [split, h]) (by simp [Tag.next]) rfl
  have h4 : ¬u.w < 4 := by omega
  have h2' : ¬u.w < 2 := by omega
  simp only [h0, h1, h2, h3, h4, h2', or_self, ite_false, false_or, false_and] at h ⊢
  by_cases h12 : u.w < 12
  · have : ¬12 ≤ u.w := by omega
    have h16 : u.w < 16 := by omega
    simp only [h12, h16, this, ite_true, ite_false, false_and] at h ⊢
    have hs : u.splits = 0 := by omega
    rw [ite_eq_left hs]; refine key (by simp [split, hs]) ?_ rfl
    obtain h | h : u.w / 4 = 1 ∨ u.w / 4 = 2 := by omega
    all_goals rw [h]; simp [Tag.next]
  have h12' : 12 ≤ u.w := by omega
  by_cases h16 : u.w < 16
  · have : u.w < 20 := by omega
    simp only [h12, h12', h16, this, ite_true, ite_false, and_self] at h ⊢
    rw [ite_eq_left h]; exact key (by simp [split, h]) (by simp [Tag.next]) rfl
  by_cases h20 : u.w < 20
  · simp only [h12, h12', h16, h20, ite_true, ite_false, and_self] at h ⊢
    have ht : u.tokens = 0 := by rcases Nat.mul_eq_zero.1 h with h | h <;> [omega; exact h]
    rw [ite_eq_left ht]; exact key (by simp [spell, ht]) (by simp [Tag.next]) rfl
  · simp only [h12, h12', h16, h20, ite_false, and_false] at h ⊢
    split <;> exact key (by simp [spell]) (by simp [Tag.next]) rfl

theorem links_last (f : Fits u) {i : Nat} (hi : i + 1 = u.turns) {y : Tag × Spot} (hy : u.tail 0 = some y) : Links u (u.turn i) y := by
  have hs := splits_le f
  have hw := f.w
  have hn := f.iters
  have hr := f.rows
  obtain ⟨t, h1, h2⟩ := u.tail_zero
  cases h1.symm.trans hy
  clear h1 hy
  have hl : ∀ q, q + 1 = u.splits → u.last q = true := fun q hq => decide_eq_true hq
  have add : ∀ {ρ : Valuation} {q : Nat}, ρ 9 = u.b + 148 * q → q + 1 = u.splits → (Term.binary (.add 32) (.var 9) (.lit 148)).eval ρ = u.b + 148 * u.splits := fun h9 hq => by
    rw [add32 (by simp only [Term.eval, h9]; omega)]; simp only [Term.eval, h9]; omega
  unfold turns at hi
  unfold turn done
  subst h2
  by_cases h0 : u.w = 0
  · simp only [h0] at hi ⊢
    cases he : u.el <;> simp [he] at hi ⊢
    rw [hl i hi]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hi]; simp [Term.eval, h16, h18]
  by_cases h1 : u.w = 1
  · simp only [h1] at hi ⊢
    cases he : u.el <;> simp [he] at hi ⊢
    rw [hl i hi]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hi]; simp [Term.eval, h16, h18]
  by_cases h3 : u.w = 3
  · simp only [h3] at hi ⊢
    simp at hi ⊢
    rw [hl i hi]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hi]; simp [Term.eval, h16, h18]
  by_cases h2 : u.w = 2
  · simp only [h2] at hi ⊢
    simp at hi ⊢
    obtain ⟨q, rfl⟩ : ∃ q, i = 6 * q + 5 := ⟨i / 6, by omega⟩
    have hq : q + 1 = u.splits := by omega
    have b1 : (6 * q + 5) % 6 = 5 := by omega
    have b2 : (6 * q + 5) / 6 = q := by omega
    simp only [b1, b2, hl q hq]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hq]; simp [Term.eval, h16, h18]
  have h4 : ¬u.w < 4 := by omega
  have h2' : ¬u.w < 2 := by omega
  simp only [h0, h1, h2, h3, h4, h2', or_self, ite_false, false_or, false_and] at hi ⊢
  by_cases h12 : u.w < 12
  · have : ¬12 ≤ u.w := by omega
    have h16 : u.w < 16 := by omega
    simp only [h12, h16, this, ite_true, ite_false, false_and] at hi ⊢
    obtain ⟨q, rfl⟩ : ∃ q, i = 6 * q + 5 := ⟨i / 6, by omega⟩
    have hq : q + 1 = u.splits := by omega
    have b1 : (6 * q + 5) % 6 = 5 := by omega
    have b2 : (6 * q + 5) / 6 = q := by omega
    simp only [b1, b2, hl q hq]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hq]; simp [Term.eval, h16, h18]
  have h12' : 12 ≤ u.w := by omega
  by_cases h16 : u.w < 16
  · have : u.w < 20 := by omega
    simp only [h12, h12', h16, this, ite_true, ite_false, and_self] at hi ⊢
    rw [hl i hi]
    exact links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => by simp only [Tag.frame, Tag.phased, add h9 hi]; simp [Term.eval, h16, h18]
  by_cases h20 : u.w < 20
  · simp only [h12, h12', h16, h20, ite_true, ite_false, and_self] at hi ⊢
    obtain ⟨t, ht⟩ : ∃ t, u.tokens = t + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro h; simp [h] at hi)
    have hK : 0 < u.iters + 1 := Nat.succ_pos _
    have hx : i = (u.iters + 1) * t + u.iters := by rw [ht, Nat.mul_add] at hi; omega
    have b1 : i % (u.iters + 1) = u.iters := by rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    have b2 : i / (u.iters + 1) = t := by rw [hx, Nat.mul_add_div hK, Nat.div_eq_of_lt (Nat.lt_succ_self _), Nat.add_zero]
    have := token_lt f (show t < u.tokens by omega)
    simp only [b1, b2, ht, show ¬u.iters = 0 by omega, ite_true, ite_false, decide_true]
    refine links (by simp [Tag.next]) fun ρ h2 h9 h16 h17 h18 => ?_
    simp only [Tag.frame, Tag.phased]
    rw [add32 (by simp only [Term.eval, h16]; omega)]
    simp [Term.eval, h9, h16, h18, token_next]
  · simp only [h12, h16, h20, ite_false] at hi; omega

theorem done_is : ∃ d tok, u.done = ⟨⟨d, tok, 0, 0⟩, 0⟩ := by unfold done; split <;> exact ⟨_, _, rfl⟩

/-- Legs after the loop leave the numbers as they are. -/
theorem links_still {t t' : Tag} {k k' : Nat} (h : t.next t' = true) (hp : t'.phased = .var 18 ∧ t.frame = ⟨.var 9, .var 16, .lit 0, .lit 0⟩) : Links u (t, { u.done with tk := k }) (t', { u.done with tk := k' }) := by
  obtain ⟨d, tok, he⟩ := u.done_is
  rw [he]
  exact links h fun ρ h2 h9 h16 h17 h18 => by rw [hp.1, hp.2]; simp [Term.eval, h9, h16, h18]

theorem fine_le : ∀ {n m : Nat}, m ≤ n → u.fine n = true → u.fine m = true
  | 0, m, h, _ => by cases Nat.le_zero.1 h; rfl
  | n + 1, m, h, hf => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact fine_le (Nat.le_of_lt_succ h) (Bool.and_eq_true_iff.1 hf).1
    · exact hf

/-- Norm's rounds, one after the other. -/
theorem links_round {n : Nat} {y : Tag × Spot} (hy : u.round (n + 1) = some y) : ∃ x, u.round n = some x ∧ Links u x y := by
  unfold round at hy ⊢
  simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hy
  by_cases h1 : u.fine (n + 1) = true
  · obtain ⟨h0, hg⟩ := Bool.and_eq_true_iff.1 h1
    rw [ite_eq_left h1] at hy; cases hy
    rw [ite_eq_left h0, ite_eq_left hg]
    refine ⟨_, rfl, links_still ?_ ?_⟩ <;> split <;> first | rfl | exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1] at hy
    by_cases h0 : u.fine n = true
    · rw [ite_eq_left h0] at hy ⊢; cases hy
      rw [ite_eq_right fun hg => h1 (Bool.and_eq_true_iff.2 ⟨h0, hg⟩)]
      exact ⟨_, rfl, links_still rfl ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right h0] at hy ⊢
      split at hy
      · next h2 => cases hy; rw [ite_eq_left h2]; exact ⟨_, rfl, links_still rfl ⟨rfl, rfl⟩⟩
      · cases hy

theorem links_gate {n : Nat} {y : Tag × Spot} (hy : u.gate (n + 1) = some y) : ∃ x, u.gate n = some x ∧ Links u x y := by
  cases n with
  | zero =>
    refine ⟨_, rfl, ?_⟩
    simp only [gate, ite_true] at hy
    split at hy
    · next h => rw [ite_eq_left h]; cases hy; exact links_still rfl ⟨rfl, rfl⟩
    · next h =>
      rw [ite_eq_right h]
      unfold round at hy; rw [ite_eq_left (show u.fine 0 = true from rfl)] at hy; cases hy
      refine links_still ?_ ?_ <;> split <;> first | rfl | exact ⟨rfl, rfl⟩
  | succ n =>
    simp only [gate] at hy ⊢
    split at hy
    · simp at hy
    · next h => rw [ite_eq_right h]; exact links_round hy

theorem links_tail {n : Nat} {y : Tag × Spot} (hy : u.tail (n + 1) = some y) : ∃ x, u.tail n = some x ∧ Links u x y := by
  unfold tail at hy ⊢
  split at hy
  · next h =>
    rw [ite_eq_left h]
    cases n with
    | zero =>
      cases hy; refine ⟨_, rfl, links_still ?_ ?_⟩ <;> split <;> first | rfl | exact ⟨rfl, rfl⟩
    | succ n => simp at hy
  · next h =>
    rw [ite_eq_right h]
    split at hy
    · next h' =>
      rw [ite_eq_left h']
      cases n with
      | zero =>
        cases hy; refine ⟨_, rfl, links_still ?_ ?_⟩ <;> split <;> first | rfl | exact ⟨rfl, rfl⟩
      | succ n => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hy ⊢; exact links_gate hy
    · next h' => rw [ite_eq_right h']; exact links_gate hy

theorem sched_turn {j : Nat} (h : j < u.turns) : u.sched (7 + j) = some (u.turn j) := by
  unfold sched; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left h]
theorem sched_tail (j : Nat) : u.sched (7 + u.turns + j) = u.tail j := by
  unfold sched; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

/-- **The legs of a thread follow one another.** -/
theorem linked (f : Fits u) {j : Nat} {y : Tag × Spot} (hy : u.sched (j + 1) = some y) : ∃ x, u.sched j = some x ∧ Links u x y := by
  by_cases h6 : j < 6
  · have e : ∀ i < 7, u.sched i = some (u.early i, u.start) := fun i hi => ite_eq_left hi
    rw [e _ (by omega)] at hy; cases hy
    exact ⟨_, e _ (by omega), links_early j h6⟩
  by_cases h : j = 6
  · subst h
    refine ⟨_, rfl, ?_⟩
    by_cases h0 : 0 < u.turns
    · cases (sched_turn h0).symm.trans hy; exact links_first h0 f
    · have h0 : u.turns = 0 := by omega
      have := u.sched_tail 0
      rw [h0] at this
      exact links_none h0 f (this.symm.trans hy)
  obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
  by_cases h1 : i + 1 < u.turns
  · cases (sched_turn h1).symm.trans hy; exact ⟨_, sched_turn (by omega), links_turn f h1⟩
  by_cases h2 : i + 1 = u.turns
  · have := u.sched_tail 0
    rw [← h2] at this
    exact ⟨_, sched_turn (by omega), links_last f h2 (this.symm.trans hy)⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = u.turns + n := ⟨i - u.turns, by omega⟩
  rw [← Nat.add_assoc, Nat.add_assoc, sched_tail] at hy
  rw [← Nat.add_assoc, sched_tail]
  exact links_tail hy

theorem shares_le {n K : Nat} (h : n ≤ 113664 * K) : u.shares n ≤ K := by unfold shares; omega

theorem okay_gate {n : Nat} {x : Tag × Spot} (hx : u.gate n = some x) : x.1.ok = true := by
  have hp : ∀ n, u.pair n < 5 := fun n => by unfold pair; (repeat' split) <;> decide
  cases n with
  | zero => cases hx; dsimp only; split <;> rfl
  | succ n =>
    simp only [gate] at hx
    split at hx
    · split at hx <;> cases hx; rfl
    · unfold round at hx
      split at hx
      · cases hx; dsimp only
        split
        · exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.mod_lt _ (by decide)), decide_eq_true (hp _)⟩
        · rfl
      split at hx
      · cases hx; rfl
      split at hx <;> cases hx; rfl

theorem okay (f : Fits u) {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) : x.1.ok = true := by
  have hr := f.rows
  have hw := f.w
  have hm : ∀ n, n % 4 < 4 ∧ n % 2 < 2 ∧ n % 3 < 3 := fun n => by omega
  unfold sched at hx
  split at hx
  · next hj =>
    cases hx
    have h1 : u.shares u.mixes ≤ 3 := shares_le (by unfold mixes; omega)
    have h2 : u.shares u.norms ≤ 4 := shares_le (by unfold norms tasks; omega)
    interval_cases j
    · rfl
    · exact decide_eq_true (by omega)
    · rfl
    · exact decide_eq_true (by omega)
    · rfl
    · exact decide_eq_true (by omega)
    · simp only [early, goes]
      (repeat' split) <;> first | rfl | (simp [Tag.ok]; omega)
  split at hx
  · next hj hi =>
    cases hx
    unfold turns at hi
    unfold turn lane
    generalize j - 7 = i at *
    have := hm i; have := hm (i / 6)
    dsimp only
    (repeat' split) <;> simp only [Tag.ok, Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · unfold tail at hx
    split at hx
    · (repeat' split at hx) <;> cases hx <;> rfl
    · split at hx
      · split at hx
        · cases hx; simp [Tag.ok]; omega
        · exact okay_gate hx
      · exact okay_gate hx

/-- **The route of a thread**, in an environment that starts it as the launch does. -/
theorem route_ok (f : Fits u) {L : Type} {e : Env Nat L} (hp : e.start.pc = if u.late then 4186 else 0) (hr : e.start.regs 0 = some u.tid ∧ e.start.regs 1 = some u.l ∧ e.start.regs 2 = some u.b) :
    u.route.Ok e lines := by
  have get : ∀ {j l}, u.route j = some l → ∃ x, u.sched (j + u.skip) = some x ∧ u.leg x = l := fun h => Option.map_eq_some_iff.1 h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun ha hb => ?_⟩
  · obtain ⟨y, hy, _⟩ := get h
    rw [Nat.add_right_comm] at hy
    obtain ⟨x, hx, _⟩ := linked f hy
    exact ⟨_, congrArg (Option.map u.leg) hx⟩
  · obtain ⟨x, hx, rfl⟩ := get h
    exact Tag.head_lt (okay f hx)
  · obtain ⟨x, hx, rfl⟩ := get h
    unfold skip at hx
    have : x.1.pc = (if u.late then 4186 else 0) ∧ x.1.head = entry := by cases hl : u.late <;> rw [hl] at hx <;> cases hx <;> exact ⟨rfl, rfl⟩
    refine ⟨this.1.trans hp.symm, fun p hm => ?_⟩
    have hm : p ∈ entry := this.2 ▸ hm
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    exacts [⟨rfl, hr.1⟩, ⟨rfl, hr.2.1⟩, ⟨rfl, hr.2.2⟩]
  · obtain ⟨x, hx, rfl⟩ := get h
    exact Tag.walks _ (okay f hx)
  · obtain ⟨x, hx, rfl⟩ := get ha
    obtain ⟨y, hy, rfl⟩ := get hb
    rw [Nat.add_right_comm] at hy
    obtain ⟨x', hx', hl⟩ := linked f hy
    cases hx.symm.trans hx'
    exact Tag.joins (okay f hx) (okay f hy) hl.next hl.sees hl.phase
end Who
end Lachesis.MegaMhc
