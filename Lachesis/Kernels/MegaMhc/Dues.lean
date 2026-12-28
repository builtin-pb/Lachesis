import Kernels.MegaMhc.Passes

/-! # A clock for the phases of a block's mbarriers

Phase `n` of the word of address `x` ends at time `per x * n + dawn x`, 16 a split. So a wait for the first `n` phases is over once that of its last has come (`due x n`), and **whoever has yet to arrive at a word waits for nothing later than its next arrival there** (`Sound`): the wait graph has no cycle. The times are the longest paths of the graph's first turns; `rounds_all` checks on two rounds of 24 turns of each role's loop that they rise along each thread's way, and Clock.lean has the later rounds from these. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- Between one phase of a word and the next. -/
def per (x : Nat) : Nat :=
  bif Nat.blt x 227424 then 16 else bif Nat.blt x 227456 then 8 else bif Nat.blt x 227520 then 2 else bif Nat.blt x 227584 then 32 else 16
/-- When its first phase ends. -/
def dawn (x : Nat) : Nat :=
  bif Nat.blt x 227360 then 4 * ((x - 227328) / 8) + 1 else bif Nat.blt x 227392 then 4 * ((x - 227360) / 8) + 16 else bif Nat.blt x 227424 then 4 * ((x - 227392) / 8) + 15 else bif Nat.blt x 227440 then 4 * ((x - 227424) / 8) + 9 else bif Nat.blt x 227456 then 4 * ((x - 227440) / 8) + 16
  else bif Nat.blt x 227488 then 13 else bif Nat.blt x 227520 then 14 else bif Nat.blt x 227536 then 16 * ((x - 227520) / 8) + 28 else bif Nat.blt x 227552 then 16 * ((x - 227536) / 8) + 29 else bif Nat.blt x 227568 then 16 * ((x - 227552) / 8) + 12 else bif Nat.blt x 227584 then 16 * ((x - 227568) / 8) + 13
  else bif Nat.blt x 227592 then 27 else bif Nat.blt x 227600 then 30 else 29
/-- When a wait for `n` phases is over. -/
def due (x n : Nat) : Nat := bif Nat.beq n 0 then 0 else per x * (n - 1) + dawn x + 1
/-- The split that a phase of a word is of. -/
def part (x n : Nat) : Nat :=
  bif Nat.blt x 227424 then n else bif Nat.blt x 227456 then n / 2 else bif Nat.blt x 227520 then n / 8 else bif Nat.blt x 227584 then 2 * n + (x - 227520) / 8 % 2 else n
/-- **A word that the waiting warp's elected lane arrives at**, whose phase before `n - d` is over when `n` phases of `x` are: `x` itself, or one or two of `prior`'s steps up. -/
def back (x w : Nat) : Nat × Nat :=
  if holds x w true then (x, 0) else if holds (prior x) w true then (prior x, 1 - late x) else (prior (prior x), 2 - late x - late (prior x))

/-- The turns of a split, and the split of a turn. -/
def pace (w : Nat) : Nat := if w = 2 ∨ 4 ≤ w ∧ w < 12 then 6 else 1

/-! ## What is checked in a turn -/
/-- Who waits at a word: warps. -/
def waits (x w : Nat) : Bool :=
  bif Nat.blt x 227360 then Nat.ble 4 w && Nat.blt w 12 else bif Nat.blt x 227392 then Nat.beq w 0 else bif Nat.blt x 227424 then Nat.beq w 3 else bif Nat.blt x 227440 then Nat.beq w 1 || Nat.beq w 2 else bif Nat.blt x 227456 then Nat.beq w 1
  else bif Nat.blt x 227488 then Nat.beq w 2 else bif Nat.blt x 227520 then Nat.beq (w / 4) (1 + (x - 227488) / 8 % 2) else bif Nat.blt x 227536 then Nat.beq (w / 4) 3 else bif Nat.blt x 227552 then Nat.beq w 2 else bif Nat.blt x 227568 then Nat.ble 4 w && Nat.blt w 12 else bif Nat.blt x 227584 then Nat.beq w 3
  else bif Nat.blt x 227592 then Nat.beq w 3 || Nat.beq (w / 4) 3 else bif Nat.blt x 227600 then Nat.ble 4 w && Nat.blt w 12 else Nat.beq w 12

/-- What a wait at `x` finds in split `q`, after which its thread stands there at `s`, and at `z` at `t`: its own next arrival at `z` is not before what it waits for; where `z` is `back`, that arrival is still to come; and the phase is of no later split. -/
structure Sound (w x z q : Nat) (el : Bool) (s t : Cnt) : Prop where
  clock : holds z w el = true → due x s.h ≤ per z * t.a + dawn z
  back : z = (back x w).1 → holds z w el = true → t.a + (back x w).2 ≤ s.h
  part : 0 < s.h → part x (s.h - 1) ≤ q
def soundB (w x z q : Nat) (el : Bool) (s t : Cnt) : Bool :=
  (!holds z w el || Nat.ble (due x s.h) (per z * t.a + dawn z)) && (!(Nat.beq z (back x w).1 && holds z w el) || Nat.ble (t.a + (Lachesis.MegaMhc.back x w).2) s.h) && (Nat.beq s.h 0 || Nat.ble (part x (s.h - 1)) q)
theorem soundB_iff {w x z q : Nat} {el : Bool} {s t : Cnt} : soundB w x z q el s t = true ↔ Sound w x z q el s t := by
  simp only [soundB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun h => h1.resolve_left (by simp [h]), fun h h' => h2.resolve_left ?_, fun h => h3.resolve_left (by omega)⟩
    rintro (h4 | h4)
    · rw [h, Nat.beq_refl] at h4; cases h4
    · rw [h'] at h4; cases h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases h : holds z w el <;> [exact .inl rfl; exact .inr (h1 h)]
    · cases h : holds z w el
      · exact .inl (.inr rfl)
      · by_cases e : z = (Lachesis.MegaMhc.back x w).1
        · exact .inr (h2 e h)
        · exact .inl (.inl (by cases h5 : Nat.beq z (Lachesis.MegaMhc.back x w).1 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h5) e]))
    · by_cases h : s.h = 0 <;> [exact .inl h; exact .inr (h3 (by omega))]

def Mk.hops : Mk → Bool | .hop _ => true | _ => false
def Mk.ends : Mk → Bool | .arr .. | .com => true | _ => false

/-- Where a thread stands at several words. -/
abbrev Table := List (Nat × Cnt)
def Table.step (T : Table) (m : Mark) : Table := T.map fun e => (e.1, e.2.step e.1 m)
def Table.run (T : Table) (l : List Mark) : Table := l.foldl step T
/-- That each wait of some marks is sound, and that each arrival has all its copies before it. -/
def Table.fine (w q : Nat) (el : Bool) : List Mark → Table → Bool
  | [], _ => true
  | m :: l, T => let T' := T.step m
    (!m.k.hops || (waits m.a w && T'.all fun e => !Nat.beq e.1 m.a || T'.all fun e' => soundB w m.a e'.1 q el e.2 e'.2)) &&
    (!m.k.ends || T.all fun e => !Nat.beq e.1 m.a || Nat.beq e.2.c (parts m.a).length) && T'.fine w q el l
/-- That at the end of split `q` no arrival of it is to come. -/
def Table.over (w q : Nat) (el : Bool) (T : Table) : Bool := T.all fun e => !holds e.1 w el || Nat.ble (q + 1) (part e.1 e.2.a)

/-- Some turns, from turn `i` on. -/
def laps (w : Nat) (el h : Bool) : Nat → Nat → Table → Option Table
  | 0, _, T => some T
  | n + 1, i, T => let T' := T.run (turnTag w el h false (i % 24)).marks
    bif T.fine w (i / pace w) el (turnTag w el h false (i % 24)).marks && (!Nat.beq w 3 || T.fine w (i / pace w) el (turnTag w el h true (i % 24)).marks) &&
      (!Nat.beq ((i + 1) % pace w) 0 || bif Nat.beq w 3 then (T.run (turnTag w el h true (i % 24)).marks).over w (i / pace w) el else T'.over w (i / pace w) el)
    then laps w el h n (i + 1) T' else none
/-- That a round of 24 turns has 24 turns' phases of each word. -/
def rate (w : Nat) (el : Bool) (x : Nat) (s s' : Cnt) : Bool :=
  s.like s' && (!waits x w || (Nat.blt 0 s.h && Nat.beq (per x * (s'.h - s.h)) (16 * (24 / pace w)) && Nat.beq (per (back x w).1) (per x))) && (!holds x w el || Nat.beq (per x * (s'.a - s.a)) (16 * (24 / pace w)))
def rates (w : Nat) (el : Bool) : Table → Table → Bool
  | e :: T, e' :: T' => rate w el e.1 e.2 e'.2 && rates w el T T'
  | _, _ => true
def minds (w : Nat) (el : Bool) : List Nat := words.filter fun x => waits x w || holds x w el
/-- Two rounds, for a warp and lane that stand for those with the same marks (`like`). -/
def rounds (w : Nat) (el : Bool) : Bool :=
  match laps w el false 24 0 ((minds w el).map fun x => (x, begins w el x)) with
  | none => false
  | some T => match laps w el false 24 24 T with
    | none => false
    | some T' => rates w el T T'
/-- The least warp of the same role. -/
def like (w : Nat) : Nat := bif Nat.blt w 4 then w else bif Nat.blt w 8 then 4 else bif Nat.blt w 12 then 8 else bif Nat.beq w 12 then 12 else 13

set_option maxRecDepth 100000
theorem rounds_all : ([0, 1, 2, 3, 4, 8, 12, 13].all fun w => [true, false].all fun el => !turning w el || rounds w el) = true := by decide +kernel
/-- What a mark does, without where it is. -/
def Mark.act (m : Mark) : Nat × Mk := (m.a, m.k)
theorem acts_all : ((List.range 16).all fun w => [true, false].all fun el => [true, false].all fun h => [true, false].all fun last => (List.range 24).all fun c =>
    (turnTag w el h last c).marks.map Mark.act == (turnTag (like w) el false (last && Nat.beq w 3) c).marks.map Mark.act) = true := by decide +kernel
theorem like_all : ((List.range 16).all fun w => pace w == pace (like w) && Nat.blt (like w) 16 && [true, false].all fun el => turning w el == turning (like w) el && words.all fun x =>
    waits x w == waits x (like w) && holds x w el == holds x (like w) el && back x w == back x (like w) && decide (begins w el x = begins (like w) el x)) = true := by decide +kernel
end Lachesis.MegaMhc
