import Kernels.MegaMhc.Marks
import Kernels.MegaMhc.Course

/-! # How a thread stands at each mbarrier of its block

A thread counts at a word its arrivals, its copies since the last of them, and the phases that its waits have told it are over: a wait for a parity that the count does not have tells of one more. In a role's loop the counts of 24 turns come back with a constant added to them (`Who.stands`), so what an arrival needs is checked on the first 24 (`Who.needs`). -/

namespace Lachesis.MegaMhc
open Front Flow

/-- Where a thread stands at a word: arrivals, copies since the last, phases waited for. -/
structure Cnt where
  a : Nat
  c : Nat
  h : Nat
  deriving DecidableEq, Repr

def Cnt.step (x : Nat) (s : Cnt) (m : Mark) : Cnt :=
  bif Nat.beq m.a x then match m.k with
    | .init _ => s
    | .arr .. | .com => ⟨s.a + 1, 0, s.h⟩
    | .cp _ => ⟨s.a, s.c + 1, s.h⟩
    | .hop b => bif (Nat.beq (s.h % 2) 0) == b then s else ⟨s.a, s.c, s.h + 1⟩
  else s
def Cnt.run (x : Nat) (s : Cnt) (l : List Mark) : Cnt := l.foldl (step x) s

/-- What brings a word on. -/
def Mk.brings : Mk → Bool
  | .arr .. | .com | .cp _ => true
  | _ => false

/-! ## The words -/

/-- How many arrive at a word in a phase, and the bytes of its copies. -/
def count (x : Nat) : Nat :=
  bif Nat.blt x 227392 then 1 else bif Nat.blt x 227424 then 8 else bif Nat.blt x 227456 then 1 else bif Nat.blt x 227488 then 128 else bif Nat.blt x 227536 then 1 else bif Nat.blt x 227552 then 4 else bif Nat.blt x 227568 then 1 else bif Nat.blt x 227592 then 8 else bif Nat.blt x 227600 then 5 else 4
def parts (x : Nat) : List Nat :=
  bif Nat.blt x 227360 then [32768, 8192] else bif Nat.blt x 227424 then [] else bif Nat.blt x 227440 then [12288, 12288] else bif Nat.blt x 227552 then [] else bif Nat.blt x 227568 then [1024, 4096, 1024] else []
/-- Who arrives at a word: a warp's elected lane, or at the words of A all lanes of four warps. -/
def holds (x w : Nat) (el : Bool) : Bool :=
  bif Nat.blt x 227360 then el && Nat.beq w 0 else bif Nat.blt x 227392 then el && Nat.beq w 3 else bif Nat.blt x 227424 then el && Nat.ble 4 w && Nat.blt w 12 else bif Nat.blt x 227440 then el && Nat.beq w 1 else bif Nat.blt x 227456 then el && Nat.beq w 2
  else bif Nat.blt x 227488 then Nat.beq (w / 4) (1 + (x - 227456) / 8 % 2) else bif Nat.blt x 227536 then el && Nat.beq w 2 else bif Nat.blt x 227552 then el && Nat.beq (w / 4) 3 else bif Nat.blt x 227568 then el && Nat.beq w 3 else bif Nat.blt x 227592 then el && Nat.ble 4 w && Nat.blt w 12
  else bif Nat.blt x 227600 then el && (Nat.beq w 3 || Nat.beq (w / 4) 3) else el && Nat.beq (w / 4) 3
/-- The seat of an arriving thread. -/
def seat (x w l : Nat) : Nat :=
  bif Nat.blt x 227392 then 0 else bif Nat.blt x 227424 then w - 4 else bif Nat.blt x 227456 then 0 else bif Nat.blt x 227488 then 32 * (w % 4) + l else bif Nat.blt x 227536 then 0 else bif Nat.blt x 227552 then w - 12 else bif Nat.blt x 227568 then 0 else bif Nat.blt x 227592 then w - 4 else bif Nat.blt x 227600 then (if w = 3 then 0 else w - 11) else w - 12

/-- The words, 1024 past their places. -/
def words : List Nat := [227328, 227336, 227344, 227352, 227360, 227368, 227376, 227384, 227392, 227400, 227408, 227416, 227424, 227432, 227440, 227448, 227456, 227464, 227472, 227480, 227488, 227496, 227504, 227512, 227520, 227528, 227536, 227544, 227552, 227560, 227568, 227576, 227584, 227592, 227600]

/-- **What an arrival rests on**: whoever arrives at `x` for phase `n` has waited at `prior x` for `n + late x` phases. -/
def prior (x : Nat) : Nat :=
  bif Nat.blt x 227360 then x + 32 else bif Nat.blt x 227392 then x + 32 else bif Nat.blt x 227424 then x - 64 else bif Nat.blt x 227440 then x + 16 else bif Nat.blt x 227456 then x - 16 else bif Nat.blt x 227488 then x + 32 else bif Nat.blt x 227520 then x - 32 else bif Nat.blt x 227536 then x + 16 else bif Nat.blt x 227552 then x - 16
  else bif Nat.blt x 227568 then x + 16 else bif Nat.blt x 227584 then x - 16 else bif Nat.blt x 227592 then 227592 else 227584
def late (x : Nat) : Nat :=
  bif Nat.blt x 227360 then 0 else bif Nat.blt x 227424 then 1 else bif Nat.blt x 227440 then 0 else bif Nat.blt x 227456 then 1 else bif Nat.blt x 227488 then 0 else bif Nat.blt x 227520 then 1 else bif Nat.blt x 227536 then 0 else bif Nat.blt x 227552 then 1 else bif Nat.blt x 227568 then 0 else bif Nat.blt x 227584 then 1 else bif Nat.blt x 227592 then 0 else 1

/-! ## The loop's legs -/

/-- The leg of turn `c` of 24 in the loop of a warp below 16; `h` says which half of its lanes. -/
def turnTag (w : Nat) (el h last : Bool) (c : Nat) : Tag :=
  if w = 0 then .res (c % 2) last
  else if w = 1 then .fn last
  else if w = 2 then if c % 6 = 0 then .mulP (c / 6 % 4) else if c % 6 = 5 then .mulE el (c / 6 % 4) last else .mulK el (c / 6 % 2) (c % 6 - 1)
  else if w = 3 then .coef el last (c % 4)
  else if w < 12 then if c % 6 = 0 then .postP (w / 4 - 1) el (c / 6 % 4) else if c % 6 = 5 then .postE (w / 4 - 1) el (c / 6 % 4) h last else .postK (w / 4 - 1) el (c / 6 % 2) (c % 6 - 1)
  else .drain (decide (w = 12)) el (c % 4) h last

/-- Where a thread stands as its role's loop begins. -/
def begins (w : Nat) (el : Bool) (x : Nat) : Cnt := if w = 3 then (Cnt.run x ⟨0, 0, 0⟩ (Tag.go 3 (if el then 0 else 1)).marks) else ⟨0, 0, 0⟩
/-- And at turn `i`. -/
def stand (w : Nat) (el h : Bool) (x : Nat) : Nat → Cnt
  | 0 => begins w el x
  | i + 1 => Cnt.run x (stand w el h x i) (turnTag w el h false (i % 24)).marks

/-! ## What is checked -/

/-- What an arrival, a commit or a copy at `x` finds, where the thread stands at `s` there and at `t` at `y`. -/
def Fine (x d : Nat) (s t : Cnt) (m : Mark) : Bool :=
  Nat.ble (s.a + d) t.h && match m.k with
    | .arr n tx => Nat.beq n 1 && Nat.beq tx (parts x).sum
    | .com => (parts x).isEmpty
    | .cp b => (parts x)[s.c]? == some b
    | _ => true
def fines (x y d : Nat) : List Mark → Cnt → Cnt → Bool
  | [], _, _ => true
  | m :: l, s, t => (!(Nat.beq m.a x && m.k.brings) || Fine x d s t m) && fines x y d l (s.step x m) (t.step y m)
/-- That one standing is another with an even number of phases more, and some arrivals. -/
def Cnt.like (s s' : Cnt) : Bool := Nat.ble s.a s'.a && Nat.ble s.h s'.h && Nat.beq s.c s'.c && Nat.beq (s.h % 2) (s'.h % 2)
/-- The 24 turns from standings `s` and `t`: where they end, if all in them is fine. -/
def scan (x y d w : Nat) (el h : Bool) : Nat → Nat → Cnt → Cnt → Option (Cnt × Cnt)
  | 0, _, s, t => some (s, t)
  | n + 1, c, s, t => let l := (turnTag w el h false c).marks
    bif fines x y d l s t && fines x y d (turnTag w el h true c).marks s t then scan x y d w el h n (c + 1) (s.run x l) (t.run y l) else none
/-- The first 24 turns are fine, and the next, and these end as they began but for a constant. -/
def scans (x y d w : Nat) (el h : Bool) : Bool :=
  (w != 3 || fines x y d (Tag.go 3 (if el then 0 else 1)).marks ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) &&
    match scan x y d w el h 24 0 (begins w el x) (begins w el y) with
    | none => false
    | some (s, t) => match scan x y d w el h 24 0 s t with
      | none => false
      | some (s', t') => s.like s' && t.like t' && Nat.ble (s'.a + t.h) (t'.h + s.a)
/-- The pairs for those who arrive: of each word its prior, and for the returned statistics of warp 12 the gate. -/
def rests (w : Nat) (el : Bool) : List (Nat × Nat × Nat) := (words.filter (holds · w el)).map (fun x => (x, prior x, late x)) ++ bif Nat.beq w 12 && el then [(227592, 227600, 1)] else []
/-- Only those arrive who hold. -/
def kept (w : Nat) (el : Bool) (l : List Mark) : Bool := l.all fun m => !m.k.brings || holds m.a w el

def turning (w : Nat) (el : Bool) : Bool := !(Nat.blt w 2 && !el)
private theorem scans_all : ((List.range 16).all fun w => [true, false].all fun el => [true, false].all fun h => !turning w el || (rests w el).all fun (x, y, d) => scans x y d w el h) = true := by decide +kernel
private theorem kept_all : ((List.range 16).all fun w => [true, false].all fun el => (!turning w el || [true, false].all fun h => [true, false].all fun last => (List.range 24).all fun c => kept w el (turnTag w el h last c).marks) && (w != 3 || kept w el (Tag.go 3 (if el then 0 else 1)).marks)) = true := by decide +kernel

/-! ## From 24 turns to all -/

/-- More arrivals, and more phases waited for. -/
def Cnt.more (s : Cnt) (A H : Nat) : Cnt := ⟨s.a + A, s.c, s.h + H⟩
theorem Cnt.like_more {s s' : Cnt} (h : s.like s' = true) : ∃ A H, H % 2 = 0 ∧ s' = s.more A H := by
  simp only [like, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨s'.a - s.a, s'.h - s.h, by omega, by cases s'; simp only [more, Cnt.mk.injEq] at *; omega⟩
theorem Cnt.more_more (s : Cnt) (A H A' H' : Nat) : (s.more A H).more A' H' = s.more (A + A') (H + H') := by simp [more, Nat.add_assoc]
theorem Cnt.step_more {x : Nat} {s : Cnt} {m : Mark} {A H : Nat} (hH : H % 2 = 0) : (s.more A H).step x m = (s.step x m).more A H := by
  have h2 : (s.h + H) % 2 = s.h % 2 := by omega
  unfold step more
  cases Nat.beq m.a x
  · rfl
  · cases m.k <;> simp only [Bool.cond_true, h2, Nat.add_right_comm]
    cases ((s.h % 2).beq 0 == _) <;> simp [Nat.add_right_comm]
theorem Cnt.run_more {x : Nat} {A H : Nat} (hH : H % 2 = 0) : ∀ {l : List Mark} {s : Cnt}, (s.more A H).run x l = (s.run x l).more A H
  | [], _ => rfl
  | m :: l, s => by simp only [run, List.foldl_cons, step_more hH]; exact run_more hH (l := l)
theorem fines_more {x y d A H A' H' : Nat} (hH : H % 2 = 0) (hH' : H' % 2 = 0) (hA : A ≤ H') : ∀ {l : List Mark} {s t : Cnt}, fines x y d l s t = true → fines x y d l (s.more A H) (t.more A' H') = true
  | [], _, _, _ => rfl
  | m :: l, s, t, h => by
    simp only [fines, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨h.1.imp_right fun h => ?_, by rw [Cnt.step_more hH, Cnt.step_more hH']; exact fines_more hH hH' hA h.2⟩
    simp only [Fine, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    refine ⟨?_, h.2⟩
    change s.a + A + d ≤ t.h + H'; omega

section
variable {x y d w : Nat} {el h : Bool}
/-- After `n` turns from turn `c`. -/
def on (w : Nat) (el h : Bool) (x : Nat) (s : Cnt) (c : Nat) : Nat → Cnt
  | 0 => s
  | n + 1 => (on w el h x s c n).run x (turnTag w el h false (c + n)).marks
theorem on_succ (s : Cnt) (c : Nat) : ∀ n, on w el h x s c (n + 1) = on w el h x (s.run x (turnTag w el h false c).marks) (c + 1) n
  | 0 => rfl
  | n + 1 => by rw [on, on_succ s c n, on, Nat.add_right_comm, Nat.add_assoc]
theorem on_more {A H : Nat} (hH : H % 2 = 0) (s : Cnt) (c : Nat) : ∀ n, on w el h x (s.more A H) c n = (on w el h x s c n).more A H
  | 0 => rfl
  | n + 1 => by rw [on, on_more hH s c n, Cnt.run_more hH]; rfl
theorem scan_says : ∀ {n c : Nat} {s t : Cnt} {e : Cnt × Cnt}, scan x y d w el h n c s t = some e →
    (∀ k < n, ∀ last, fines x y d (turnTag w el h last (c + k)).marks (on w el h x s c k) (on w el h y t c k) = true) ∧ e = (on w el h x s c n, on w el h y t c n)
  | 0, _, _, _, _, h => by cases h; exact ⟨nofun, rfl⟩
  | n + 1, c, s, t, e, h => by
    unfold scan at h
    dsimp only at h
    rw [Bool.cond_eq_ite] at h
    split at h <;> rename_i hb
    · obtain ⟨h1, h2⟩ := scan_says h
      rw [Bool.and_eq_true] at hb
      refine ⟨fun k hk last => ?_, by rw [on_succ, on_succ]; exact h2⟩
      cases k with
      | zero => cases last <;> [exact hb.1; exact hb.2]
      | succ k => rw [on_succ, on_succ, show c + (k + 1) = c + 1 + k by omega]; exact h1 k (by omega) last
    · cases h
theorem stand_on (r : Nat) : ∀ n ≤ 24, stand w el h x (24 * r + n) = on w el h x (stand w el h x (24 * r)) 0 n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [on, ← stand_on r n (by omega), ← Nat.add_assoc, stand, Nat.zero_add]
    congr 3; omega

/-- **In all turns of the loop what the arrivals at `x` rest on is so.** -/
theorem scans_fine (H : scans x y d w el h = true) (i : Nat) (last : Bool) : fines x y d (turnTag w el h last (i % 24)).marks (stand w el h x i) (stand w el h y i) = true := by
  unfold scans at H
  rw [Bool.and_eq_true] at H
  replace H := H.2
  split at H
  · cases H
  rename_i s t h1
  split at H
  · cases H
  rename_i s' t' h2
  obtain ⟨f1, e1⟩ := scan_says h1
  obtain ⟨f2, e2⟩ := scan_says h2
  simp only [Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨A, B, hB, rfl⟩ := Cnt.like_more H.1.1
  obtain ⟨A', B', hB', rfl⟩ := Cnt.like_more H.1.2
  have hA : A ≤ B' := by have := H.2; simp only [Cnt.more] at this; omega
  have e0 : ∀ x, stand w el h x 24 = on w el h x (begins w el x) 0 24 := fun x => stand_on 0 24 le_rfl
  have key : ∀ r, ∃ P Q P' Q', Q % 2 = 0 ∧ Q' % 2 = 0 ∧ P ≤ Q' ∧ stand w el h x (24 * (r + 1)) = s.more P Q ∧ stand w el h y (24 * (r + 1)) = t.more P' Q' := by
    intro r
    induction r with
    | zero => exact ⟨0, 0, 0, 0, rfl, rfl, le_rfl, (e0 x).trans (congrArg Prod.fst e1).symm, (e0 y).trans (congrArg Prod.snd e1).symm⟩
    | succ r ih =>
      obtain ⟨P, Q, P', Q', q1, q2, q3, q4, q5⟩ := ih
      refine ⟨A + P, B + Q, A' + P', B' + Q', by omega, by omega, by omega, ?_, ?_⟩
      · rw [show 24 * (r + 1 + 1) = 24 * (r + 1) + 24 by omega, stand_on _ _ le_rfl, q4, on_more q1, show on w el h x s 0 24 = _ from (congrArg Prod.fst e2).symm, Cnt.more_more]
      · rw [show 24 * (r + 1 + 1) = 24 * (r + 1) + 24 by omega, stand_on _ _ le_rfl, q5, on_more q2, show on w el h y t 0 24 = _ from (congrArg Prod.snd e2).symm, Cnt.more_more]
  have hi : i = 24 * (i / 24) + i % 24 := by omega
  have hl : i % 24 < 24 := Nat.mod_lt _ (by decide)
  generalize i % 24 = c at *
  generalize i / 24 = r at *
  subst hi
  rw [stand_on r c hl.le, stand_on r c hl.le]
  cases r with
  | zero => have := f1 c hl last; rwa [Nat.zero_add] at this
  | succ r =>
    obtain ⟨P, Q, P', Q', q1, q2, q3, q4, q5⟩ := key r
    rw [q4, q5, on_more q1, on_more q2]
    have := f2 c hl last
    rw [Nat.zero_add] at this
    exact fines_more q1 q2 q3 this
end

theorem fines_at {x y d : Nat} : ∀ {l1 : List Mark} {m : Mark} {l2 : List Mark} {s t : Cnt}, fines x y d (l1 ++ m :: l2) s t = true → m.a = x → m.k.brings = true → Fine x d (s.run x l1) (t.run y l1) m = true
  | [], m, l2, s, t, h, h1, h2 => by
    simp only [List.nil_append, fines, Bool.and_eq_true] at h
    subst h1; simpa [h2, Cnt.run] using h.1
  | m' :: l1, m, l2, s, t, h, h1, h2 => by
    simp only [List.cons_append, fines, Bool.and_eq_true] at h
    exact fines_at (l1 := l1) h.2 h1 h2

/-! ## A thread's way -/
namespace Who
variable {u : Who}

/-- The marks of the `j`-th leg, and where the thread stands as it begins. -/
def marksAt (u : Who) (j : Nat) : List Mark := (u.sched j).elim [] (·.1.marks)
def stands (u : Who) (x : Nat) : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | j + 1 => (stands u x j).run x (u.marksAt j)

/-- Which half of the lanes, where a leg asks it. -/
def half (u : Who) : Bool := if u.w < 12 then decide (u.l % 4 ≠ 0) else decide (15 < u.l)

theorem turn_tag {i : Nat} (hi : i < u.turns) (h16 : u.w < 16) : (u.turn i).1 = turnTag u.w u.el u.half (decide (i + 1 = u.turns)) (i % 24) := by
  have e1 : i % 24 % 2 = i % 2 := by omega
  have e2 : i % 24 % 4 = i % 4 := by omega
  have e3 : i % 24 % 6 = i % 6 := by omega
  have e4 : i % 24 / 6 % 4 = i / 6 % 4 := by omega
  have e5 : i % 24 / 6 % 2 = i / 6 % 2 := by omega
  have h6 : i % 6 = 5 → (i / 6 + 1 = u.splits ↔ i + 1 = 6 * u.splits) := by omega
  unfold turns at hi ⊢
  unfold turn turnTag half last
  rw [e1, e2, e3, e4, e5]
  by_cases h0 : u.w = 0 ∨ u.w = 1
  · rw [ite_eq_left h0] at hi ⊢
    split at hi
    · rename_i he; rw [ite_eq_left he]; rcases h0 with h0 | h0 <;> simp [h0]
    · omega
  have h1 : ¬u.w = 0 := by omega
  have h2 : ¬u.w = 1 := by omega
  rw [ite_eq_right h0] at hi ⊢
  simp only [h1, h2, ite_false]
  by_cases h3 : u.w = 2
  · simp only [h3, ite_true]
    split <;> [rfl; (split <;> [(rename_i h; simp only [h6 h]); rfl])]
  simp only [h3, ite_false]
  by_cases h4 : u.w = 3
  · simp only [h4, ite_true]
  simp only [h4, ite_false]
  by_cases h5 : u.w < 12
  · simp only [h5, ite_true]
    split <;> [rfl; (split <;> [(rename_i h; simp only [h6 h]); rfl])]
  · simp only [h5, h16, ite_true, ite_false]

theorem go_marks {r v : Nat} (h : r ≠ 3) : (Tag.go r v).marks = [] := by
  unfold Tag.marks; split <;> first | rfl | (rename_i h'; cases h'; exact absurd rfl h) | (rename_i h' _; cases h'; exact absurd rfl h) | simp_all

/-- The first lines only start words. -/
theorem first_marks (u : Who) : ∀ m ∈ u.marksAt 1, ∃ n, m.k = .init n := by
  have : ∀ w < 5, ∀ el, ∀ m ∈ (Tag.first w el).marks, ∃ n, m.k = .init n := by
    intro w hw el m hm
    have h : ((List.range 5).all fun w => [true, false].all fun el => (Tag.first w el).marks.all fun m => match m.k with | .init _ => true | _ => false) = true := by decide +kernel
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h w (List.mem_range.2 hw)) el (by cases el <;> simp)) m hm
    split at this
    · exact ⟨_, ‹_›⟩
    · cases this
  exact this _ (by omega) _
theorem stands_six (u : Who) (x : Nat) : u.stands x 6 = ⟨0, 0, 0⟩ := by
  have hs : ∀ (t : Cnt) (l : List Mark), (∀ m ∈ l, ∃ n, m.k = .init n) → t.run x l = t := by
    intro t l
    induction l with
    | nil => intro _; rfl
    | cons m l ih =>
      intro h
      obtain ⟨n, hn⟩ := h m (.head _)
      have : t.step x m = t := by unfold Cnt.step; rw [hn]; cases Nat.beq m.a x <;> rfl
      change (t.step x m).run x l = t
      rw [this]; exact ih fun m' hm => h m' (.tail _ hm)
  have hf : ∀ m ∈ u.marksAt 1, ∃ n, m.k = .init n := u.first_marks
  simp only [stands, hs _ _ hf]; rfl

/-- **At the turns of its loop a thread stands as `stand` has it.** -/
theorem sched_loop {i : Nat} (hi : i < u.turns) (h16 : u.w < 16) (x : Nat) : u.stands x (7 + i) = stand u.w u.el u.half x i := by
  induction i with
  | zero =>
    have h0 := hi
    have hq : 0 < u.splits := by unfold turns at h0; split at h0 <;> (repeat' split at h0) <;> omega
    have h6 := u.stands_six x
    change (u.stands x 6).run x u.goes.marks = begins u.w u.el x
    rw [h6]
    unfold begins goes
    simp only [show ¬u.splits = 0 by omega, ite_false]
    by_cases h3 : u.w = 3
    · simp [h3]
    · simp only [h3, ite_false]
      (repeat' split) <;> first | rfl | (rw [go_marks (by omega)]; rfl)
  | succ i ih =>
    change (u.stands x (7 + i)).run x (u.marksAt (7 + i)) = _
    rw [ih (by omega), stand]
    unfold marksAt
    rw [sched_turn (by omega)]
    change Cnt.run x _ (u.turn i).1.marks = _
    rw [turn_tag (by omega) h16, decide_eq_false (by omega)]

theorem gate_marks {n : Nat} {x : Tag × Spot} (h : u.gate n = some x) : x.1.marks = [] := by
  unfold gate at h
  split at h
  · cases h; dsimp only; split <;> rfl
  · split at h
    · split at h <;> cases h; rfl
    · unfold round at h
      split at h
      · cases h; dsimp only; split <;> rfl
      split at h
      · cases h; rfl
      split at h <;> cases h; rfl
theorem tail_marks {n : Nat} {x : Tag × Spot} (h : u.tail n = some x) : x.1.marks = [] := by
  unfold tail at h
  split at h
  · split at h
    · cases h; dsimp only; split <;> rfl
    · split at h <;> cases h; rfl
  · split at h
    · split at h
      · cases h; rfl
      · exact gate_marks h
    · exact gate_marks h
theorem turn_marks (f : Fits u) {i : Nat} (h16 : ¬u.w < 16) : (u.turn i).1.marks = [] := by
  unfold turn
  simp only [show ¬u.w = 0 by omega, show ¬u.w = 1 by omega, show ¬u.w = 2 by omega, show ¬u.w = 3 by omega, show ¬u.w < 12 by omega, h16, ite_false]
  (repeat' split) <;> rfl

theorem turning_of (f : Fits u) (h : 0 < u.turns) (h16 : u.w < 16) : turning u.w u.el = true := by
  unfold turns at h; unfold turning
  cases he : u.el with
  | true => simp
  | false =>
    rw [he] at h
    have : ¬u.w < 2 := by intro h2; rw [ite_eq_left (by omega)] at h; simp at h
    simp only [Bool.not_false, Bool.and_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq]; exact this

/-- **What is so at each arrival**: only who holds the word arrives there, and it has waited at the prior word for as many phases as it needs, so that the arrival goes ahead only once its phase has begun. -/
theorem arrives (f : Fits u) {j : Nat} {l1 l2 : List Mark} {m : Mark} (h : u.marksAt j = l1 ++ m :: l2) (hm : m.k.brings = true) :
    holds m.a u.w u.el = true ∧ ∀ y d, (m.a, y, d) ∈ rests u.w u.el → Fine m.a d ((u.stands m.a j).run m.a l1) ((u.stands y j).run y l1) m = true := by
  have hin : m ∈ u.marksAt j := by rw [h]; simp
  by_cases h7 : j < 7
  · by_cases h6 : j = 6
    · subst h6
      simp only [stands_six]
      change m ∈ u.goes.marks at hin
      change u.goes.marks = _ at h
      by_cases h3 : u.w = 3
      · have hg : u.goes = .go 3 (if u.splits = 0 then 2 else if u.el then 0 else 1) := by unfold goes; simp [h3]
        rw [hg] at h hin
        by_cases h0 : u.splits = 0
        · simp only [h0, ite_true] at hin; cases hin
        simp only [h0, ite_false] at h hin
        have hb : ∀ b : Bool, b ∈ [true, false] := by decide
        have hw := List.mem_range.2 (show u.w < 16 by omega)
        constructor
        · have := List.all_eq_true.1 (List.all_eq_true.1 kept_all _ hw) _ (hb u.el)
          rw [Bool.and_eq_true] at this
          have := this.2
          simp only [h3, bne_self_eq_false, Bool.false_or] at this ⊢
          simpa [hm] using List.all_eq_true.1 this m hin
        · intro y d hr
          have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 scans_all _ hw) _ (hb u.el)) _ (hb u.half)
          rw [show turning u.w u.el = true by rw [h3]; cases u.el <;> rfl, Bool.not_true, Bool.false_or] at this
          have := List.all_eq_true.1 this _ hr
          unfold scans at this
          rw [Bool.and_eq_true] at this
          have := this.1
          simp only [h3, bne_self_eq_false, Bool.false_or, h] at this
          exact fines_at this rfl hm
      · obtain ⟨r, v, hg, hr⟩ : ∃ r v, u.goes = .go r v ∧ r ≠ 3 := by
          unfold goes; (repeat' split) <;> exact ⟨_, _, rfl, by omega⟩
        rw [hg, go_marks hr] at hin; cases hin
    · exfalso
      by_cases h1 : j = 1
      · subst h1; obtain ⟨n, hn⟩ := u.first_marks m hin; rw [hn] at hm; cases hm
      · have : u.marksAt j = [] := by have : j < 6 := by omega
                                      interval_cases j <;> first | rfl | exact absurd rfl h1
        rw [this] at hin; cases hin
  obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
  by_cases hi : i < u.turns
  · have hs : u.marksAt (7 + i) = (u.turn i).1.marks := by unfold marksAt; rw [sched_turn hi]; rfl
    by_cases h16 : u.w < 16
    · have ht := turning_of f (by omega) h16
      rw [hs, turn_tag hi h16] at h hin
      have hb : ∀ b : Bool, b ∈ [true, false] := by decide
      have hw := List.mem_range.2 h16
      constructor
      · have := List.all_eq_true.1 (List.all_eq_true.1 kept_all _ hw) _ (hb u.el)
        rw [ht, Bool.and_eq_true, Bool.not_true, Bool.false_or] at this
        have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this.1 _ (hb u.half)) _ (hb (decide (i + 1 = u.turns)))) _ (List.mem_range.2 (Nat.mod_lt i (show 0 < 24 by decide)))) m hin
        simpa [hm] using this
      · intro y d hr
        have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 scans_all _ hw) _ (hb u.el)) _ (hb u.half)
        rw [ht, Bool.not_true, Bool.false_or] at this
        have := scans_fine (List.all_eq_true.1 this _ hr) i (decide (i + 1 = u.turns))
        rw [sched_loop hi h16, sched_loop hi h16]
        rw [h] at this
        exact fines_at this rfl hm
    · rw [hs, turn_marks f h16] at hin; cases hin
  · exfalso
    unfold marksAt at hin
    rw [show 7 + i = 7 + u.turns + (i - u.turns) by omega, sched_tail] at hin
    cases hx : u.tail (i - u.turns) with
    | none => rw [hx] at hin; cases hin
    | some x => rw [hx] at hin; change m ∈ x.1.marks at hin; rw [tail_marks hx] at hin; cases hin
end Who
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Who.arrives
