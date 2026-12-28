import Kernels.MegaMhc.Counts
import Kernels.MegaMhc.Ways

/-! # Where a thread stands before each of its steps

`W.arrs u x i` is how many arrivals at the word of address `x` the steps of thread `u` before its step `i` make, and `W.hops u x i` how many phases of it the waits among them say are over. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem marks_sane : (Tag.all.all fun t => decide (t.marks.Pairwise fun a b => a.o < b.o) && t.marks.all fun m => Nat.blt m.o t.log.len && words.contains m.a) = true := by decide +kernel
theorem Tag.marks_sorted {t : Tag} (h : t.ok = true) : t.marks.Pairwise (fun a b => a.o < b.o) := by
  have := List.all_eq_true.1 marks_sane t (Tag.mem_all t h)
  rw [Bool.and_eq_true] at this; exact of_decide_eq_true this.1
theorem Tag.mark_in {t : Tag} (h : t.ok = true) {m : Mark} (hm : m ∈ t.marks) : m.o < t.log.len ∧ m.a ∈ words := by
  have := List.all_eq_true.1 marks_sane t (Tag.mem_all t h)
  rw [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 m hm
  rw [Bool.and_eq_true, Nat.blt_eq] at this
  exact ⟨this.1, List.contains_iff_mem.1 this.2⟩

theorem sorted_one : ∀ {l : List Mark}, l.Pairwise (fun a b => a.o < b.o) → ∀ {m m' : Mark}, m ∈ l → m' ∈ l → m.o = m'.o → m = m'
  | a :: l, h, m, m', h1, h2, h3 => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 h1 with e1 | e1 <;> rcases List.mem_cons.1 h2 with e2 | e2
    · rw [e1, e2]
    · have := h.1 _ e2; subst e1; omega
    · have := h.1 _ e1; subst e2; omega
    · exact sorted_one h.2 e1 e2 h3
/-- The marks before offset `o`. -/
def upto (l : List Mark) (o : Nat) : List Mark := l.filter fun m => Nat.blt m.o o
theorem upto_none {l : List Mark} {o : Nat} (h : ∀ m ∈ l, o ≤ m.o) : upto l o = [] := by
  rw [upto, List.filter_eq_nil_iff]; intro m hm; have := h m hm; rw [Nat.blt_eq]; omega
theorem upto_all {l : List Mark} {o : Nat} (h : ∀ m ∈ l, m.o < o) : upto l o = l := by
  rw [upto, List.filter_eq_self]; intro m hm; rw [Nat.blt_eq]; exact h m hm
theorem upto_at : ∀ {l1 : List Mark} {m : Mark} {l2 : List Mark}, (l1 ++ m :: l2).Pairwise (fun a b => a.o < b.o) → upto (l1 ++ m :: l2) m.o = l1 ∧ upto (l1 ++ m :: l2) (m.o + 1) = l1 ++ [m] := by
  intro l1 m l2 h
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 h
  rw [List.pairwise_cons] at h2
  have e1 : ∀ o, upto (l1 ++ m :: l2) o = upto l1 o ++ upto (m :: l2) o := fun o => List.filter_append ..
  constructor
  · rw [e1, upto_all fun a ha => h3 a ha m (.head _), upto_none fun a ha => by rcases List.mem_cons.1 ha with rfl | ha <;> [exact le_rfl; exact (h2.1 a ha).le], List.append_nil]
  · rw [e1, upto_all fun a ha => by have := h3 a ha m (.head _); omega]
    have : upto (m :: l2) (m.o + 1) = m :: upto l2 (m.o + 1) := List.filter_cons_of_pos (by simp [Nat.blt_eq])
    rw [this, upto_none fun a ha => h2.1 a ha]
theorem upto_skip {l : List Mark} {o : Nat} (h : ∀ m ∈ l, m.o ≠ o) : upto l (o + 1) = upto l o := by
  refine List.filter_congr fun m hm => ?_
  have := h m hm
  rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]; omega

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (u : Threads S)

theorem tag_ok {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) : x.1.ok = true := Who.okay (W.fits u) h
theorem tag_whole {j i : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (hi : i ≤ j) : ∃ y, W.tag u i = some y := by
  induction j generalizing x with
  | zero => obtain rfl : i = 0 := by omega
            exact ⟨_, h⟩
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact ⟨_, h⟩
    · obtain ⟨a, ha⟩ := (W.route_ok u).whole (W.route_some u h)
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ha
      exact ih hy (by omega)
theorem base_lt {j j' : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (hj : j < j') : W.base u j + x.1.log.len ≤ W.base u j' := by
  rw [← W.base_next u h]; exact Route.base_mono _ hj
/-- A step is of one leg. -/
theorem leg_one {j j' o o' : Nat} {x x' : Tag × Spot} (h : W.tag u j = some x) (h' : W.tag u j' = some x') (ho : o < x.1.log.len) (ho' : o' < x'.1.log.len) (he : W.base u j + o = W.base u j' + o') : j = j' ∧ o = o' := by
  rcases Nat.lt_trichotomy j j' with hj | rfl | hj
  · have := W.base_lt u h hj; omega
  · exact ⟨rfl, by omega⟩
  · have := W.base_lt u h' hj; omega

/-- Step `i` is the one of mark `m`. -/
def Marks (i : Nat) (m : Mark) : Prop := ∃ j x, W.tag u j = some x ∧ m ∈ x.1.marks ∧ i = W.base u j + m.o
theorem marks_one {i : Nat} {m m' : Mark} (h : W.Marks u i m) (h' : W.Marks u i m') : m = m' := by
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  obtain ⟨j', x', h1', h2', h3⟩ := h'
  obtain ⟨rfl, h4⟩ := W.leg_one u h1 h1' (Tag.mark_in (W.tag_ok u h1) h2).1 (Tag.mark_in (W.tag_ok u h1') h2').1 h3
  cases h1.symm.trans h1'
  exact sorted_one (Tag.marks_sorted (W.tag_ok u h1)) h2 h2' h4

open Classical in
noncomputable def markAt (i : Nat) : Option Mark := if h : ∃ m, W.Marks u i m then some h.choose else none
theorem markAt_some {i : Nat} {m : Mark} : W.markAt u i = some m ↔ W.Marks u i m := by
  unfold markAt
  split
  · rename_i h
    exact ⟨fun h' => by cases h'; exact h.choose_spec, fun h' => congrArg some (W.marks_one u h.choose_spec h')⟩
  · rename_i h; exact ⟨nofun, fun h' => (h ⟨_, h'⟩).elim⟩

/-- Where the thread stands at the word before its step `i`. -/
noncomputable def cnt (x : Nat) : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | i + 1 => (W.markAt u i).elim (cnt x i) fun m => (cnt x i).step x m

/-- **Inside a leg** it is where the thread stands at the leg's beginning, and the leg's marks so far. -/
theorem cnt_leg (a : Nat) {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {o : Nat} (ho : o ≤ x.1.log.len) :
    W.cnt u a (W.base u j + o) = ((W.who u).stands a (j + (W.who u).skip)).run a (upto x.1.marks o) := by
  have inner : ∀ {j : Nat} {x : Tag × Spot}, W.tag u j = some x → W.cnt u a (W.base u j) = (W.who u).stands a (j + (W.who u).skip) → ∀ o ≤ x.1.log.len, W.cnt u a (W.base u j + o) = ((W.who u).stands a (j + (W.who u).skip)).run a (upto x.1.marks o) := by
    intro j x h h0 o
    induction o with
    | zero => intro _; rw [upto_none fun _ _ => Nat.zero_le _]; exact h0
    | succ o ih =>
      intro ho
      rw [← Nat.add_assoc, cnt, ih (by omega)]
      by_cases hm : ∃ m ∈ x.1.marks, m.o = o
      · obtain ⟨m, hm, rfl⟩ := hm
        rw [(W.markAt_some u).2 ⟨j, x, h, hm, rfl⟩]
        obtain ⟨l1, l2, hl⟩ := List.append_of_mem hm
        have hs := Tag.marks_sorted (W.tag_ok u h)
        rw [hl] at hs ⊢
        rw [(upto_at hs).1, (upto_at hs).2]
        simp [Cnt.run]
      · have : W.markAt u (W.base u j + o) = none := by
          cases he : W.markAt u (W.base u j + o) with
          | none => rfl
          | some m =>
            obtain ⟨j', x', h1, h2, h3⟩ := (W.markAt_some u).1 he
            obtain ⟨rfl, h4⟩ := W.leg_one u h h1 (by omega) (Tag.mark_in (W.tag_ok u h1) h2).1 h3
            cases h.symm.trans h1
            exact (hm ⟨m, h2, h4.symm⟩).elim
        rw [this, upto_skip fun m h1 h2 => hm ⟨m, h1, h2⟩]; rfl
  refine inner h ?_ o ho
  clear ho o
  induction j generalizing x with
  | zero =>
    change (⟨0, 0, 0⟩ : Cnt) = _
    unfold Who.skip; split <;> rfl
  | succ j ih =>
    obtain ⟨y, hy⟩ := W.tag_whole u h (Nat.le_succ j)
    rw [W.base_next u hy, inner hy (ih hy) _ le_rfl, upto_all fun m hm => (Tag.mark_in (W.tag_ok u hy) hm).1, Nat.add_right_comm j 1]
    change _ = Cnt.run a _ (((W.who u).sched (j + (W.who u).skip)).elim [] (·.1.marks))
    rw [show (W.who u).sched (j + (W.who u).skip) = some y from hy]; rfl

/-- **How many arrivals at the word of address `x` the thread has made before its step `i`**, and how many phases of it its waits have told it are over. -/
noncomputable def arrs (x i : Nat) : Nat := (W.cnt u x i).a
noncomputable def hops (x i : Nat) : Nat := (W.cnt u x i).h

/-- **What an arrival's step finds.** -/
theorem arrives {i : Nat} {m : Mark} (h : W.Marks u i m) (hm : m.k.brings = true) :
    holds m.a (W.who u).w (W.who u).el = true ∧ ∀ y d, (m.a, y, d) ∈ rests (W.who u).w (W.who u).el → Fine m.a d (W.cnt u m.a i) (W.cnt u y i) m = true := by
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem h2
  have hs := Tag.marks_sorted (W.tag_ok u h1)
  have hma : (W.who u).marksAt (j + (W.who u).skip) = l1 ++ m :: l2 := by unfold Who.marksAt; rw [show (W.who u).sched (j + (W.who u).skip) = some x from h1]; exact hl
  have hlen := (Tag.mark_in (W.tag_ok u h1) h2).1.le
  obtain ⟨h3, h4⟩ := Who.arrives (W.fits u) hma hm
  refine ⟨h3, fun y d hr => ?_⟩
  rw [W.cnt_leg u _ h1 hlen, W.cnt_leg u _ h1 hlen, hl, (upto_at (hl ▸ hs)).1]
  exact h4 y d hr

/-! ## The counts step by step -/
theorem _root_.Lachesis.MegaMhc.Cnt.step_le (x : Nat) (s : Cnt) (m : Mark) : s.a ≤ (s.step x m).a ∧ s.h ≤ (s.step x m).h ∧ (s.step x m).h ≤ s.h + 1 ∧ (s.h ≠ (s.step x m).h → m.a = x ∧ ∃ b, m.k = .hop b) := by
  unfold Cnt.step
  cases he : Nat.beq m.a x
  · simp
  · rw [Nat.beq_eq] at he
    cases hk : m.k <;> simp only [Bool.cond_true] <;> try (simp; done)
    cases ((s.h % 2).beq 0 == _) <;> simp [he]
theorem _root_.Lachesis.MegaMhc.Cnt.step_hop {s : Cnt} {m : Mark} {b : Bool} (h : m.k = .hop b) : ((s.step m.a m).h % 2 == 0) = b ∧ (s.step m.a m).a = s.a ∧ (s.step m.a m).c = s.c := by
  unfold Cnt.step
  rw [Nat.beq_refl, Bool.cond_true, h]
  simp only
  cases he : ((s.h % 2).beq 0 == b)
  · refine ⟨?_, rfl, rfl⟩
    simp only [Bool.cond_false]
    rcases Nat.mod_two_eq_zero_or_one s.h with h1 | h1
    · rw [h1] at he; rw [show (s.h + 1) % 2 = 1 by omega]; cases b <;> first | rfl | cases he
    · rw [h1] at he; rw [show (s.h + 1) % 2 = 0 by omega]; cases b <;> first | rfl | cases he
  · exact ⟨eq_of_beq he, rfl, rfl⟩
theorem cnt_at {i : Nat} {m : Mark} (h : W.Marks u i m) (x : Nat) : W.cnt u x (i + 1) = (W.cnt u x i).step x m := by rw [cnt, (W.markAt_some u).2 h]; rfl
theorem cnt_step (x i : Nat) : W.cnt u x (i + 1) = W.cnt u x i ∨ ∃ m, W.Marks u i m ∧ W.cnt u x (i + 1) = (W.cnt u x i).step x m := by
  cases h : W.markAt u i with
  | none => left; rw [cnt, h]; rfl
  | some m => exact .inr ⟨m, (W.markAt_some u).1 h, W.cnt_at u ((W.markAt_some u).1 h) x⟩
theorem cnt_mono (x : Nat) {i i' : Nat} (h : i ≤ i') : W.arrs u x i ≤ W.arrs u x i' ∧ W.hops u x i ≤ W.hops u x i' := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step n _ ih =>
    unfold arrs hops at ih ⊢
    rcases W.cnt_step u x n with h | ⟨m, -, h⟩ <;> rw [Nat.succ_eq_add_one, h]
    · exact ih
    · exact ⟨ih.1.trans (Cnt.step_le ..).1, ih.2.trans (Cnt.step_le ..).2.1⟩
/-- **Each phase that a thread's waits have told it of is one wait's.** -/
theorem hop_back {x k : Nat} : ∀ {i : Nat}, 0 < k → k ≤ W.hops u x i → ∃ i' < i, ∃ m b, W.Marks u i' m ∧ m.a = x ∧ m.k = .hop b ∧ W.hops u x (i' + 1) = k
  | 0, h0, h => by change k ≤ 0 at h; omega
  | i + 1, h0, h => by
    by_cases h1 : k ≤ W.hops u x i
    · obtain ⟨i', h2, h3⟩ := hop_back h0 h1; exact ⟨i', by omega, h3⟩
    · rcases W.cnt_step u x i with h2 | ⟨m, h2, h3⟩
      · unfold hops at h h1; rw [h2] at h; omega
      · obtain ⟨-, h5, h6, h7⟩ := Cnt.step_le x (W.cnt u x i) m
        unfold hops at h h1
        rw [h3] at h
        obtain ⟨e1, b, e2⟩ := h7 (by omega)
        exact ⟨i, Nat.lt_succ_self i, m, b, h2, e1, e2, by unfold hops; rw [h3]; omega⟩

/-- What the arrivals and copies of one word leave tells them apart. -/
def _root_.Lachesis.MegaMhc.Cnt.Below (s s' : Cnt) : Prop := s.a < s'.a ∨ s.a = s'.a ∧ s.c ≤ s'.c
theorem cnt_below (x : Nat) {i i' : Nat} (h : i ≤ i') : (W.cnt u x i).Below (W.cnt u x i') := by
  induction h with
  | refl => exact .inr ⟨rfl, le_rfl⟩
  | @step n _ ih =>
    have : (W.cnt u x n).Below (W.cnt u x (n + 1)) := by
      rcases W.cnt_step u x n with h | ⟨m, -, h⟩ <;> rw [h]
      · exact .inr ⟨rfl, le_rfl⟩
      · unfold Cnt.step Cnt.Below
        cases Nat.beq m.a x
        · exact .inr ⟨rfl, le_rfl⟩
        · cases m.k with
          | hop b => simp only [Bool.cond_true]; cases (((W.cnt u x n).h % 2).beq 0 == b) <;> exact .inr ⟨rfl, le_rfl⟩
          | _ => simp
    rw [Nat.succ_eq_add_one]; unfold Cnt.Below at *; omega
/-- **A thread's arrivals at a word differ in their phase, its copies in the phase or their number.** -/
theorem brings_one {i i' : Nat} {m m' : Mark} (h : W.Marks u i m) (h' : W.Marks u i' m') (hm : m.k.brings = true) (hm' : m'.k.brings = true) (ha : m.a = m'.a) (e : W.arrs u m.a i = W.arrs u m.a i')
    (hc : (∃ b, m.k = .cp b) ∧ (∃ b, m'.k = .cp b) ∧ (W.cnt u m.a i).c = (W.cnt u m.a i').c ∨ (∀ b, m.k ≠ .cp b) ∧ ∀ b, m'.k ≠ .cp b) : i = i' := by
  have key : ∀ {i i' : Nat} {m m' : Mark}, W.Marks u i m → m.k.brings = true → m.a = m'.a → W.arrs u m.a i = W.arrs u m.a i' → ((∃ b, m.k = .cp b) ∧ (∃ b, m'.k = .cp b) ∧ (W.cnt u m.a i).c = (W.cnt u m.a i').c ∨ (∀ b, m.k ≠ .cp b) ∧ ∀ b, m'.k ≠ .cp b) → ¬i < i' := by
    intro i i' m m' h hm ha e hc hlt
    have h1 := W.cnt_below u m.a (show i + 1 ≤ i' from hlt)
    rw [W.cnt_at u h] at h1
    unfold arrs at e
    unfold Cnt.step Cnt.Below at h1
    rw [Nat.beq_refl, Bool.cond_true] at h1
    cases hk : m.k with
    | cp b => rw [hk] at h1; simp only at h1; rcases hc with ⟨-, -, hc⟩ | ⟨hc, -⟩ <;> [omega; exact hc b hk]
    | arr n x => rw [hk] at h1; simp only at h1; omega
    | com => rw [hk] at h1; simp only at h1; omega
    | _ => rw [hk] at hm; cases hm
  rcases Nat.lt_trichotomy i i' with h1 | h1 | h1
  · exact (key h hm ha e hc h1).elim
  · exact h1
  · refine (key h' hm' ha.symm (ha ▸ e.symm) ?_ h1).elim
    rw [← ha]
    rcases hc with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> [exact .inl ⟨a2, a1, a3.symm⟩; exact .inr ⟨a2, a1⟩]
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.brings_one
