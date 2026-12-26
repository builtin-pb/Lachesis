import Kernels.MegaMoeEightGpus.Ranks.Board
import Kernels.MegaMoeEightGpus.Ring.Induction

/-!
# A word that updates change one after another

Updates of a word, atomic with each other and with whoever polls it, change what stands there one after another, from nothing on; what others have left there before counts as nothing (`stale`). So whoever reads a number there reads what a chain of updates has made, and each of these has reached it (`Chain.told`). For a word of marks (`Chain.marks`): each bit that is up was made by a mark that it has heard; for a counter (`Chain.count`): the number is the sum of what it has heard. -/

namespace Lachesis.Exec
open Classical

variable {I : Ids} {E : Type} {G : Exec I E}

/-- Write `w` leaves 0 at byte `l`. -/
def LeavesNone (G : Exec I E) (w : E) (l : I.Loc) : Prop := ∀ i, (G.fp w)[i]? = some l → (G.wv w).part 8 i = some 0

/-- **The word `fp` and its uses**: `upd a`, `a` makes of the number `n` there the number `step a n`; `rd e`, `e` reads it. -/
structure Chain (G : Exec I E) (fp : List I.Loc) (upd rd : E → Prop) (step : E → Nat → Nat) : Prop where
  ne : fp ≠ []
  bits : ∀ l ∈ fp, (G.space l).bits = 8
  reads : ∀ {e}, rd e → G.Reads e ∧ G.fp e = fp
  upds : ∀ {a}, upd a → rd a ∧ G.Writes a ∧ ¬G.IsInit a ∧ ∀ n, G.rv a = .num n → step a n < 2 ^ (8 * fp.length) ∧ G.wv a = .num (step a n)
  strong : ∀ {a e}, upd a → rd e → G.MorallyStrong a e
  /-- What a read finds is an update's, or older than all updates and nothing. -/
  source : ∀ {w l e}, rd e → G.rf w l e → upd w ∨ LeavesNone G w l ∧ ∀ a, upd a → G.co w a

variable {fp : List I.Loc} {upd rd : E → Prop} {step : E → Nat → Nat}

/-- A read all of whose bytes come from writes that leave nothing there gives 0. -/
theorem Admitted.reads_none (h : G.Admitted) {e : E} (h1 : G.Reads e) (bits : ∀ l ∈ G.fp e, (G.space l).bits = 8) (from_ : ∀ {w l}, G.rf w l e → LeavesNone G w l) : G.rv e = .num 0 := by
  have src : ∀ {w l}, G.rf w l e → ∃ i, (G.fp w)[i]? = some l ∧ (G.wv w).part 8 i = some 0 := fun hrf => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (h.wf.rf_wf _ _ _ hrf).2.2.1
    exact ⟨i, hi, from_ hrf i hi⟩
  rcases h.wf.rv_wf e h1 with ⟨ho, w, l, hrf, hv⟩ | ⟨⟨n, hn, hlt⟩, parts⟩
  · obtain ⟨i, -, hw⟩ := src hrf
    rw [hv] at ho
    cases hx : G.wv w <;> rw [hx] at hw ho <;> first | cases hw | cases ho
  rw [hn]; congr 1
  rw [width_sum bits] at hlt
  refine num_eq_of_parts (k := 8) hlt (Nat.two_pow_pos _) fun i hi => ?_
  have hm : (G.fp e)[i] ∈ G.fp e := List.getElem_mem hi
  obtain ⟨w, hrf⟩ := h.wf.rf_total e _ h1 hm
  obtain ⟨j, hj, hw⟩ := src hrf
  have := (parts w _ hrf).2 i j 0 (List.getElem?_eq_getElem hi) hj (by rw [bits _ hm]; exact hw)
  rw [bits _ hm, hn, Val.part, Option.some.injEq] at this
  rw [this]; simp [Lachesis.bits]

/-- **What a read of the word says**: 0, or what one update has made of the number that it read. -/
theorem Chain.one (c : Chain G fp upd rd step) (h : G.Admitted) {e : E} (he : rd e) :
    G.rv e = .num 0 ∨ ∃ a, upd a ∧ G.Hop a e ∧ ∀ n, G.rv a = .num n → G.rv e = .num (step a n) := by
  obtain ⟨h1, h2⟩ := c.reads he
  have hin : ∀ l, G.In e l ↔ l ∈ fp := fun l => by unfold In; rw [h2]
  by_cases h0 : ∀ w l, G.rf w l e → ¬upd w
  · left
    exact h.reads_none h1 (by rw [h2]; exact c.bits) fun hrf => ((c.source he hrf).resolve_left (h0 _ _ hrf)).1
  · simp only [not_forall, not_not] at h0
    obtain ⟨a, l0, hrf, ha⟩ := h0
    right
    obtain ⟨-, u2, u3, u4⟩ := c.upds ha
    have fa : G.fp a = fp := (c.reads (c.upds ha).1).2
    have all : ∀ l, G.In e l → G.rf a l e := fun l hl => by
      obtain ⟨w, hw⟩ := h.wf.rf_total e l h1 hl
      by_cases hwa : w = a
      · exact hwa ▸ hw
      exfalso
      obtain ⟨w1, -, w3, -⟩ := h.wf.rf_wf _ _ _ hw
      have hal : G.In a l := by unfold In; rw [fa]; exact (hin l).1 hl
      have no := h.atomic hw (.inl (c.strong ha he).symm) (.inr ⟨_, hrf⟩)
      rcases c.source he hw with hu | ⟨-, hu⟩
      · rcases h.wf.co_total _ _ w1 u2 ⟨l, w3, hal⟩ hwa with h8 | h8
        · exact no h8
        · exact h.atomic hrf (.inl (c.strong hu he).symm) (.inr ⟨_, hw⟩) h8
      · exact no (hu a ha)
    refine ⟨a, ha, ⟨⟨⟨_, hrf⟩, all⟩, c.strong ha he⟩, fun n hn => ?_⟩
    obtain ⟨u5, u6⟩ := u4 n hn
    rw [h.rv_eq h1 all (fa.trans h2.symm) (.inr ⟨_, 8, u6, by rw [h2]; exact c.bits, by rw [h2]; exact u5⟩), u6]

/-- What has reached a reader of the word by the word. -/
theorem hops_before {a e : E} (h : Relation.TransGen G.Hop a e) : G.Before a e := by
  induction h with
  | single h => exact .single (.inr (.inr h.1.1))
  | tail _ h ih => exact ih.tail (.inr (.inr h.1.1))

/-- **Induction along the chain**: what holds of a read of nothing, and is carried over by an update, holds of every read. -/
theorem Chain.told (c : Chain G fp upd rd step) (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {P : E → Nat → Prop} (none_ : ∀ {e}, rd e → P e 0)
    (next : ∀ {a e n}, upd a → rd e → G.Hop a e → G.rv a = .num n → P a n → P e (step a n)) : ∀ e, rd e → ∃ n, G.rv e = .num n ∧ P e n := by
  refine Ring.before_induction h fin fun e ih he => ?_
  rcases c.one h he with h0 | ⟨a, ha, hop, hv⟩
  · exact ⟨0, h0, none_ he⟩
  · obtain ⟨u1, -, u3, -⟩ := c.upds ha
    obtain ⟨n, h1, h2⟩ := ih a (.single (.inr (.inr hop.1.1))) u3 u1
    exact ⟨_, hv n h1, next ha he hop h1 h2⟩

/-- **A word of marks**: each bit that is up in what a read finds was made by a mark that has reached it. -/
theorem Chain.marks (c : Chain G fp upd rd step) (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {q : Nat} {bit : E → Prop} (hs : ∀ {a n}, upd a → (step a n).testBit q = true → bit a ∨ n.testBit q = true) {e : E} (he : rd e) {n : Nat} (hn : G.rv e = .num n) (hq : n.testBit q = true) :
    ∃ a, upd a ∧ bit a ∧ Relation.TransGen G.Hop a e := by
  obtain ⟨m, h1, h2⟩ := c.told h fin (P := fun e n => n.testBit q = true → ∃ a, upd a ∧ bit a ∧ Relation.TransGen G.Hop a e) (fun _ h => by simp at h) (fun {a e n} ha _ hop _ ih hb => by
    rcases hs ha hb with h1 | h1
    · exact ⟨a, ha, h1, .single hop⟩
    · obtain ⟨b, h2, h3, h4⟩ := ih h1; exact ⟨b, h2, h3, h4.tail hop⟩) e he
  rw [hn] at h1; cases h1
  exact h2 hq

/-- **A counter**: what a read finds is the sum of what adds that have reached it add. -/
theorem Chain.count (c : Chain G fp upd rd step) (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {amt : E → Nat} {m : Nat} (hs : ∀ {a n}, upd a → step a n = (n + amt a) % m) {e : E} (he : rd e) :
    ∃ (S : Finset E) (n : Nat), G.rv e = .num n ∧ (∀ a ∈ S, upd a ∧ Relation.TransGen G.Hop a e) ∧ n = (∑ a ∈ S, amt a) % m := by
  obtain ⟨n, h1, S, h2, h3⟩ := c.told h fin (P := fun e n => ∃ S : Finset E, (∀ a ∈ S, upd a ∧ Relation.TransGen G.Hop a e) ∧ n = (∑ a ∈ S, amt a) % m) (fun _ => ⟨∅, by simp, by simp⟩) (fun {a e n} ha _ hop _ ⟨S, h2, h3⟩ => by
    have ns : a ∉ S := fun hm => h.time.1 a (hops_before (h2 a hm).2)
    refine ⟨insert a S, fun b hb => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨ha, .single hop⟩
      · exact ⟨(h2 b hb).1, (h2 b hb).2.tail hop⟩
    · rw [hs ha, h3, Finset.sum_insert ns, Nat.mod_add_mod, Nat.add_comm (amt a)]) e he
  exact ⟨S, n, h1, h2, h3⟩

end Lachesis.Exec
