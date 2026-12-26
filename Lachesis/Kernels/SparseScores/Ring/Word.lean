import Proofs.Kit.Phase

/-!
# Phases with mixed arrivals

A phase has one seat for each unit of participation. In a ring's word, `count` seats arrive, the first of them with the bytes that the phase's copies bring, and each other seat is a copy's completion, of its own number of bytes. The first seat may arrive for `extra` more. The invariant describes the word after *any subset* of a phase, including completions that precede the arrival in coherence. `step` checks the invariant against `Upd.eval`.

From `Proofs/Kit/Protocol/Word.lean`, whose two mbarrier modes are here one.
-/

namespace Lachesis.Exec.Ring

inductive Mode
  | ring (count : Nat) (parts : List Nat) (extra : Nat := 0)
  | bar (k n : Nat)
  deriving DecidableEq, Repr

namespace Mode

def slots : Mode → Nat
  | .ring c ps _ => c + ps.length
  | .bar _ c => c

def Valid : Mode → Prop
  | .ring c ps _ => 0 < c ∧ (∀ p ∈ ps, 0 < p) ∧ ps.sum < 2 ^ 20
  | .bar _ c => 0 < c

theorem valid_slots {d : Mode} (h : d.Valid) : 0 < d.slots := by
  cases d with
  | ring => exact Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _)
  | _ => exact h

def upd : Mode → Nat → Upd
  | .ring c ps x, p => if p = 0 then .mb (1 + x) ps.sum else if p < c then .mb 1 0 else .mb 0 (- ((ps.getD (p - c) 0 : Nat) : Int))
  | .bar k n, _ => .bar (k, none) 0 n 1

/-- The arrivals among the seats, and the bytes that have come. -/
def came (c : Nat) (S : Finset Nat) : Nat := (S.filter (· < c)).card
def brought (c : Nat) (ps : List Nat) (S : Finset Nat) : Nat := ∑ p ∈ S.filter (c ≤ ·), ps.getD (p - c) 0

/-- What the first seat arrives for beyond itself. -/
def lump (x : Nat) (S : Finset Nat) : Nat := if 0 ∈ S then x else 0

def debt (c : Nat) (ps : List Nat) (S : Finset Nat) : Int := (if 0 ∈ S then (ps.sum : Int) else 0) - brought c ps S

def state (d : Mode) (m : Nat) (S : Finset Nat) : Val :=
  match d with
  | .ring c ps x => .mbar ⟨c + x, m, c + x - (came c S + lump x S), debt c ps S⟩
  | .bar k _ => .bar ⟨List.replicate (m) 0, S.card, (if S.card = 0 then 0 else k, none), 0⟩

@[simp] theorem state_obj (d : Mode) (m S) : (d.state m S).obj = true := by cases d <;> rfl
@[simp] theorem state_phase (d : Mode) (m S) : (d.state m S).phase = m := by
  cases d <;> first | rfl | simp [state, Val.phase, BarState.phase]
@[simp] theorem upd_obj (d : Mode) (p) : (d.upd p).obj = true := by
  cases d
  · simp only [upd]; split <;> [rfl; (split <;> rfl)]
  · rfl

theorem upd_plain (d : Mode) (p) : (match d.upd p with | .alloc .. | .dealloc .. | .relinquish _ => true | _ => false) = false := by
  have : (∃ a x, d.upd p = .mb a x) ∨ ∃ k x n w, d.upd p = .bar k x n w := by
    cases d with
    | bar => exact .inr ⟨_, _, _, _, rfl⟩
    | ring c ps x =>
      left; unfold upd
      by_cases h : p = 0
      · exact ⟨_, _, if_pos h⟩
      · by_cases h' : p < c
        · exact ⟨_, _, (if_neg h).trans (if_pos h')⟩
        · exact ⟨_, _, (if_neg h).trans (if_neg h')⟩
  rcases this with ⟨a, x, h⟩ | ⟨k, x, n, w, h⟩ <;> rw [h]

private theorem sum_getD (ps : List Nat) : ∑ i ∈ Finset.range ps.length, ps.getD i 0 = ps.sum := by
  induction ps with
  | nil => rfl
  | cons x ps ih => rw [List.length_cons, Finset.sum_range_succ']; simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]; omega

private theorem sum_all (ps : List Nat) (c : Nat) : ∑ p ∈ (Finset.range (c + ps.length)).filter (c ≤ ·), ps.getD (p - c) 0 = ps.sum := by
  rw [← sum_getD]
  refine Finset.sum_nbij' (· - c) (c + ·) ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;> simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢ <;> omega

private theorem brought_le {c : Nat} {ps : List Nat} {S : Finset Nat} (hs : S ⊆ Finset.range (c + ps.length)) : brought c ps S ≤ ps.sum := by
  rw [← sum_all ps c]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hs)

private theorem brought_lt {c : Nat} {ps : List Nat} {S : Finset Nat} (hp : ∀ p ∈ ps, 0 < p) (hs : S ⊆ Finset.range (c + ps.length)) {q : Nat} (hq : c ≤ q) (hq' : q < c + ps.length) (hn : q ∉ S) :
    brought c ps S < ps.sum := by
  rw [← sum_all ps c]
  refine Finset.sum_lt_sum_of_subset (Finset.filter_subset_filter _ hs) (i := q) (by simp [hq, hq']) (by simp [hn]) ?_ (by simp)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hp _ (List.getElem_mem _)

private theorem brought_insert {c : Nat} {ps : List Nat} {S : Finset Nat} {p : Nat} (hn : p ∉ S) :
    brought c ps (insert p S) = brought c ps S + if c ≤ p then ps.getD (p - c) 0 else 0 := by
  unfold brought
  rw [Finset.filter_insert]
  split
  · rw [Finset.sum_insert (by simp [hn]), Nat.add_comm]
  · rfl

private theorem came_insert {c : Nat} {S : Finset Nat} {p : Nat} (hn : p ∉ S) : came c (insert p S) = came c S + if p < c then 1 else 0 := by
  unfold came
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hn])]
  · rfl

private theorem came_le {c n : Nat} {S : Finset Nat} (hs : S ⊆ Finset.range (c + n)) : came c S ≤ c := by
  have : S.filter (· < c) ⊆ Finset.range c := fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  simpa [came] using Finset.card_le_card this

private theorem came_lt {c n : Nat} {S : Finset Nat} (hs : S ⊆ Finset.range (c + n)) {p : Nat} (hp : p < c) (hn : p ∉ S) : came c S < c := by
  have : S.filter (· < c) ⊂ Finset.range c := ⟨fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2, fun h => hn (Finset.mem_filter.1 (h (Finset.mem_range.2 hp))).1⟩
  simpa [came] using Finset.card_lt_card this

private theorem txOk {x : Int} (h : x.natAbs < 2 ^ 20) : MbState.txOk x = true := by simpa [MbState.txOk] using h

private theorem getD_le {ps : List Nat} {i : Nat} : ps.getD i 0 ≤ ps.sum := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i ps.length with h | h
  · rw [List.getElem?_eq_getElem h]; exact List.le_sum_of_mem (List.getElem_mem h)
  · simp [List.getElem?_eq_none h]

private theorem ring_step {c : Nat} {ps : List Nat} {x0 : Nat} {p : Nat} {S : Finset Nat} (hv : (ring c ps x0).Valid) (hs : S ⊆ Finset.range (c + ps.length)) (hp : p < c + ps.length) (hn : p ∉ S) (m : Nat) :
    ((ring c ps x0).upd p).eval ((ring c ps x0).state m S) =
      some (if (insert p S).card = c + ps.length then (ring c ps x0).state (m+1) ∅ else (ring c ps x0).state m (insert p S)) := by
  obtain ⟨hc, hpos, hsum⟩ := hv
  have hT : insert p S ⊆ Finset.range (c + ps.length) := Finset.insert_subset (Finset.mem_range.mpr hp) hs
  have b1 := brought_le hs; have b2 := brought_le hT
  have c1 := came_le hs; have c2 := came_le hT
  have bi := brought_insert (c := c) (ps := ps) hn; have ci := came_insert (c := c) hn
  have g := getD_le (ps := ps) (i := p - c)
  have hl0 : lump x0 S ≤ x0 := by unfold lump; split <;> omega
  have hl1 : lump x0 (insert p S) ≤ x0 := by unfold lump; split <;> omega
  obtain ⟨a, x, hu, ha, hx⟩ : ∃ (a : Nat) (x : Int), (ring c ps x0).upd p = .mb a x ∧ a + lump x0 S = (if p < c then 1 else 0) + lump x0 (insert p S) ∧ debt c ps (insert p S) = debt c ps S + x := by
    simp only [upd, debt, bi]
    split
    · subst p; exact ⟨_, _, rfl, by simp [hc, lump, hn], by simp only [hn, Finset.mem_insert_self, ↓reduceIte, Nat.not_le.2 hc]; omega⟩
    · rename_i h0
      have : (0 ∈ insert p S) ↔ 0 ∈ S := by simp [Finset.mem_insert, Ne.symm h0]
      simp only [this, lump]
      split
      · rename_i h; exact ⟨_, _, rfl, rfl, by simp [Nat.not_le.2 h]⟩
      · rename_i h; exact ⟨_, _, rfl, rfl, by simp only [show c ≤ p by omega, ↓reduceIte]; push_cast; omega⟩
  have all : came c (insert p S) = c ∧ debt c ps (insert p S) = 0 ↔ (insert p S).card = c + ps.length := by
    constructor
    · rintro ⟨h1, h2⟩
      suffices insert p S = Finset.range (c + ps.length) by rw [this, Finset.card_range]
      refine Finset.Subset.antisymm hT fun q hq => ?_
      by_contra hqn
      rcases Nat.lt_or_ge q c with h | h
      · have := came_lt hT h hqn; omega
      · have h3 := brought_lt hpos hT h (Finset.mem_range.1 hq) hqn
        have h0 : 0 ∈ insert p S := by by_contra h0; have := came_lt hT hc h0; omega
        simp only [debt, h0, ↓reduceIte] at h2; omega
    · intro h
      have e := Finset.eq_of_subset_of_card_le hT (by rw [h, Finset.card_range])
      rw [e]
      constructor
      · have : (Finset.range (c + ps.length)).filter (· < c) = Finset.range c := by ext q; simp; omega
        rw [came, this, Finset.card_range]
      · rw [debt, brought, sum_all]; simp [show 0 < c + ps.length by omega]
  have hall : came c (insert p S) = c → lump x0 (insert p S) = x0 := fun h => by
    have : 0 ∈ insert p S := by by_contra h0; have := came_lt hT hc h0; omega
    simp [lump, this]
  have hd : came c S + lump x0 S + a = came c (insert p S) + lump x0 (insert p S) := by rw [ci]; omega
  have hle : a ≤ c + x0 - (came c S + lump x0 S) := by omega
  have ab (T : Finset Nat) (h : brought c ps T ≤ ps.sum) : (debt c ps T).natAbs < 2 ^ 20 := by unfold debt; split <;> omega
  have hxs : x.natAbs < 2 ^ 20 := by
    have : x = debt c ps (insert p S) - debt c ps S := by omega
    by_cases h0 : p = 0
    · subst p; simp only [upd, ↓reduceIte, Upd.mb.injEq] at hu; omega
    · simp only [upd, h0, ↓reduceIte] at hu
      split at hu <;> simp only [Upd.mb.injEq] at hu <;> omega
  have hor : debt c ps S ≤ 0 ∨ 0 ≤ debt c ps S + x ∨ a < c + x0 - (came c S + lump x0 S) := by
    by_cases h0 : 0 ∈ S
    · refine .inr (.inl ?_); rw [← hx]; unfold debt; rw [ite_eq_left (Finset.mem_insert_of_mem h0)]; omega
    · refine .inl ?_; unfold debt; rw [ite_eq_right h0]; omega
  rw [← hx] at hor
  have h0 : (ring c ps x0).state (m+1) ∅ = .mbar ⟨c + x0, m+1, c + x0, 0⟩ := by simp [state, came, debt, brought, lump]
  rw [hu, h0]
  simp only [state, Upd.eval, Upd.mbStep, hle, txOk hxs, hor, true_and, and_true, ← hx, txOk (ab _ b2), ↓reduceIte, MbState.step, Option.some.injEq]
  rw [show c + x0 - (came c S + lump x0 S) - a = c + x0 - (came c (insert p S) + lump x0 (insert p S)) by omega]
  by_cases h : (insert p S).card = c + ps.length
  · obtain ⟨h1, h2⟩ := all.2 h
    simp only [h, h1, h2, hall h1, Nat.sub_self, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · have : ¬(came c (insert p S) = c ∧ debt c ps (insert p S) = 0) := fun k => h (all.1 k)
    have h' : ((c + x0 - (came c (insert p S) + lump x0 (insert p S)) == 0) && (debt c ps (insert p S) == 0)) = false := by
      rw [Bool.and_eq_false_iff]; simp only [beq_eq_false_iff_ne]; omega
    simp only [h, h', ↓reduceIte, Bool.false_eq_true]

theorem step {d : Mode} {S : Finset Nat} {p : Nat} (hv : d.Valid)
    (hs : S ⊆ Finset.range d.slots) (hp : p < d.slots) (hn : p ∉ S) (m : Nat) :
    (d.upd p).eval (d.state m S) =
      some (if (insert p S).card = d.slots then d.state (m+1) ∅ else d.state m (insert p S)) := by
  cases d with
  | ring => exact ring_step hv hs hp hn m
  | bar k n =>
    have hlt := Finset.card_lt_card (show S ⊂ Finset.range (bar k n).slots from
      ⟨hs, fun h => hn (h (Finset.mem_range.mpr hp))⟩)
    rw [Finset.card_range] at hlt
    change S.card < n at hlt
    have : S.card = 0 ∨ ((if S.card = 0 then 0 else k), (none : Option AluOp)) = (k, none) := by split <;> simp [*]
    simp only [slots, upd, state, Upd.eval, BarState.arrive, this, ite_true, Finset.card_insert_of_notMem hn]
    simp [List.replicate_succ']
    split <;> split <;> first | omega | rfl

end Mode
#print axioms Mode.step
end Lachesis.Exec.Ring
