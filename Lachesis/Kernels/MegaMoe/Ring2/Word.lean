import Proofs.Kit.Phase

/-!
# Phases whose arrivals each announce their bytes

A phase has one seat for each unit of participation. In a ring's word the first seats arrive, seat `p` with the bytes `ann[p]` that it announces, and each other seat is a copy's completion, of its own number of bytes. The invariant describes the word after *any subset* of a phase, including completions that precede the arrivals in coherence. `step` checks the invariant against `Upd.eval`.

This is `Ring/` with two changes: every arrival announces bytes of its own, not the first alone; and a word has a mode for each phase (`Plan.mode`), where phases follow each other if what one leaves is what the next begins with (`Rules.next`). `Ring/` is the case of one mode for all phases, whose arrivals after the first announce 0.
-/

namespace Lachesis.Exec.Ring2

inductive Mode
  | ring (ann parts : List Nat)
  | bar (k n : Nat)
  deriving DecidableEq, Repr

namespace Mode

def slots : Mode → Nat
  | .ring as ps => as.length + ps.length
  | .bar _ c => c

def Valid : Mode → Prop
  | .ring as ps => 0 < as.length ∧ (∀ p ∈ ps, 0 < p) ∧ ps.sum < 2 ^ 20 ∧ as.sum = ps.sum
  | .bar _ c => 0 < c

theorem valid_slots {d : Mode} (h : d.Valid) : 0 < d.slots := by
  cases d with
  | ring => exact Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _)
  | _ => exact h

def upd : Mode → Nat → Upd
  | .ring as ps, p => if p < as.length then .mb 1 ((as.getD p 0 : Nat) : Int) else .mb 0 (- ((ps.getD (p - as.length) 0 : Nat) : Int))
  | .bar k n, _ => .bar (k, none) 0 n 1

/-- The arrivals among the seats, the bytes that they have announced, and the bytes that have come. -/
def came (c : Nat) (S : Finset Nat) : Nat := (S.filter (· < c)).card
def told (c : Nat) (as : List Nat) (S : Finset Nat) : Nat := ∑ p ∈ S.filter (· < c), as.getD p 0
def brought (c : Nat) (ps : List Nat) (S : Finset Nat) : Nat := ∑ p ∈ S.filter (c ≤ ·), ps.getD (p - c) 0

def debt (as ps : List Nat) (S : Finset Nat) : Int := (told as.length as S : Int) - brought as.length ps S

def state (d : Mode) (m : Nat) (S : Finset Nat) : Val :=
  match d with
  | .ring as ps => .mbar ⟨as.length, m, as.length - came as.length S, debt as ps S⟩
  | .bar k _ => .bar ⟨List.replicate (m) 0, S.card, (if S.card = 0 then 0 else k, none), 0⟩

@[simp] theorem state_obj (d : Mode) (m S) : (d.state m S).obj = true := by cases d <;> rfl
@[simp] theorem state_phase (d : Mode) (m S) : (d.state m S).phase = m := by
  cases d <;> first | rfl | simp [state, Val.phase, BarState.phase]
@[simp] theorem upd_obj (d : Mode) (p) : (d.upd p).obj = true := by
  cases d
  · simp only [upd]; split <;> rfl
  · rfl

theorem upd_plain (d : Mode) (p) : (match d.upd p with | .alloc .. | .dealloc .. | .relinquish _ => true | _ => false) = false := by
  have : (∃ a x, d.upd p = .mb a x) ∨ ∃ k x n w, d.upd p = .bar k x n w := by
    cases d with
    | bar => exact .inr ⟨_, _, _, _, rfl⟩
    | ring as ps =>
      left; unfold upd
      by_cases h : p < as.length
      · exact ⟨_, _, ite_eq_left h⟩
      · exact ⟨_, _, ite_eq_right h⟩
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

private theorem told_insert {c : Nat} {as : List Nat} {S : Finset Nat} {p : Nat} (hn : p ∉ S) :
    told c as (insert p S) = told c as S + if p < c then as.getD p 0 else 0 := by
  unfold told
  rw [Finset.filter_insert]
  split
  · rw [Finset.sum_insert (by simp [hn]), Nat.add_comm]
  · rfl

private theorem told_le (as : List Nat) (S : Finset Nat) : told as.length as S ≤ as.sum := by
  rw [← sum_getD as]
  exact Finset.sum_le_sum_of_subset fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2

private theorem came_insert {c : Nat} {S : Finset Nat} {p : Nat} (hn : p ∉ S) : came c (insert p S) = came c S + if p < c then 1 else 0 := by
  unfold came
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hn])]
  · rfl

private theorem came_sub (c : Nat) (S : Finset Nat) : S.filter (· < c) ⊆ Finset.range c := fun _ hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2
private theorem came_le (c : Nat) (S : Finset Nat) : came c S ≤ c := by simpa [came] using Finset.card_le_card (came_sub c S)

/-- Once all have arrived, all is announced. -/
private theorem came_all {as : List Nat} {S : Finset Nat} (h : came as.length S = as.length) : S.filter (· < as.length) = Finset.range as.length ∧ told as.length as S = as.sum := by
  have e := Finset.eq_of_subset_of_card_le (came_sub as.length S) (by rw [Finset.card_range]; exact h.ge)
  exact ⟨e, by rw [told, e, sum_getD]⟩

private theorem txOk {x : Int} (h : x.natAbs < 2 ^ 20) : MbState.txOk x = true := by simpa [MbState.txOk] using h

private theorem getD_le {ps : List Nat} {i : Nat} : ps.getD i 0 ≤ ps.sum := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i ps.length with h | h
  · rw [List.getElem?_eq_getElem h]; exact List.le_sum_of_mem (List.getElem_mem h)
  · simp [List.getElem?_eq_none h]

private theorem ring_step {as ps : List Nat} {p : Nat} {S : Finset Nat} (hv : (ring as ps).Valid) (hs : S ⊆ Finset.range (as.length + ps.length)) (hp : p < as.length + ps.length) (hn : p ∉ S) (m : Nat) :
    ((ring as ps).upd p).eval ((ring as ps).state m S) =
      some (if (insert p S).card = as.length + ps.length then (ring as ps).state (m+1) ∅ else (ring as ps).state m (insert p S)) := by
  obtain ⟨hc, hpos, hsum, heq⟩ := hv
  have hT : insert p S ⊆ Finset.range (as.length + ps.length) := Finset.insert_subset (Finset.mem_range.mpr hp) hs
  have b1 := brought_le hs; have b2 := brought_le hT
  have t1 := told_le as S; have t2 := told_le as (insert p S)
  have c1 := came_le as.length S; have c2 := came_le as.length (insert p S)
  have bi := brought_insert (c := as.length) (ps := ps) hn; have ci := came_insert (c := as.length) hn
  have ti := told_insert (c := as.length) (as := as) hn
  have g := getD_le (ps := ps) (i := p - as.length)
  have g' := getD_le (ps := as) (i := p)
  obtain ⟨a, x, hu, ha, hx, hxs, hor⟩ : ∃ (a : Nat) (x : Int), (ring as ps).upd p = .mb a x ∧ a = (if p < as.length then 1 else 0) ∧ debt as ps (insert p S) = debt as ps S + x ∧ x.natAbs < 2 ^ 20 ∧
      (debt as ps S ≤ 0 ∨ 0 ≤ debt as ps S + x ∨ a < as.length - came as.length S) := by
    simp only [upd, debt, bi, ti]
    by_cases h : p < as.length
    · simp only [h, Nat.not_le.2 h, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, by push_cast; omega, by omega, by omega⟩
    · simp only [h, Nat.not_lt.1 h, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, by push_cast; omega, by omega, ?_⟩
      by_cases h2 : came as.length S = as.length
      · have := (came_all h2).2
        simp only [Nat.not_lt.1 h, ↓reduceIte] at bi
        right; left; omega
      · omega
  have all : came as.length (insert p S) = as.length ∧ debt as ps (insert p S) = 0 ↔ (insert p S).card = as.length + ps.length := by
    constructor
    · rintro ⟨h1, h2⟩
      suffices insert p S = Finset.range (as.length + ps.length) by rw [this, Finset.card_range]
      obtain ⟨e1, e2⟩ := came_all h1
      refine Finset.Subset.antisymm hT fun q hq => ?_
      by_contra hqn
      rcases Nat.lt_or_ge q as.length with h | h
      · exact hqn (Finset.mem_filter.1 (e1 ▸ Finset.mem_range.2 h : q ∈ (insert p S).filter (· < as.length))).1
      · have h3 := brought_lt hpos hT h (Finset.mem_range.1 hq) hqn
        simp only [debt] at h2; omega
    · intro h
      have e := Finset.eq_of_subset_of_card_le hT (by rw [h, Finset.card_range])
      have h1 : came as.length (insert p S) = as.length := by
        rw [e, came, show (Finset.range (as.length + ps.length)).filter (· < as.length) = Finset.range as.length by ext q; simp; omega, Finset.card_range]
      refine ⟨h1, ?_⟩
      rw [debt, (came_all h1).2, e, brought, sum_all]; omega
  have hd : came as.length S + a = came as.length (insert p S) := by rw [ci, ha]
  have hle : a ≤ as.length - came as.length S := by omega
  have ab : (debt as ps (insert p S)).natAbs < 2 ^ 20 := by unfold debt; omega
  rw [← hx] at hor
  have h0 : (ring as ps).state (m+1) ∅ = .mbar ⟨as.length, m+1, as.length, 0⟩ := by simp [state, came, debt, brought, told]
  rw [hu, h0]
  simp only [state, Upd.eval, Upd.mbStep, hle, txOk hxs, hor, true_and, and_true, ← hx, txOk ab, ↓reduceIte, MbState.step, Option.some.injEq]
  rw [show as.length - came as.length S - a = as.length - came as.length (insert p S) by omega]
  by_cases h : (insert p S).card = as.length + ps.length
  · obtain ⟨h1, h2⟩ := all.2 h
    simp only [h, h1, h2, Nat.sub_self, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · have : ¬(came as.length (insert p S) = as.length ∧ debt as ps (insert p S) = 0) := fun k => h (all.1 k)
    have h' : ((as.length - came as.length (insert p S) == 0) && (debt as ps (insert p S) == 0)) = false := by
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
end Lachesis.Exec.Ring2
