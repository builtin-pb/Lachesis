import Kernels.FA4SplitContext.SoftOrdinal
import Kernels.FA4SplitContext.CombinePoint

/-! # Computing the occurrence number from the accepted prefix

The dynamic number does not include the current step. Consequently
the same proof works at the end of a stalled execution, even when
the pending instruction is itself a wait.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Combine
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {es : List (Entry Location)} {z : State} {n i j k m d l : Nat}
  {fp : List Location} {r : Record} {P : Path H t es z n} {place : Nat → Nat}

theorem marked (h : mark k fp r = true) :
    ∃ op, indexed k op = true ∧ r.own[k]? = some [.acc ⟨fp,op⟩] := by
  unfold mark at h
  split at h
  · rename_i b eq
    obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp h
    have same : b.fp = fp := eq_of_beq h
    subst fp
    exact ⟨b.op,ok,eq⟩
  contradiction

theorem marked_nonempty (h : mark k fp r = true) : r ≠ ⟨[],[]⟩ := by
  intro eq
  obtain ⟨_,_,at_⟩ := marked h
  simp [eq] at at_

private theorem constant (lt : j ≤ i)
    (empty : ∀ v, j ≤ v → v < i → ∀ r, (H.runs t)[v]? = some r → mark k fp r = true → False) :
    sequence H t k fp i = sequence H t k fp j := by
  induction i with
  | zero => rw [Nat.eq_zero_of_le_zero lt]
  | succ i ih =>
    rcases lt.eq_or_lt with rfl|lt
    · rfl
    rw [next_sequence,ih (by omega) (fun v hv hi => empty v hv (by omega))]
    cases h : (H.runs t)[i]? with
    | none => simp
    | some r =>
      have miss := empty i (by omega) (by omega) r h
      simp [show mark k fp r = false by cases eq : mark k fp r; rfl; exact (miss eq).elim]

structure Numbers (es : List (Entry Location)) (k : Nat) (fp : List Location)
    (place : Nat → Nat) (l : Nat) : Prop where
  sorted : ∀ ⦃i j⦄, i < j → j < l → place i < place j
  placed : ∀ ⦃i⦄, i < l → ∃ x, es[place i]? = some x ∧
    ∀ ⦃m r⦄, x.shape m r → x.reply r → mark k fp r = true
  only : ∀ ⦃j x m r⦄, es[j]? = some x → x.shape m r → mark k fp r = true →
    ∃ i < l, j = place i

theorem prior_step (pt : Point P i j) (lt : d < j) : Point P (P.along.pos d) d :=
  .inl ⟨by unfold Point at pt; omega,rfl⟩

theorem Numbers.number (A : Numbers es k fp place l) (hj : j < l) (pt : Point P i (place j)) :
    sequence H t k fp i = j := by
  induction j generalizing i with
  | zero =>
    rw [constant (j:=0) (Nat.zero_le i) ?_]
    · rfl
    intro v _ hv r hr mark
    obtain ⟨d,x,pos,hx,shape⟩ := at_point P (hv.le.trans pt.upper) hr (marked_nonempty mark)
    obtain ⟨w,hw,rfl⟩ := A.only hx shape mark
    have before := (pos.order pt).mp hv
    cases w with
    | zero => exact (lt_irrefl _ before)
    | succ w => exact (A.sorted (Nat.zero_lt_succ w) hw).not_ge before.le
  | succ j ih =>
    have h : j < l := by omega
    obtain ⟨x,hx,hit⟩ := A.placed h
    have lt := A.sorted (Nat.lt_succ_self j) hj
    obtain ⟨less,r,hr,shape,reply⟩ := pt.prior lt hx
    rw [constant (j:=P.along.pos (place j)+1) less ?_,next_sequence,hr,
      ih h (prior_step pt lt)]
    · simp [hit shape reply]
    intro v ge hv s hs mark
    obtain ⟨d,y,pos,hy,sh⟩ := at_point P (hv.le.trans pt.upper) hs (marked_nonempty mark)
    obtain ⟨w,hw,rfl⟩ := A.only hy sh mark
    have before := (pos.order pt).mp hv
    have after := ((prior_step pt lt).order pos).mp ge
    rcases lt_trichotomy w j with low|rfl|high
    · exact (A.sorted low h).not_ge after.le
    · exact lt_irrefl _ after
    rcases Nat.eq_or_lt_of_le high with rfl|gt
    · exact lt_irrefl _ before
    exact (A.sorted gt hw).not_ge before.le

theorem Numbers.along (A : Numbers es k fp place l) (L : Along 0 es (H.runs t))
    (hj : j < l) : sequence H t k fp (L.pos (place j)) = j := by
  have cover (i : Nat) (r : Record) (hr : (H.runs t)[i]? = some r)
      (h : mark k fp r = true) : ∃ w < l, L.pos (place w) = i := by
    obtain ⟨d,x,hx,rfl⟩ := L.cover hr (marked_nonempty h)
    obtain ⟨_,eq,sh,_⟩ := L.visit hx
    cases Option.some.inj (eq.symm.trans hr)
    obtain ⟨w,hw,rfl⟩ := A.only hx sh h
    exact ⟨w,hw,rfl⟩
  induction j with
  | zero =>
    rw [constant (j:=0) (Nat.zero_le _) ?_]
    · rfl
    intro v _ hv r hr mark
    obtain ⟨w,hw,rfl⟩ := cover _ _ hr mark
    have lt := L.strict.lt_iff_lt.mp hv
    cases w with
    | zero => exact lt_irrefl _ lt
    | succ w => exact (A.sorted (Nat.zero_lt_succ w) hw).not_ge lt.le
  | succ j ih =>
    have h : j < l := by omega
    obtain ⟨x,hx,hit⟩ := A.placed h
    have lt := L.strict (A.sorted (Nat.lt_succ_self j) hj)
    obtain ⟨r,hr,shape,reply⟩ := L.visit hx
    rw [constant (j:=L.pos (place j)+1) lt ?_,next_sequence,hr,ih h]
    · simp [hit shape reply]
    intro v ge hv s hs mark
    obtain ⟨w,hw,rfl⟩ := cover _ _ hs mark
    rcases lt_trichotomy w j with low|rfl|high
    · have := L.strict (A.sorted low h)
      omega
    · omega
    rcases Nat.eq_or_lt_of_le high with rfl|gt
    · exact lt_irrefl _ hv
    exact (L.strict (A.sorted gt hw)).not_ge hv.le

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Numbers.number
