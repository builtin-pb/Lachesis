import Kernels.FA4SplitContext.CombineSchedule
import Kernels.FA4SplitContext.PrepareReached

/-! # The two barrier phases in each lane's rendezvous sequence -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b k m n pc : Nat} {z : State}
  {xs : List (Entry Location)} {x : Entry Location} {P : Path H t xs z n}
  {Q : Lane H t b z} {r : Record}

def Phase (N m k : Nat) := 17 ≤ N ∧ (m+17 = N ∧ k = 0 ∨ m+1 = N ∧ k = 1)

theorem ordinal_two (A : Active c t b) (pt : Point Q i (secondBar t c p a b)) :
    H.barIndex t i = 1 := by
  have early : firstBar t c p a b < secondBar t c p a b :=
    (Nat.le_add_right _ _).trans_lt (second_gt ..)
  have lower := after_first A.third (early.trans_le (pt.through le_rfl).1)
    ((pt.through le_rfl).2 _ early)
  by_contra! bad
  obtain ⟨u,lt,⟨pc,m,v,hr⟩,idx⟩ := H.barIndex_before t (i:=i) (j:=1) (by omega)
  obtain ⟨j,_,seen,_⟩ := at_point Q (lt.le.trans pt.upper) hr
    (by simp [Dispatch.Bar.arrival,syncEvs])
  have lo : firstBar t c p a b < j := lt_of_not_ge fun le => by
    have := before_round seen le
    omega
  exact (by decide : ¬4 < 4) (middle_short seen lo ((seen.order pt).mp lt) hr)

theorem Route.ordinal (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (pt : Point P i j) (hx : xs[j]? = some x) (one : x.meets = 1)
    (phase : Phase (meetings xs) (meetings (xs.take j)) k) :
    ∃ pc, x = barrier (S.prog.env t) pc ∧ H.barIndex t i = k := by
  cases q with
  | pad ht _ =>
    have h := (CScan.back_script H ht).total
    unfold Phase at phase
    omega
  | @active b A =>
    rw [total_meets F G U A] at phase
    rcases phase.2 with ⟨eq,rfl⟩|⟨eq,rfl⟩
    · have first := first_number (R:=expected H t b) A H
      obtain rfl : j = firstBar t c p a b :=
        meet_index hx one first_index rfl (by omega)
      exact ⟨243,Option.some.inj (hx.symm.trans first_index),before_round pt le_rfl⟩
    have second := second_number F G U A
    obtain rfl : j = secondBar t c p a b :=
      meet_index hx one second_index rfl (by omega)
    exact ⟨323,Option.some.inj (hx.symm.trans second_index),ordinal_two A pt⟩

theorem Route.phase (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (pt : Point P i j) (hx : xs[j]? = some x) (one : x.meets = 1)
    (hr : (H.runs t)[i]? = some r) (long : 4 ≤ r.own.length) :
    Phase (meetings xs) (meetings (xs.take j)) (H.barIndex t i) := by
  cases q with
  | pad _ _ => exact (long.not_gt (Shared.back_quiet x (List.mem_of_getElem? hx) (pt.shape hx hr)).short).elim
  | @active b A =>
    rw [total_meets F G U A]
    refine ⟨by omega,?_⟩
    rcases lt_trichotomy j (firstBar t c p a b) with lt|rfl|gt
    · exact (long.not_gt (before_small pt lt hr)).elim
    · exact .inl ⟨by rw [first_number A H],before_round pt le_rfl⟩
    rcases lt_trichotomy j (secondBar t c p a b) with lt|rfl|late
    · exact (long.not_gt (middle_short pt gt lt hr)).elim
    · exact .inr ⟨by rw [second_number F G U A],ordinal_two A pt⟩
    exact ((by decide : (1:Nat) ≠ 0) (one.symm.trans (after_quiet (trips_small H _ _) late hx))).elim

theorem cta_record (H : History c S p f a) (ht : t.1.val = 2)
    (s : State) (u : Told) (hs : s.pc = pc) (hm : s.meets = m) :
    (⟨syncEvs (S.prog.env t) s full 0 false u ++
      barEvs ((S.prog.env t).bar 0) (0,none) 0 (S.prog.env t).ctaSize 1 true
        (u.own 2) (u.own 3),[]⟩ : Record) = Dispatch.barrier (S:=S) t m pc u := by
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(H.combine_peers ht).2]
    split <;> rfl
  simp only [Dispatch.barrier,Dispatch.rendezvous,syncEvs,meetEv,hs,hm,wt]

end Lachesis.FA4SplitContext.Combine
