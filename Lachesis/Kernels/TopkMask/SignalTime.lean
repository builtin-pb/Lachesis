import Kernels.TopkMask.Participation

/-! # The leader's counter schedule

Phase counts global arrivals by this block. Slot counts local
rendezvous. On a copy row only the first signal is present. Number
the reset as one last signal, after all rows of the group. -/

namespace Lachesis.TopkMask
open Front Radix
set_option Elab.async false

namespace Sites
variable (l : KLaunch) (g : Nat)

def signals (i : Nat) := if ordinary l g i then 5 else 1

def phase (i : Nat) := meetingsBefore (ordinary l g) i

def delay (i u : Nat) :=
  if row l g i < rows l then
    if ordinary l g i then (if u = 0 then 2 else 7+25*(u-1)) else 0
  else 1

def slot (i u : Nat) := base l g i + delay l g i u

theorem phase_next (i : Nat) : phase l g (i+1) = phase l g i + signals l g i := by
  rw [phase,meetingsBefore]
  rfl

theorem phase_strict : StrictMono (phase l g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [phase_next,signals]
  split <;> omega

variable {l g} {i u j v n : Nat}

theorem slot_lt (hu : u < signals l g i) :
    slot l g i u < base l g (i+1) := by
  rw [slot,base]
  unfold delay width
  unfold signals at hu
  split_ifs at * <;> omega

theorem delay_lt (hu : u < signals l g i) : delay l g i u < width l g i := by
  have h := slot_lt hu
  rwa [slot,base,Nat.add_lt_add_iff_left] at h

theorem prior (l : KLaunch) (g : Nat) (h : n < phase l g i) :
    ∃ j < i, ∃ v < signals l g j, phase l g j + v = n := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ i ih =>
    by_cases lt : n < phase l g i
    · obtain ⟨j,hj,x⟩ := ih lt
      exact ⟨j,by omega,x⟩
    rw [phase_next] at h
    exact ⟨i,by omega,n-phase l g i,by omega,by omega⟩

theorem phase_across (hu : u < signals l g i) (lt : i < j) :
    phase l g i + u < phase l g j := by
  have h := (phase_strict l g).monotone (show i+1 ≤ j from lt)
  rw [phase_next] at h
  omega

theorem phase_inj (hu : u < signals l g i) (hv : v < signals l g j)
    (eq : phase l g i + u = phase l g j + v) : i = j ∧ u = v := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · have := phase_across hu h; omega
  · exact ⟨rfl,by omega⟩
  · have := phase_across hv h; omega

theorem slot_order (hi : row l g i < rows l) (hu : u < signals l g i)
    (hv : v < signals l g j) (lt : phase l g i + u < phase l g j + v) : slot l g i u < slot l g j v := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact (slot_lt hu).trans_le (((growing l g).monotone (show i+1 ≤ j from h)).trans
      (Nat.le_add_right _ _))
  · simp only [slot,delay,hi,↓reduceIte]
    unfold signals at hu hv
    split_ifs at * <;> omega
  · have := phase_across hv h; omega

end Sites

namespace History.Trace
variable {S : Launches} {t u : S.Thread} {H : History S}
    (T : H.Trace t) (U : H.Trace u)

theorem rows_bound : T.seq.count ≤ 21 := by
  obtain ⟨_,hc⟩ := H.call t.1
  by_contra! h
  have := hc.round_of_row (T.seq.valid_at h)
  exact this.not_ge hc.rounds_bounds.2.2

theorem same_rows (hk : t.1 = u.1) (hg : t.2.1.val/3 = u.2.1.val/3) :
    T.seq.count = U.seq.count := by
  have eq (j : Nat) : j < T.seq.count ↔ j < U.seq.count := by
    rw [T.seq.valid_iff,U.seq.valid_iff]
    unfold assigned
    rw [hg]
    exact Iff.of_eq (congrArg (fun a : Fin S.launches.length =>
      row S.launches[a].ℓ (u.2.1.val/3) j < rows S.launches[a].ℓ) hk)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => lt_irrefl _ ((eq _).mp h))
    (Nat.le_of_not_gt fun h => lt_irrefl _ ((eq _).mpr h))

theorem reset_width : Sites.width S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count = 3 := by
  have h : ¬assigned t T.seq.count < rows S.launches[t.1].ℓ :=
    fun h => Nat.lt_irrefl _ ((T.seq.valid_iff _).mpr h)
  unfold assigned at h
  rw [Sites.width,ite_eq_right h]

end History.Trace
end Lachesis.TopkMask
