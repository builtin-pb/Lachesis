import Kernels.SparseAttention.BankAuthor

/-! # Each contribution occurs only once in the itinerary -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m n o p s : Nat} {z y : Job}

private def epoch (o : Nat) := o < 229432 ∨ o = 229560 ∨ o = 229568

def ordinal (o p : Nat) :=
  if o < 229456 then 3*p+(o-229432)/8
  else if o = 229456 then p
  else if o < 229488 then 3*p+(o-229464)/8
  else if o < 229536 then 3*p+(o-229488)/16
  else if o < 229576 then p
  else if o < 229600 then 3*p+(o-229576)/8 else 3*p+(o-229600)/8

private def Matches (k : KLaunch) (z : Job) (o p : Nat) :=
  (epoch o ∧ z.p = p) ∨
  (¬epoch o ∧ z.I ≤ ordinal o p ∧ ordinal o p < z.I + tiles k z.r)

set_option maxHeartbeats 1500000 in
private theorem aligned (h : Pulse t z (give n o p s)) (cell : Bank.Cell o) :
    Matches k z o p := by
  have lo := cell.2
  cases h with
  | issue | ack | announce => omega
  | rope1 | rope2 | qLoad | ropeAnn | ropeDone | qAnn | qDone | finish | drain =>
    exact .inl ⟨by unfold epoch; omega,rfl⟩
  | _ =>
    right
    constructor
    · unfold epoch; omega
    · unfold ordinal; split_ifs <;> omega

private theorem Matches.same {c : Fin k.nctas} (hz : z ∈ work k H.runs c)
    (hy : y ∈ work k H.runs c) (hz' : Matches k z o p) (hy' : Matches k y o p) : z = y := by
  have e := (on_job hz).compare (on_job hy)
  have : z.p = y.p ∧ z.r = y.r ∧ z.I = y.I := by
    unfold Matches epoch at hz' hy'
    omega
  cases z; cases y
  simp only at this
  congr 1 <;> omega

theorem Pulse.job_eq {u : Thread k} {c : Fin k.nctas}
    (hz : z ∈ work k H.runs c) (hy : y ∈ work k H.runs c)
    (h : Pulse t z (give n o p s)) (g : Pulse u y (give m o p s))
    (cell : Bank.Cell o) : z = y :=
  Matches.same hz hy (aligned h cell) (aligned g cell)

def beforeWait (t : Thread k) (o p : Nat) :=
  if o = 229456 ∨ o = 229544 ∨ 229600 ≤ o ∨
    (229464 ≤ o ∧ o < 229488 ∧ 4 ≤ wp t) then p else p-1

set_option maxHeartbeats 1500000 in
private theorem waiting (h : Pulse t z (wait n o p)) (cell : Bank.Cell o) :
    Matches k z o (beforeWait t o p) := by
  have lo := cell.2
  cases h with
  | response | accept => omega
  | rotaryStart | storeFree | qFree | ropeReady | qReady | qStart | finished =>
    exact .inl ⟨by unfold epoch; omega,by unfold beforeWait; split_ifs <;> omega⟩
  | mainFree hw _ =>
    have := hw.1
    right
    exact ⟨by unfold epoch; omega,by unfold ordinal beforeWait; split_ifs <;> omega⟩
  | _ =>
    right
    exact ⟨by unfold epoch; omega,by unfold ordinal beforeWait; split_ifs <;> omega⟩

theorem Pulse.row_eq (hz : z ∈ work k H.runs t.1) (hy : y ∈ work k H.runs t.1)
    (h : Pulse t z (wait n o p)) (g : Pulse t y (wait m o p))
    (cell : Bank.Cell o) : z = y :=
  Matches.same hz hy (waiting h cell) (waiting g cell)

end Lachesis.SparseAttention.Progress
