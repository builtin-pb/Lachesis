import Kernels.SparseAttention.BankMoment

/-! # A label in the pipeline picks out a unique instruction

At a received PV the loop has advanced by a tile. The last PV is
received during the drain. The phase and stage recover the input
tile in both cases. -/

namespace Lachesis.SparseAttention
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
    {i j m n o p s : Nat} {z y : Job} {a : MbOp}

namespace Progress

private def givenAt (k : KLaunch) (z : Job) (o p s : Nat) :=
  let i := ordinal o p
  let h := (o-229488)/8%2
  if o = 229400 then time z.I + (if s = 0 then 93 else 81+s)
  else if o = 229408 then time z.I + (if s = 0 then 90 else 79+s)
  else if o = 229416 then time z.I + 95
  else if o = 229424 then time z.I + 92
  else if o < 229456 then time i + 143
  else if o = 229456 then time i + 137
  else if o < 229488 then z.pv k (i-z.I)+1
  else if o < 229536 then time i + (if s = 0 then 139+2*h else 102+16*h+(s-1)%16)
  else if o = 229536 then time i + 102
  else if o = 229544 then time i + 206
  else if o = 229552 then time i + 244
  else if o = 229560 then time z.I + 75
  else if o = 229568 then time (z.endTile k) + 11
  else if o < 229600 then time i + 101 else time i + 208

set_option maxHeartbeats 3000000 in
private theorem atGive (h : Pulse t z (give n o p s)) (cell : Bank.Cell o) :
    n = givenAt k z o p s := by
  have lo := cell.2
  cases h with
  | ack | issue | announce => omega
  | @box j h v hw hj hh hv =>
    have : v < 16 := by split at hv <;> omega
    simp (disch := omega) only [givenAt,ordinal,time,ite_eq_left,ite_eq_right,↓reduceIte]
    omega
  | pvDone _ _ =>
    simp (disch := omega) only [givenAt,ordinal,ite_eq_left,ite_eq_right,↓reduceIte]
    congr 2 <;> omega
  | _ =>
    simp (disch := omega) only [givenAt,ordinal,time,ite_eq_left,ite_eq_right,↓reduceIte] <;> omega

private def waitedAt (t : Thread k) (z : Job) (o p : Nat) :=
  let i := ordinal o (beforeWait t o p)
  if o = 229400 then time z.I+94
  else if o = 229408 then time z.I+91
  else if o = 229416 then if wp t = 8 then time z.I+138 else time (z.I+1)+100
  else if o = 229424 then time z.I+101
  else if o < 229456 then time i+201
  else if o = 229456 then time i+100
  else if o < 229488 then if wp t < 4 then z.receive k (i-z.I) else time i+101
  else if o < 229536 then time i+140+2*((o-229488)/8%2)
  else if o = 229536 then time i+136
  else if o = 229544 then time i+135
  else if o = 229552 then z.pv k (i-z.I)
  else if o = 229560 then time (z.I+2)+(if tiles k z.r = 2 then 10 else 100)
  else if o = 229568 then time (z.endTile k)+15
  else if o < 229600 then time i+202 else time i+100

set_option maxHeartbeats 3200000 in
private theorem atWait (h : Pulse t z (wait n o p)) (cell : Bank.Cell o) :
    n = waitedAt t z o p := by
  have lo := cell.2
  cases h with
  | response | accept => omega
  | qFree hw | mainFree hw _ =>
    have := hw.1
    have := hw.2.1
    simp (disch := omega) only [waitedAt,ordinal,beforeWait,time,ite_eq_left,ite_eq_right,↓reduceIte] <;> omega
  | qStart hw =>
    simp [waitedAt,hw.1]
  | received hw _ | pReady hw _ =>
    simp (disch := omega) only [waitedAt,ordinal,beforeWait,ite_eq_left,ite_eq_right,↓reduceIte] <;> congr 1 <;> omega
  | _ =>
    simp (disch := omega) only [waitedAt,ordinal,beforeWait,time,ite_eq_left,ite_eq_right,true_or,or_true,↓reduceIte] <;> omega

theorem Pulse.unique (hz : z ∈ work k H.runs t.1) (hy : y ∈ work k H.runs t.1)
    (h : Pulse t z ⟨n,.tick a⟩) (g : Pulse t y ⟨m,.tick a⟩)
    (cell : Bank.Cell a.offset) : n = m := by
  cases a with
  | arrive =>
    cases h.job_eq hz hy g cell
    exact (atGive h cell).trans (atGive g cell).symm
  | wait =>
    cases h.row_eq hz hy g cell
    exact (atWait h cell).trans (atWait g cell).symm

end Progress

namespace Bank.Clock

theorem at_rank (C : Clock H) (h : H.AtTick t i a) (cell : Cell a.offset)
    (hz : z ∈ work k H.runs t.1) (w : Pulse t z ⟨n,.tick a⟩) : Rank H t i n a := by
  obtain ⟨m,r⟩ := C.ranked h cell
  obtain ⟨y,hy,f⟩ := r.when_
  rw [w.unique hz hy f cell]
  exact r

theorem at_unique (C : Clock H) (h : H.AtTick t i a) (h' : H.AtTick t j a)
    (cell : Cell a.offset) : i = j := by
  obtain ⟨n,r⟩ := C.ranked h cell
  obtain ⟨z,hz,w⟩ := r.when_
  exact C.index h h' cell (r.index (C.at_rank h' cell hz w))

theorem by_seat (C : Clock H) (h : H.AtTick t i (.arrive o p s))
    (g : H.AtTick u j (.arrive o p s)) (cell : Cell o) (hc : t.1 = u.1) :
    t = u ∧ i = j := by
  obtain ⟨_,r⟩ := C.ranked h cell
  obtain ⟨_,r'⟩ := C.ranked g cell
  obtain ⟨_,_,w⟩ := r.when_
  obtain ⟨_,_,w'⟩ := r'.when_
  have e := author.unique (w.author_of cell) (w'.author_of cell) hc
  subst u
  exact ⟨rfl,C.at_unique h g cell⟩

end Bank.Clock
end Lachesis.SparseAttention
