import Kernels.SparseAttention.HangProject

/-! # Positions in a row that contribute to a pipeline barrier

The index of a product here is its input tile. Its wait and commit
can be in the following loop body or in the drain after the last tile. -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded}
def Gatherer (t : Thread k) := 4 ≤ wp t ∧ wp t < 8 ∧ elected t
def Issuer (t : Thread k) := wp t = 8 ∧ elected t

def Job.pv (k : KLaunch) (z : Job) (j : Nat) :=
  time (z.I+j+1) + if j+1 = tiles k z.r then 10 else 144

def Job.receive (k : KLaunch) (z : Job) (j : Nat) :=
  time (z.I+j+1) + if j+1 = tiles k z.r then 18 else 211

inductive Pulse (t : Thread k) (z : Job) : Point → Prop
  | response (hr : Shield.Reader t) :
    Pulse t z (wait (time (z.endTile k)+40) 229624 (z.p+1))
  | ack (hr : Shield.Reader t) :
    Pulse t z (give (time (z.endTile k)+41) 229632 (z.p) (CLC.chair t))
  | accept (hw : wp t = 9) (hl : ln t = 8) :
    Pulse t z (wait (time z.I+70) 229632 (z.p))
  | issue (hw : wp t = 9) (hl : ln t = 8) :
    Pulse t z (give (time z.I+71) 229624 (z.p) 1)
  | announce (hw : wp t = 9) (hl : ln t = 8) :
    Pulse t z (give (time z.I+72) 229624 (z.p) 0)
  | maskFree {j} (hw : wp t = 9) (hl : ln t < 8) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+100) (229600+8*((z.I+j)%3)) ((z.I+j)/3))
  | maskFull {j} (hw : wp t = 9) (hl : ln t < 8) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+101) (229576+8*((z.I+j)%3)) ((z.I+j)/3) (ln t))
  | rotaryFree {j} (hw : 10 ≤ wp t) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+100) 229456 (z.I+j))
  | rotaryStart (hw : 10 ≤ wp t) :
    Pulse t z (wait (time z.I+101) 229424 (z.p+1))
  | rotaryFull {j} (hw : 10 ≤ wp t) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+102) 229536 (z.I+j) (t.2.val-320))
  | storeFree (hw : Gatherer t) :
    Pulse t z (wait (time (z.I+2)+(if tiles k z.r = 2 then 10 else 100)) 229560 (z.p+1))
  | qFree (hw : Gatherer t) :
    Pulse t z (wait (time (z.I+1)+100) 229416 (z.p+1))
  | mainFree {j} (hw : Gatherer t) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+101) (229464+8*((z.I+j)%3)) ((z.I+j)/3))
  | box {j h v} (hw : Gatherer t) (hj : j < tiles k z.r) (hh : h < 2) (hv : v < (if skipped k z.r j (wp t-4) then 1 else 16)) :
    Pulse t z (give (time (z.I+j)+102+16*h+v) (229488+16*((z.I+j)%3)+8*h) ((z.I+j)/3) (1+16*(wp t-4)+v))
  | finish (hw : Gatherer t) :
    Pulse t z (give (time (z.endTile k)+11) 229568 (z.p) (wp t-4))
  | rope1 (hw : Issuer t) :
    Pulse t z (give (time z.I+80) 229408 (z.p) 1)
  | rope2 (hw : Issuer t) :
    Pulse t z (give (time z.I+81) 229408 (z.p) 2)
  | qLoad {u} (hw : Issuer t) (hu : u < 8) :
    Pulse t z (give (time z.I+82+u) 229400 (z.p) (1+u))
  | ropeAnn (hw : Issuer t) :
    Pulse t z (give (time z.I+90) 229408 (z.p) 0)
  | ropeReady (hw : Issuer t) :
    Pulse t z (wait (time z.I+91) 229408 (z.p+1))
  | ropeDone (hw : Issuer t) :
    Pulse t z (give (time z.I+92) 229424 (z.p) 0)
  | qAnn (hw : Issuer t) :
    Pulse t z (give (time z.I+93) 229400 (z.p) 0)
  | qReady (hw : Issuer t) :
    Pulse t z (wait (time z.I+94) 229400 (z.p+1))
  | qDone (hw : Issuer t) :
    Pulse t z (give (time z.I+95) 229416 (z.p) 0)
  | scoreFree {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+135) 229544 (z.I+j))
  | rotaryReady {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+136) 229536 (z.I+j+1))
  | rotaryDone {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+137) 229456 (z.I+j) 0)
  | qStart (hw : Issuer t) :
    Pulse t z (wait (time z.I+138) 229416 (z.p+1))
  | mainAnn {j h} (hw : Issuer t) (hj : j < tiles k z.r) (hh : h < 2) :
    Pulse t z (give (time (z.I+j)+139+2*h) (229488+16*((z.I+j)%3)+8*h) ((z.I+j)/3) 0)
  | mainReady {j h} (hw : Issuer t) (hj : j < tiles k z.r) (hh : h < 2) :
    Pulse t z (wait (time (z.I+j)+140+2*h) (229488+16*((z.I+j)%3)+8*h) ((z.I+j)/3+1))
  | scoreFull {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+143) (229432+8*((z.I+j)%3)) ((z.I+j)/3) 0)
  | pReady {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (wait (z.pv k j) 229552 (z.I+j+1))
  | pvDone {j} (hw : Issuer t) (hj : j < tiles k z.r) :
    Pulse t z (give (z.pv k j+1) (229464+8*((z.I+j)%3)) ((z.I+j)/3) 0)
  | drain (hw : wp t < 4) :
    Pulse t z (give (time z.I+75) 229560 (z.p) (t.2))
  | scores {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+201) (229432+8*((z.I+j)%3)) ((z.I+j)/3+1))
  | mask {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (wait (time (z.I+j)+202) (229576+8*((z.I+j)%3)) ((z.I+j)/3+1))
  | scored {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+206) 229544 (z.I+j) (t.2))
  | masked {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+208) (229600+8*((z.I+j)%3)) ((z.I+j)/3) (t.2))
  | pFull {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (give (time (z.I+j)+244) 229552 (z.I+j) (t.2))
  | finished (hw : wp t < 4) :
    Pulse t z (wait (time (z.endTile k)+15) 229568 (z.p+1))
  | received {j} (hw : wp t < 4) (hj : j < tiles k z.r) :
    Pulse t z (wait (z.receive k j) (229464+8*((z.I+j)%3)) ((z.I+j)/3+1))

end Lachesis.SparseAttention.Progress
