import Kernels.DeepSeekRouter.Cluster.ScanEvents
import Kernels.DeepSeekRouter.Cluster.BeforeRoute
import Kernels.DeepSeekRouter.Cluster.Elect
import Kernels.DeepSeekRouter.Cluster.ArbitraryStore
import Kernels.DeepSeekRouter.Cluster.Exit

/-! # Records after the warp and block scans -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {S : Launches}

def placed (d : Contribution) (u : Word) := (d.ticket + u.value)%2^32

def placeWord (d : Contribution) (u : Word) :=
  if d.high.bits < 256 then placed d u else 0xffffffff

def beforeMaps (d : Contribution) (i : Nat) : Nat := if d.high.bits < 256 then i+20 else i+13

noncomputable def offsetRead (t : S.Thread) (d : Contribution) (i : Nat) (u : Word) : Events :=
  if d.high.bits < 256 then [(i+18,Dispatch.oneRead (Region.offsets.word (rank t) d.high.bits) u.read)]
  else []

def TokenStore (t : S.Thread) (k : KLaunch) (idx : Nat) (r : Record) : Prop :=
  GlobalOrFail (S.prog.env t) r ∧
  (idx < Arr.tokenAt.length k → r = writeAt t k .tokenAt idx (slot t/8))

def afterMaps (d : Contribution) (j : Nat) : Nat :=
  if d.high.bits < 256 then j+18 else j+9

def maps (t : S.Thread) (k : KLaunch) (d : Contribution) (j : Nat) (u : Word) (r : Record) : Events :=
  [(j+3,writeAt t k .placeOf (slot t) (placeWord d u))] ++
    (if d.high.bits < 256 then [(j+17,r)] else [])

def atExit (t : S.Thread) (k : KLaunch) (d : Contribution) (i : Nat) : Nat :=
  if slot t < 8*rows k then afterMaps d (beforeMaps d i) + 3 else i+2

noncomputable def routed (t : S.Thread) (k : KLaunch) (d : Contribution)
    (i : Nat) (u : Word) (r : Record) : Events :=
  if slot t < 8*rows k then offsetRead t d i u ++ maps t k d (beforeMaps d i) u r else []

abbrev lastWarp (t : S.Thread) := rank t = 0 ∧ warp t = 7

def afterCounters (t : S.Thread) (i : Nat) :=
  if lastWarp t then (if chosen t then i+18 else i+13) else i+5

def counterMeet (t : S.Thread) := if lastWarp t then 12 else 11

def counters (t : S.Thread) (k : KLaunch) (i n : Nat) (u : Told) : Events :=
  if lastWarp t then
    [(i+8,Dispatch.ballot (S := S) t 11 1571 0 u)] ++
      (if chosen t then [(i+16,writeAt t k .padded 0 (n * tile k % 2^32)),
        (i+17,writeAt t k .tiles 0 n)] else [])
  else []

structure Suffix where
  election : Told
  block : Told
  wait : Told
  offset : Word
  token : Record
  endGate : Told
  first : Bool

def readyAt (t : S.Thread) (i : Nat) := afterCounters t (i+9)
def routingAt (t : S.Thread) (i : Nat) := readyAt t i + 8
def finishAt (t : S.Thread) (k : KLaunch) (d : Contribution) (i : Nat) :=
  atExit t k d (routingAt t i)
def endAt (t : S.Thread) (k : KLaunch) (d : Contribution) (i : Nat) := finishAt t k d i + 7

theorem endAt_bound (t : S.Thread) (k : KLaunch) (d : Contribution) (i : Nat) :
    endAt t k d i ≤ i+128 := by
  unfold endAt finishAt atExit routingAt readyAt afterCounters afterMaps beforeMaps
  split_ifs <;> omega

def Sheet.offset (s : Sheet) (t : S.Thread) (k : KLaunch) :=
  startOf t k (s.hist k) (s.start t k)

def Suffix.Good (z : Suffix) (t : S.Thread) (k : KLaunch) (d : Contribution)
    (allow : Record → Prop) : Prop :=
  slot t < 8*rows k → d.high.bits < 256 →
    z.offset.preferred (Follows (S := S) t.1 allow) (Region.offsets.word (rank t) d.high.bits) ∧
    TokenStore t k (placed d z.offset) z.token

noncomputable def Suffix.events (z : Suffix) (t : S.Thread) (k : KLaunch)
    (d : Contribution) (s : Sheet) (i : Nat) : Events :=
  [(i+8,saveOffset t (s.offset t k))] ++
  counters t k (i+9) s.total z.election ++
  readyOffsets t (readyAt t i) (counterMeet t) z.block z.wait ++
  routed t k d (routingAt t i) z.offset z.token ++
  done t (finishAt t k d i) (counterMeet t + 2) z.endGate z.first

end Lachesis.Router.Cluster
