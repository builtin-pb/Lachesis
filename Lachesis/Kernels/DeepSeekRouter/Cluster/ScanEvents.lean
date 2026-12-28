import Kernels.DeepSeekRouter.Cluster.Round
import Kernels.DeepSeekRouter.Cluster.Quotient
import Kernels.MoeDispatch.Combine.Read
import Kernels.AllReduce.Push.Turn

/-! # State and records of the scan

The records include what a lane receives from its peers. Arithmetic
on these replies and the record positions are independent of the
proofs of how the instructions produce them. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow
open AllReduce (VectorRead)

variable {S : Launches}

structure Word where
  read : Val
  pick : Nat

def Word.value (u : Word) := u.read.loaded 4 u.pick

def Word.preferred (u : Word) (good : Record → Prop) (ls : List Location) : Prop :=
  (∃ v, good (Dispatch.oneRead ls v)) → good (Dispatch.oneRead ls u.read)

def obtained (k : KLaunch) (r : Nat) (u : Word) : Nat :=
  if rows k ≤ 8*r then 0 else u.value

noncomputable def remoteRead (t : S.Thread) (k : KLaunch) (i r : Nat) (u : Word) : Events :=
  if rows k ≤ 8*r then []
  else [(i+22+min r 1,Dispatch.oneRead (Region.hist.word r (tid t)) u.read)]

def movePast (k : KLaunch) (i r : Nat) : Nat :=
  if rows k ≤ 8*r then i+3 else i+23+min r 1

def Peer (k : KLaunch) (t : S.Thread) (r : Nat) (good : Record → Prop) (w : Word) : Prop :=
  8*r < rows k → w.preferred good (Region.hist.word r (tid t))

def peerAt (k : KLaunch) (i : Nat) : Nat → Nat
  | 0 => i
  | r+1 => movePast k (peerAt k i r) r

noncomputable def peersEvents (k : KLaunch) (t : S.Thread) (i : Nat) (u : Nat → Word) : Nat → Events
  | 0 => []
  | r+1 => peersEvents k t i u r ++ remoteRead t k (peerAt k i r) r (u r)

def partialSum (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => h 0
  | n+2 => (h (n+1) + partialSum h (n+1)) % 2^32

def histograms (k : KLaunch) (u : Nat → Word) (r : Nat) := obtained k r (u r)

theorem exactSums {k : KLaunch} (V : Values k) {e : Nat} (he : e < 256) (hs : rows k ≤ 256)
    {h : Nat → Nat} (ok : ∀ r < 8, h r = V.hist r e)
    {n : Nat} (hn : n ≤ 8) : partialSum h n = V.rankBase n e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [V.rank_succ]
    cases n with
    | zero => rw [partialSum,ok _ (by decide),show V.rankBase 0 e = 0 from rfl,Nat.zero_add]
    | succ n =>
      have bound := (V.rank_bound hn he).trans (V.count_bound _)
      rw [V.rank_succ] at bound
      rw [partialSum,ih (by omega),ok _ hn]
      omega

def ScanOffers (t : S.Thread) (allow : Record → Prop) : Prop :=
  ∀ n < 5, ∀ x, ∃ y, allow (Dispatch.ballot (S := S) t (5+n) (1017+4*n) x (offers (1017+4*n) y))

structure Shot where
  told : Told
  word : Nat
  predicate : Nat

def Shot.after (s : Shot) (x : Nat) : Nat :=
  if s.predicate = 0 then s.word else (s.word + x)%2^32

def Shot.record (s : Shot) (t : S.Thread) (n x : Nat) : Record :=
  exchange (S := S) t (5+n) (1017+4*n) (x%2^32) (source .up (tid t) (2^n) 0) s.told

def Shot.correct (s : Shot) (t : S.Thread) (allow : Record → Prop) (n x : Nat) : Prop :=
  allow (s.record t n x) ∧
  ∀ o, s.told.ins (source .up (tid t) (2^n) 0) = some o →
    s.word = o.arg ∧ s.predicate = flag .up (tid t) (2^n) 0

def swept (x : Nat) (u : Nat → Shot) : Nat → Nat
  | 0 => x
  | n+1 => (u n).after (swept x u n)

def sweepEvents (t : S.Thread) (i x : Nat) (u : Nat → Shot) : Events :=
  (List.range 5).map fun n => (i+4*n,(u n).record t n (swept x u n))

abbrev lastLane (t : S.Thread) := tid t % 32 = 31

def warpGate (t : S.Thread) (i : Nat) : Nat := if lastLane t then i+8 else i+2

noncomputable def storeTotal (t : S.Thread) (z : Nat) : Record :=
  writeVec [Region.scan.word (rank t) (warp t)] .weak 4 [z]

noncomputable def publishedTotal (t : S.Thread) (i z : Nat) : Events :=
  if lastLane t then [(i+7,storeTotal t z)] else []

noncomputable def scanVec (t : S.Thread) (o : Nat) : List (List Location) :=
  (List.range 4).map fun i => Region.scan.word (rank t) (o+i)

def PreferredVec (t : S.Thread) (good : Record → Prop) (o : Nat) (v : VectorRead) : Prop :=
  (∃ u, good (readVec (scanVec t o) .weak u)) → good (readVec (scanVec t o) .weak v.told)

def warpSums (u v : VectorRead) (n : Nat) : Nat :=
  if n < 4 then u.get n else v.get (n-4)

def others (t : S.Thread) (x z : Nat) : Nat :=
  if tid t%32 = 0 then 0 else ofInt 32 (↑z - x)

def firstTile (t : S.Thread) (x z : Nat) (w : Nat → Nat) : Nat :=
  (partialSum w (warp t) + others t x z)%2^32

noncomputable def vectorEvents (t : S.Thread) (i : Nat) (q : Told) (u v : VectorRead) : Events :=
  [(i,Dispatch.barrier (S := S) t 10 1046 q),
   (i+1,readVec (scanVec t 0) .weak u.told),(i+12,readVec (scanVec t 4) .weak v.told)]

def startOf (t : S.Thread) (k : KLaunch) (h : Nat → Nat) (a : Nat) : Nat :=
  ((a * tile k % 2^32) + partialSum h (rank t)) % 2^32

noncomputable def saveOffset (t : S.Thread) (x : Nat) : Record :=
  writeVec [Region.offsets.word (rank t) (tid t)] .weak 4 [x]

structure Sheet where
  arrive : Told
  wait : Told
  counts : Nat → Word
  release : Told
  shots : Nat → Shot
  block : Told
  low : VectorRead
  high : VectorRead

namespace Sheet

variable (s : Sheet) (t : S.Thread) (k : KLaunch)

def hist := histograms k s.counts
def input := rounded k (partialSum (s.hist k) 8)
def scanned := swept (s.input k) s.shots 5
def warps := warpSums s.low s.high
def total := partialSum s.warps 8
def start := firstTile t (s.input k) (s.scanned k) s.warps

def Good (allow : Record → Prop) : Prop :=
  (∀ r < 8, Peer k t r (Follows (S := S) t.1 allow) (s.counts r)) ∧
  (∀ n < 5, (s.shots n).correct t allow n (swept (s.input k) s.shots n)) ∧
  PreferredVec t (Follows (S := S) t.1 allow) 0 s.low ∧
  PreferredVec t (Follows (S := S) t.1 allow) 4 s.high

end Sheet

def readAt (t : S.Thread) (k : KLaunch) (d : Contribution) := d.arrived t k + 5
def releaseAt (t : S.Thread) (k : KLaunch) (d : Contribution) :=
  peerAt k (readAt t k d) 8 + 22
def shufflesAt (t : S.Thread) (k : KLaunch) (d : Contribution) := releaseAt t k d + 14
def totalAt (t : S.Thread) (k : KLaunch) (d : Contribution) := shufflesAt t k d + 19
def vectorAt (t : S.Thread) (k : KLaunch) (d : Contribution) := warpGate t (totalAt t k d) + 2
def tileAt (t : S.Thread) (k : KLaunch) (d : Contribution) := vectorAt t k d + 36

noncomputable def Sheet.events (s : Sheet) (t : S.Thread) (k : KLaunch) (d : Contribution) : Events :=
  published t (d.arrived t k) s.arrive s.wait ++
  peersEvents k t (readAt t k d) s.counts 8 ++
  [(releaseAt t k d,Cluster.arrive (S := S) t 4 1000 1 s.release)] ++
  sweepEvents t (shufflesAt t k d) (s.input k) s.shots ++
  publishedTotal t (totalAt t k d) (s.scanned k) ++
  vectorEvents t (vectorAt t k d) s.block s.low s.high

end Lachesis.Router.Cluster
