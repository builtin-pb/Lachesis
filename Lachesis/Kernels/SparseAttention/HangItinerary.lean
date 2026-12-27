import Kernels.SparseAttention.HangLine
import Kernels.SparseAttention.GuideTransfer

/-! # Warp checkpoints interleaved with the direct mbarrier operations

The optional rescale and optional output load alter only the local
rendezvous count. They have no effect on a lane's mbarrier sequence. -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded}

def opening (w : Nat) : List Point :=
  [call 1,call 2] ++
  (if w = 2 then [⟨3,.reserve⟩,call 4,call 5] else if w < 2 then [call 3] else []) ++
  [bar 6 .start]

def calls (ps : List Point) := ps.countP (fun z => z.kind.meets)

def strip (i u : Nat) : List Point :=
  let n := time i + 212 + 4*u
  [call n,call (n+1),call (n+2),call (n+3)]

def scale (i j : Nat) (moves : Bool) : List Point :=
  if j ≠ 0 ∧ moves then (List.range 8).flatMap (strip i) else []

noncomputable def tile (H : History k d) (t : Thread k) (i j m : Nat) : List Point :=
  beforeScale t i j ++ scale i j (H.ballot t.1 (wp t) (m+6)) ++ [afterScale t i]

noncomputable def loop (H : History k d) (t : Thread k) (I : Nat) :
    List Nat → Nat → List Point
  | [],_ => []
  | j::js,m =>
    let ps := tile H t (I+j) j m
    ps ++ loop H t I js (m+calls ps)

def batch (w e : Nat) (live : Bool) (j : Nat) : List Point :=
  let n := time e + 19 + 4*j
  (if live then [call n,call (n+1)] else []) ++
  [bar (n+2) .all] ++ if w < 2 then [call (n+3)] else []

noncomputable def finish (H : History k d) (t : Thread k) (z : Job) (m : Nat) : List Point :=
  let e := z.endTile k
  let n := time e
  [wait (n+15) 229568 (z.p+1),bar (n+16) .all,call (n+17),
    wait (n+18) (229464+8*((e-1)%3)) ((e-1)/3+1)] ++
  (List.range 4).flatMap (batch (wp t) e (H.ballot t.1 (wp t) (m+1))) ++ reply k t.2 z

noncomputable def softJob (H : History k d) (t : Thread k) (z : Job) (m : Nat) : List Point :=
  let ps := loop H t z.I (List.range (tiles k z.r)) m
  give (time z.I+75) 229560 z.p t.2 :: (ps ++ finish H t z (m+calls ps))

noncomputable def soft (H : History k d) (t : Thread k) :
    List Job → Nat → Nat → List Point
  | [],_,I => if wp t = 3 then [call (time I+50)] else []
  | z::zs,m,_ =>
    let ps := softJob H t z m
    ps ++ soft H t zs (m+calls ps) (z.endTile k)

def other (t : Thread k) (zs : List Job) : List Point :=
  if wp t < 8 then call 7 :: zs.flatMap (gathers t)
  else if wp t = 9 then
    if ln t < 8 then zs.flatMap (masks k (ln t))
    else if ln t = 8 then zs.flatMap (scheduler k) else []
  else if wp t = 8 then call 7 :: (if elected t then zs.flatMap (issuer k) else [])
  else zs.flatMap (rotaries k (t.2.val-320))

def work (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) :=
  route k c 0 0 (tasks k runs c)

noncomputable def itinerary (H : History k d) (t : Thread k) : List Point :=
  let zs := work k H.runs t.1
  opening (wp t) ++ if wp t < 4 then soft H t zs (initialMeetings t) 0 else other t zs

end Lachesis.SparseAttention.Progress
