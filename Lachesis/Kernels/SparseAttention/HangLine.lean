import Kernels.SparseAttention.HangRoute
import Kernels.SparseAttention.HangTicks

/-! # A topological order of the lane operations

At each tile index, finish any preceding row, cross the scheduler
response, then start any new row. Each ordinary tile fits between
100 and 250. The product of tile j follows the scores of j+1, with
the final product at the next row boundary. -/

namespace Lachesis.SparseAttention.Progress
open Front

def time (i : Nat) := 512*i

def wait (rank o p : Nat) : Point := ⟨rank,.tick (.wait o p)⟩
def give (rank o p s : Nat) : Point := ⟨rank,.tick (.arrive o p s)⟩
def call (rank : Nat) : Point := ⟨rank,.warp⟩
def bar (rank : Nat) (b : Bar) : Point := ⟨rank,.named b⟩

def reply (k : KLaunch) (seat : Nat) (z : Job) : List Point :=
  let e := time (z.endTile k)
  [wait (e+40) 229624 (z.p+1), give (e+41) 229632 z.p seat]

def scheduler (k : KLaunch) (z : Job) : List Point :=
  let i := time z.I
  [wait (i+70) 229632 z.p, give (i+71) 229624 z.p 1, give (i+72) 229624 z.p 0] ++ reply k 265 z

def mask (lane i : Nat) : List Point :=
  [wait (time i+100) (229600+8*(i%3)) (i/3),give (time i+101) (229576+8*(i%3)) (i/3) lane]

def masks (k : KLaunch) (lane : Nat) (z : Job) : List Point :=
  (List.range (tiles k z.r)).flatMap (fun j => mask lane (z.I+j)) ++ reply k (257+lane) z

def rotary (lane p i j : Nat) : List Point :=
  wait (time i+100) 229456 i ::
  (if j = 0 then [wait (time i+101) 229424 (p+1)] else []) ++
  [give (time i+102) 229536 i lane]

def rotaries (k : KLaunch) (lane : Nat) (z : Job) : List Point :=
  (List.range (tiles k z.r)).flatMap (fun j => rotary lane z.p (z.I+j) j) ++ reply k (266+lane) z

def half (u i h v : Nat) : Point :=
  give (time i+102+16*h+v) (229488+16*(i%3)+8*h) (i/3) (1+16*u+v)

def credit (k : KLaunch) (u r j i h : Nat) : List Point :=
  (List.range (if skipped k r j u then 1 else 16)).map (half u i h)

def gather (k : KLaunch) (u r p i j : Nat) : List Point :=
  (if j = 2 then [wait (time i+100) 229560 (p+1)] else
    if j = 1 then [wait (time i+100) 229416 (p+1)] else []) ++
  wait (time i+101) (229464+8*(i%3)) (i/3) ::
  credit k u r j i 0 ++ credit k u r j i 1

def electedGather (k : KLaunch) (u : Nat) (z : Job) : List Point :=
  let end_ := time (z.endTile k)
  (List.range (tiles k z.r)).flatMap (fun j => gather k u z.r z.p (z.I+j) j) ++
  (if tiles k z.r = 2 then [wait (end_+10) 229560 (z.p+1)] else []) ++
  [give (end_+11) 229568 z.p u]

def gathers (t : Thread k) (z : Job) : List Point :=
  call (time z.I+76) ::
  (if elected t then electedGather k (wp t-4) z else []) ++
  call (time (z.endTile k)+12) :: reply k t.2 z

def query (p I : Nat) : List Point :=
  let t := time I
  [give (t+80) 229408 p 1,give (t+81) 229408 p 2] ++
  (List.range 8).map (fun j => give (t+82+j) 229400 p (1+j)) ++
  [give (t+90) 229408 p 0,wait (t+91) 229408 (p+1),give (t+92) 229424 p 0,
    give (t+93) 229400 p 0,wait (t+94) 229400 (p+1),give (t+95) 229416 p 0]

def score (p i j : Nat) : List Point :=
  let t := time i
  let w := 229488+16*(i%3)
  [wait (t+135) 229544 i, wait (t+136) 229536 (i+1), give (t+137) 229456 i 0] ++
  (if j = 0 then [wait (t+138) 229416 (p+1)] else []) ++
  [give (t+139) w (i/3) 0, wait (t+140) w (i/3+1),
   give (t+141) (w+8) (i/3) 0, wait (t+142) (w+8) (i/3+1),
   give (t+143) (229432+8*(i%3)) (i/3) 0]

def product (i t : Nat) : List Point :=
  [wait t 229552 (i+1),give (t+1) (229464+8*(i%3)) (i/3) 0]

def turn (p i j : Nat) : List Point :=
  score p i j ++ if j = 0 then [] else product (i-1) (time i+144)

def issuer (k : KLaunch) (z : Job) : List Point :=
  query z.p z.I ++
  (List.range (tiles k z.r)).flatMap (fun j => turn z.p (z.I+j) j) ++
  product (z.endTile k-1) (time (z.endTile k)+10) ++ reply k 256 z

def beforeScale (t : Thread k) (i j : Nat) : List Point :=
  let x := time i
  let b := Soft.sync (wp t)
  [bar (x+200) b,wait (x+201) (229432+8*(i%3)) (i/3+1),
    wait (x+202) (229576+8*(i%3)) (i/3+1),
    call (x+203),call (x+204),call (x+205),give (x+206) 229544 i t.2,
    bar (x+207) b,give (x+208) (229600+8*(i%3)) (i/3) t.2,
    bar (x+209) .all,call (x+210)] ++
  if j = 0 then [] else [wait (x+211) (229464+8*((i-1)%3)) ((i-1)/3+1)]

def afterScale (t : Thread k) (i : Nat) : Point := give (time i+244) 229552 i t.2

def softTicks (t : Thread k) (z : Job) : List MbOp :=
  let e := z.endTile k
  [.arrive 229560 z.p t.2] ++
  (List.range (tiles k z.r)).flatMap (fun j =>
    ops (beforeScale t (z.I+j) j ++ [afterScale t (z.I+j)])) ++
  [.wait 229568 (z.p+1),.wait (229464+8*((e-1)%3)) ((e-1)/3+1)] ++
  ops (reply k t.2 z)

def rowTicks (t : Thread k) (z : Job) : List MbOp :=
  if wp t < 4 then softTicks t z else if wp t < 8 then ops (gathers t z)
  else if wp t = 9 then
    if ln t < 8 then ops (masks k (ln t) z) else if ln t = 8 then ops (scheduler k z) else []
  else if wp t = 8 then if elected t then ops (issuer k z) else []
  else ops (rotaries k (t.2.val-320) z)

end Lachesis.SparseAttention.Progress
