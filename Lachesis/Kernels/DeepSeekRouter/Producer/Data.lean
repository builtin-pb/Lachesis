import Kernels.DeepSeekRouter.Producer.Reduce
import Kernels.DeepSeekRouter.Producer.Access
import Kernels.DeepSeekRouter.Producer.Field
import Kernels.DeepSeekRouter.Producer.Addresses
import Kernels.DeepSeekRouter.Producer.Ranking
import Kernels.DeepSeekRouter.Producer.Code
import Kernels.DeepSeekRouter.Producer.Sites

/-! # Producer lane data

The score arrays, reductions and map outputs are written in instruction
order. Each segment knows the actual step numbers of its memory accesses.
A meeting stores the exact offered argument and the actual input table.
These definitions serve the instruction walks and their consumers.
-/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {t : S.Thread}

/-! ## Bias -/

noncomputable def head (g : Gate) (k : KLaunch) (t : S.Thread) (u : Told) (v : Val) : Acts :=
  [(7,warp (S := S) g t 0 7 (group t) u),
   (10,param (S := S) g t 192 4 32),
   (12,param (S := S) g t 188 4 8),
   (19,param (S := S) g t 100 4 256),
   (22,param (S := S) g t 176 8 (Arr.bias.addr k)),
   (27,param (S := S) g t 184 4 1056776),
   (35,read (arrayBytes (S := S) k t .bias (4*tid t) 4) v)]

/-! ## Scratch -/

def clear (k : KLaunch) (t : S.Thread) (ix : Nat) : Record :=
  write (arrayBytes (S := S) k t .scratch (4*ix) 4) 0

def stores (k : KLaunch) (t : S.Thread) : Acts :=
  if slot t < 512 then
    [(70, clear (S := S) k t (slot t))] ++
      if rows k = 1 then [(78, clear (S := S) k t (slot t + 256))] else []
  else []

def afterClear (k : KLaunch) (t : S.Thread) :=
  if slot t < 512 then if rows k = 1 then 85 else 77 else 53

noncomputable def countArgs (g : Gate) (k : KLaunch) (t : S.Thread) : Acts :=
  [(39,param (S := S) g t 8 8 (Arr.scratch.addr k)),
   (46,param (S := S) g t 100 4 256),
   (47,param (S := S) g t 124 4 0)]

/-! ## Gate -/

def extra : Gate → Nat | .fp32 => 0 | .bf16 => 1

def Widen : Gate → Nat → Nat → Prop
  | .fp32, v, x => v = x
  | .bf16, v, x =>
    (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [v] x

def gridWait : Record := ⟨[[.asyncWait .grid]],[]⟩

noncomputable def preGate (g : Gate) (k : KLaunch) (t : S.Thread) (j : Nat) : Acts :=
  [(j,param (S:=S) g t 0 1 1),(j+3,gridWait),
    (j+4,param (S:=S) g t 88 8 (Arr.logits.addr k))]

def logitBytes (g : Gate) (k : KLaunch) (t : S.Thread) :=
  arrayBytes (S := S) k t .logits (g.width * slot t) g.width

/-! ## Scores -/

structure Scores (g : Gate) where
  groupReply : Told
  correctionReply : Val
  logitReply : Val
  correction : Nat
  raw : Nat
  x : Nat
  v : Nat
  narrow : Nat
  score : Nat
  correctionRead : Loaded 4 correctionReply correction
  logitRead : Loaded g.width logitReply raw
  widened : Widen g raw x
  compute : Score x correction v narrow score
  valueBound : v < 2^32
  scoreBound : score < 2^32

def scoreStores (t : S.Thread) (j v s : Nat) : Acts :=
  [(j+6,write (sharedWord (S:=S) t (tid t)) v),
   (j+13,write (sharedWord (S:=S) t (256+tid t)) s)]

def tanhAt (g : Gate) (k : KLaunch) (t : S.Thread) := afterClear k t + 15 + extra g + 1

noncomputable def Scores.events (s : Scores g) (k : KLaunch) (t : S.Thread) : Acts :=
  ((((head (S:=S) g k t s.groupReply s.correctionReply ++ countArgs (S:=S) g k t) ++
    stores (S:=S) k t) ++ preGate (S:=S) g k t (afterClear k t)) ++
    [(afterClear k t + 14,read (logitBytes (S:=S) g k t) s.logitReply)]) ++
    scoreStores (S:=S) t (tanhAt g k t) s.v s.score

/-! ## Publish -/

def replace (r : Pair) (pad x : Nat) : Nat :=
  AluOp.apply .selp [pad,x,AluOp.apply (.setp .eq 64 false) [r.winner,x]]

def secondKey (t : S.Thread) (s : Nat) (r : Pair) :=
  replace r (Key.reset (Key.index (tid t))) (Key.encode s (tid t))

def pairEvents (g : Gate) (t : S.Thread) (j s : Nat) (r u : Pair) : Acts :=
  r.events (S:=S) g t (j+11) 1 140 (Key.encode s (tid t)) ++
    u.events (S:=S) g t (j+23) 3 152 (secondKey t s r)

def isLeader (t : S.Thread) : Prop := (leader t).val = lane t
instance (t : S.Thread) : Decidable (isLeader t) := inferInstanceAs (Decidable ((leader t).val = lane t))

def sumStore (t : S.Thread) (j v : Nat) : Acts :=
  if isLeader t then [(j+17,write (sharedWord (S:=S) t (512+group t)) v)] else []

def barAt (t : S.Thread) (j : Nat) : Nat := if isLeader t then j+18 else j+5

def sumEvents (g : Gate) (t : S.Thread) (j v : Nat) (u : Told) : Acts :=
  [(j,warp (S:=S) g t 5 159 0 u)] ++ sumStore (S:=S) t j v

structure Phase (g : Gate) (t : S.Thread) where
  scores : Scores g
  groupReply : ∃ o, scores.groupReply.ins 0 = some o ∧ o.arg = group t
  fst : Pair
  snd : Pair
  election : Told
  sum : Nat
  plus : isLeader t → Plus (Key.unscore fst.upper) (Key.unscore snd.upper) sum
  barrier : Told

def firstAt (g : Gate) (k : KLaunch) (t : S.Thread) := tanhAt g k t + 14
def electionAt (g : Gate) (k : KLaunch) (t : S.Thread) := firstAt g k t + 30
def barrierAt (g : Gate) (k : KLaunch) (t : S.Thread) := barAt t (electionAt g k t)

noncomputable def Phase.events (d : Phase g t) (k : KLaunch) : Acts :=
  ((d.scores.events (S:=S) k t ++
      pairEvents (S:=S) g t (firstAt g k t) d.scores.score d.fst d.snd) ++
      sumEvents (S:=S) g t (electionAt g k t) d.sum d.election) ++
    [(barrierAt g k t,Dispatch.barrier (S:=S) t 6 (pos g 177) d.barrier)]

/-! ## Groups -/

def groupTag (t : S.Thread) := AluOp.apply (.xor 32) [lane t,65535]
def groupKey (t : S.Thread) (s : Nat) := Key.pack (Key.score s) (groupTag t)

structure Groups (t : S.Thread) where
  reply : Val
  sum : Nat
  load : if lane t < 8 then Loaded 4 reply sum else sum = 4286578688
  a : Pair
  b : Pair
  c : Pair
  d : Pair

def Groups.tables (d : Groups t) := [d.a.tables,d.b.tables,d.c.tables,d.d.tables]

def groupRead (t : S.Thread) (j : Nat) (y : Val) : Acts :=
  if lane t < 8 then [(j+7,read (sharedWord (S:=S) t (512+lane t)) y)] else []

def groupsAt (t : S.Thread) (j : Nat) : Nat := if lane t < 8 then j+8 else j+4

def groupPairs (g : Gate) (t : S.Thread) (j s : Nat) (a b c d : Pair) : Acts :=
  let k := groupKey t s
  let pad := Key.reset (groupTag t)
  let k₁ := replace a pad k
  let k₂ := replace b pad k₁
  let k₃ := replace c pad k₂
  ((a.events (S:=S) g t (j+9) 7 197 k ++
    b.events (S:=S) g t (j+23) 9 211 k₁) ++
    c.events (S:=S) g t (j+36) 11 224 k₂) ++
    d.events (S:=S) g t (j+49) 13 237 k₃

noncomputable def Groups.events (d : Groups t) (g : Gate) (j : Nat) : Acts :=
  ([(j,param (S:=S) g t 188 4 8)] ++ groupRead (S:=S) t j d.reply) ++
    groupPairs (S:=S) g t (groupsAt t j) d.sum d.a d.b d.c d.d

/-! ## Gather -/

def memberId (t : S.Thread) (r : Pair) := 32*r.value + lane t

structure Member (r : Pair) where
  reply : Val
  score : Nat
  valid : if r.value < 8 then Loaded 4 reply score else score = 4286578688

def Member.key {r : Pair} (y : Member r) (t : S.Thread) := Key.encode y.score (memberId t r)

def Member.events {r : Pair} (y : Member r) (t : S.Thread) (j : Nat) : Acts :=
  if r.value < 8 then [(j+11,read (sharedWord (S:=S) t (256+memberId t r)) y.reply)] else []

def nextMember (r : Pair) (j : Nat) := if r.value < 8 then j+12 else j+8

structure Gather (d : Groups t) where
  u : Member d.a
  v : Member d.b
  w : Member d.c
  x : Member d.d

def getA (j : Nat) := j+1
def getB (d : Groups t) (j : Nat) := nextMember d.a (getA j)+1
def getC (d : Groups t) (j : Nat) := nextMember d.b (getB d j)+1
def getD (d : Groups t) (j : Nat) := nextMember d.c (getC d j)+1
def sortAt (d : Groups t) (j : Nat) := nextMember d.d (getD d j)

noncomputable def Gather.events {d : Groups t} (w : Gather d) (g : Gate) (j : Nat) : Acts :=
  [(j,pairParam (S:=S) g t 192 4 32 4)] ++
  w.u.events (S:=S) t (getA j) ++ w.v.events (S:=S) t (getB d j) ++
  w.w.events (S:=S) t (getC d j) ++ w.x.events (S:=S) t (getD d j)

/-! ## Network -/

def Gather.sorted {d : Groups t} (z : Gather d) : Quad :=
  Quad.sorted (z.u.key t) (z.v.key t) (z.w.key t) (z.x.key t)
    (Key.encode_lt ..) (Key.encode_lt ..) (Key.encode_lt ..) (Key.encode_lt ..)

def Gather.pad {d : Groups t} (_z : Gather d) := Key.reset (Key.index (memberId t d.d))

/-! ## Pass -/

structure Pass where
  a : Pair
  b : Pair
  c : Pair
  d : Pair

def Pass.tables (p : Pass) := [p.a.tables,p.b.tables,p.c.tables,p.d.tables]

def Pass.after3 (p : Pass) (q : Quad) (pad : Nat) (hp : pad < 2^64) :=
  ((q.next p.a.winner pad hp).next p.b.winner pad hp).next p.c.winner pad hp

def Pass.after4 (p : Pass) (q : Quad) (pad : Nat) (hp : pad < 2^64) :=
  (p.after3 q pad hp).next p.d.winner pad hp

def saved (t : S.Thread) (j n : Nat) (r : Pair) : Acts :=
  [(j,write (localWord (S:=S) t n) r.value)]

def Pass.events (p : Pass) (g : Gate) (t : S.Thread) (j n m : Nat)
    (q : Quad) (pad : Nat) (hp : pad < 2^64) : Acts :=
  let x := q.next p.a.winner pad hp
  let y := x.next p.b.winner pad hp
  let z := y.next p.c.winner pad hp
  p.a.events (S:=S) g t (j+2) m 363 q.a ++ saved (S:=S) t (j+12) n p.a ++
  p.b.events (S:=S) g t (j+20) (m+2) 381 x.a ++ saved (S:=S) t (j+30) (n+1) p.b ++
  p.c.events (S:=S) g t (j+38) (m+4) 399 y.a ++ saved (S:=S) t (j+48) (n+2) p.c ++
  p.d.events (S:=S) g t (j+56) (m+6) 417 z.a ++ saved (S:=S) t (j+66) (n+3) p.d

/-! ## Local -/

def probeAt (t : S.Thread) (j k : Nat) :=
  j + 3*k + (if lane t < k then 1 else 0)

def probeEvents (t : S.Thread) (j k x : Nat) : Acts :=
  if lane t < k then [(j + 3*lane t + 2, read (localWord (S:=S) t (lane t)) (.num x))] else []

/-! ## Normalize -/

def partner (t : S.Thread) (k : Nat) : Fin 32 :=
  ⟨(lane t ^^^ (16 >>> k)) % 32,Nat.mod_lt _ (by decide)⟩

theorem partner_lt (t : S.Thread) (k : Nat) : lane t ^^^ (16 >>> k) < 32 :=
  Nat.xor_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide))
    (by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self ..) (by decide))

def sigEvents (t : S.Thread) (j x : Nat) (v : Val) : Acts :=
  if lane t < 8 then [(j+6,read (sharedWord (S:=S) t x) v)] else []

def sumAt (t : S.Thread) (j : Nat) := if lane t < 8 then j+7 else j+3

structure Sum (t : S.Thread) where
  stage : Nat → Nat
  told : Nat → Told
  plus : ∀ k < 5, ∃ o, (told k).ins (partner t k) = some o ∧
    Plus (stage k) o.arg (stage (k+1))

def Sum.events (d : Sum t) (g : Gate) (j : Nat) : Acts :=
  (List.range 5).map fun k =>
    (j+1+4*k,warp (S:=S) g t (31+k) (621+4*k) (d.stage k % 2^32) (d.told k))
def Quotient (g : Gate) (v total w : Nat) : Prop :=
  ∃ p q r, Times v g.scale p ∧ Plus total 0x1e3ce508 q ∧
    Float.Holds (.div false) true [p,q] r ∧ Narrow r w

/-! ## Output -/

def out (t : S.Thread) := 8*row t + lane t

def half (t : S.Thread) (k : KLaunch) (x : Arr) (o w : Nat) :=
  write (arrayBytes (S:=S) k t x o 2) (w%65536)

def packedStore (k : KLaunch) (t : S.Thread) (j x w : Nat) : Acts :=
  if lane t < 8 then
    [(j+12,half (S:=S) t k .packed (4*out t) w),
     (j+13,half (S:=S) t k .packed (4*out t+2) x)]
  else []

def weightStore (k : KLaunch) (t : S.Thread) (j w : Nat) : Acts :=
  if lane t < 8 then [(j+16,half (S:=S) t k .weight (2*out t) w)] else []

def weightAt (t : S.Thread) (j : Nat) := if lane t < 8 then j+14 else j+9
def nullableAt (t : S.Thread) (j : Nat) := if lane t < 8 then j+17 else j+13

noncomputable def packEvents (g : Gate) (k : KLaunch) (t : S.Thread) (j x w : Nat) : Acts :=
  [(j,param (S:=S) g t 136 4 8),(j+2,param (S:=S) g t 200 4 8),
    (j+5,param (S:=S) g t 168 8 (Arr.packed.addr k))] ++ packedStore (S:=S) k t j x w

noncomputable def weightEvents (g : Gate) (k : KLaunch) (t : S.Thread) (j w : Nat) : Acts :=
  [(j,param (S:=S) g t 124 4 0),(j+6,param (S:=S) g t 72 8 (Arr.weight.addr k)),
    (j+9,param (S:=S) g t 80 8 0)] ++ weightStore (S:=S) k t j w

def launchDependents (first : Bool) : Record :=
  ⟨[[.launchDependents first]],[]⟩

def returned : Record := ⟨[[.exit]],[]⟩

noncomputable def tailEvents (g : Gate) (t : S.Thread) (j : Nat) (first : Bool) : Acts :=
  [(j,param (S:=S) g t 0 1 1),(j+3,launchDependents first),(j+4,returned)]

/-! ## Trace -/

structure Decision (g : Gate) (t : S.Thread) where
  groups : Groups t
  members : Gather groups
  low : Pass
  high : Pass
  expert : Nat
  expertBound : expert < 288
  reply : Val
  sum : Sum t
  loaded : if lane t < 8 then Loaded 4 reply (sum.stage 0) else sum.stage 0 = 0
  weight : Nat
  normalized : Quotient g (sum.stage 0) (sum.stage 5) weight

theorem Gather.fits {d : Groups t} (z : Gather d) : z.pad < 2^64 := Key.reset_lt _

def gatherAt (t : S.Thread) (j : Nat) := groupsAt t j + 54
def lowAt (d : Groups t) (j : Nat) := sortAt d (gatherAt t j) + 67
def highAt (d : Groups t) (j : Nat) := lowAt d j + 79
def probeStart (d : Groups t) (j : Nat) := highAt d j + 89
def sigAt (d : Groups t) (j : Nat) := probeAt t (probeStart d j) 8 + 2
def butterflyAt (d : Groups t) (j : Nat) := sumAt t (sigAt d j)
def packAt (d : Groups t) (j : Nat) := butterflyAt d j + 25
def weightsAt (d : Groups t) (j : Nat) := weightAt t (packAt d j)
def flagsAt (d : Groups t) (j : Nat) := nullableAt t (weightsAt d j)

def Decision.rest (d : Decision g t) :=
  d.low.after4 d.members.sorted d.members.pad d.members.fits

noncomputable def Decision.events (d : Decision g t) (k : KLaunch) (j : Nat) : Acts :=
  let h := d.groups
  h.events g j ++
  d.members.events g (gatherAt t j) ++
  [(sortAt h (gatherAt t j),param (S:=S) g t 200 4 8)] ++
  d.low.events (S:=S) g t (lowAt h j) 0 15 d.members.sorted d.members.pad d.members.fits ++
  d.high.events (S:=S) g t (highAt h j) 4 23 d.rest d.members.pad d.members.fits ++
  probeEvents (S:=S) t (probeStart h j) 8 d.expert ++
  sigEvents (S:=S) t (sigAt h j) d.expert d.reply ++
  d.sum.events g (butterflyAt h j) ++
  [(butterflyAt h j+20,pairParam (S:=S) g t 216 4 g.scale 0x1e3ce508)] ++
  packEvents (S:=S) g k t (packAt h j) d.expert d.weight ++
  weightEvents (S:=S) g k t (weightsAt h j) d.weight ++
  [(flagsAt h j+5,param (S:=S) g t 144 8 0)]

structure Trace (g : Gate) (k : KLaunch) (t : S.Thread) where
  phase : Phase g t
  detail : group t = 0 → Decision g t
  first : Bool

variable {k : KLaunch}

namespace Trace

def start (g : Gate) (k : KLaunch) (t : S.Thread) := barrierAt g k t + 3

def endAt (d : Trace g k t) :=
  if h : group t = 0 then flagsAt (d.detail h).groups (start g k t)+10
  else start g k t

def length (d : Trace g k t) := d.endAt + 5

noncomputable def events (d : Trace g k t) : Acts :=
  (d.phase.events k ++
    (if h : group t = 0 then (d.detail h).events k (start g k t) else [])) ++
  tailEvents (S:=S) g t d.endAt d.first

end Trace

end Lachesis.Router.Producer
