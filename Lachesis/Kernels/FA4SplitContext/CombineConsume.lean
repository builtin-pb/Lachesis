import Kernels.FA4SplitContext.CombineInitial
import Kernels.FA4SplitContext.CombineAhead
import Kernels.FA4SplitContext.PrepareFields
import Proofs.Kit.AluTotal

/-! # The five vector-use sites

The main loop visits four sites per trip, the tail repeats one. At each
site k the multiplier is read first. The load of the two 64-bit words
is conditional, so a zero or exceptional weight never requires that
load's reply. The shared prefetch and wait still take place.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Lachesis.Float (f32)

structure Inputs (L : Type) where
  weight : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  weightBytes : Nat → List L
  loBytes : Nat → List L
  hiBytes : Nat → List L
  src : Nat → List L
  dst : Nat → List L

variable {L : Type}

structure Ready (e : Env Reg L) (c : Call) (t sh d r h visits : Nat) (B : Inputs L) : Prop where
  vectors : Vectors e c t sh d r h B.src B.dst
  head : h < 16
  thread : t < 256
  room : sh+17536 ≤ 2^32
  live : visits ≤ d
  weight : ∀ k < visits, e.bytes (.sp .shared) 4 4 (sh+4*slot (8*k+t/32)) = some (B.weightBytes k)
  pair : ∀ k < visits, e.elems (.sp .shared) 8 2 (sh+ring k t) = some [B.loBytes k,B.hiBytes k]
  bounded : ∀ k < visits, B.weight k < 2^32 ∧ B.lo k < 2^64 ∧ B.hi k < 2^64

def skipPair (w : Nat) := (AluOp.fsetp ⟨true,true,false,true⟩ f32 false 1).apply [w,0]

/-- The packed multiply followed by the separate add for one register. -/
def PairAdd (w x a y : Nat) : Prop :=
  ∃ p, (AluOp.flt .mul f32 2 .rn false false).gives [AluOp.apply (.pack 32) [w,w],x] p ∧
    (AluOp.flt .add f32 2 .rn false false).gives [a,p] y

def Accum (B : Inputs L) : Nat → Nat → Nat → Prop
  | 0, x, y => x = 0 ∧ y = 0
  | k+1, x, y =>
    if skipPair (B.weight k) = 0 then
      ∃ a b, Accum B k a b ∧ PairAdd (B.weight k) (B.lo k) a x ∧ PairAdd (B.weight k) (B.hi k) b y
    else Accum B k x y

/-- The columns are the weight computation, weight register, commit PC,
vector load PC and the two cursor registers. -/
structure Site where
  start : Nat
  wt : Nat
  close : Nat
  load : Nat
  low : Nat
  high : Nat

def site (j : Fin 5) : Site :=
  if j.val = 0 then ⟨346,336,366,371,321,320⟩ else
  if j.val = 1 then ⟨383,367,402,407,355,357⟩ else
  if j.val = 2 then ⟨418,396,437,442,384,386⟩ else
  if j.val = 3 then ⟨453,425,473,478,413,415⟩ else ⟨499,460,521,528,321,320⟩

def consume (B : Inputs L) (j : Fin 5) (k : Nat) :=
  if skipPair (B.weight k) = 0 then
    [twins (site j).load (B.loBytes k) (B.hiBytes k) (B.lo k) (B.hi k)]
  else []

def body (B : Inputs L) (j : Fin 5) (k visits : Nat) :=
  let s := site j
  read (s.start+9) (B.weightBytes k) (B.weight k) ::
    (candidate (s.start+18) (k+3) visits B.src B.dst ++
      commit s.close :: drain (s.close+1) 3 :: consume B j k)

def exit_regs (c : Call) (t r h : Nat) : Regs :=
  [(192,0),(209,4*(t%32)),(194,r),(207,h),(12,2048),(11,128),(15,c.base .out)]

def fixed (c : Call) (t sh r h visits : Nat) : Regs :=
  (311,visits-1)::(316,visits%4)::(176,t/32)::(25,sh)::(4,2048*c.queries)::
    (198,row_base c r h)::(184,sh+16*t)::(185,sh+16*t+1152)::exit_regs c t r h

/-- k is the first visit of the unrolled group, or the current visit in
the tail. The second unrolled copy also produces k+4 in r33, retained
through the fourth copy to control the back edge. -/
def counters (j : Fin 5) (k visits : Nat) : Regs :=
  if j.val = 4 then
    [(322,k),(447,2^32-(visits-k)),(448,(k+3)%4),(449,k%4),(450,k+3)]
  else (325,k)::(322,4*(visits/4))::
    ((if j.val = 0 then [] else [(352,0)]) ++ (if 2 ≤ j.val then [(368,k+4)] else []))

def frame (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  let i := if j.val = 4 then k else k+j.val
  (318,x)::(323,y)::((site j).low,i%8)::((site j).high,i/8)::
    (counters j k visits ++ fixed c t sh r h visits)

variable {e : Env Reg L} {n m pc W : Nat} {tail : List (Entry L)} {b : Regs}

theorem get_pair (text : OfText e combine.line 567 W)
    {x y l r a : Nat} {src : Src Reg} {left right : List L}
    (hp : Nat.blt pc 567 = true)
    (hc : combine.line pc = (none,.ld .weak (.sp .shared) 8 [x,y] src))
    (addr : opd W b src = some a)
    (mem : e.elems (.sp .shared) 8 2 a = some [left,right])
    (hl : l < 2^64) (hr : r < 2^64)
    (next : Walk e n (pc+1) m ((y,r)::(x,l)::b) tail) :
    Walk e (n+1) pc m b (twins pc left right l r :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step e s u d (.ld .weak (.sp .shared) 8 [x,y] src) =
        some (⟨[[.acc ⟨left,.read .weak .ret (u.own 0)⟩,.acc ⟨right,.read .weak .ret (u.own 1)⟩]],[]⟩,
          ((s.set x ((u.own 0).loaded 8 (d.num 0))).set y ((u.own 1).loaded 8 (d.num 1))).adv) := by
    simp only [Instr.step,loadStep,hs.kn.opd text addr,List.length_cons,List.length_nil,
      Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s recd z hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,_,rfl⟩,fun rep => ?_⟩
  have value : u.own 0 = .num l ∧ u.own 1 = .num r := by simpa [twins] using rep
  rw [value.1,value.2,Val.loaded,Val.loaded,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr]
  exact ⟨_,_,((hs.set x l).set y r).next,next⟩

end Lachesis.FA4SplitContext.Combine
