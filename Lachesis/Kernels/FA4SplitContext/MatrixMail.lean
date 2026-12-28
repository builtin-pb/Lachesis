import Kernels.FA4SplitContext.PrepareFields
import Kernels.FA4SplitContext.MatrixTail

/-! # Consume words two and three of W15's termination packet -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

section
variable {L : Type} {e : Env Reg L} {m n N W pc : Nat} {b : Regs}
  {tail : List (Entry L)} {line : Nat → Flow.Line}

theorem readPair (text : OfText e line N W)
    {x y l r a : Nat} {src : Src Reg} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .shared) 4 [x,y] src))
    (addr : opd W b src = some a)
    (mem : e.elems (.sp .shared) 4 2 a = some [left,right])
    (hl : l < 2^32) (hr : r < 2^32)
    (next : Walk e n (pc+1) m ((y,r)::(x,l)::b) tail) :
    Walk e (n+1) pc m b (twins pc left right l r :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step e s u d (.ld .weak (.sp .shared) 4 [x,y] src) =
        some (⟨[[.acc ⟨left,.read .weak .ret (u.own 0)⟩,.acc ⟨right,.read .weak .ret (u.own 1)⟩]],[]⟩,
          ((s.set x ((u.own 0).loaded 4 (d.num 0))).set y ((u.own 1).loaded 4 (d.num 1))).adv) := by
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
end

def pickup (x B i : Nat) :=
  [observe 2152 (shared x 2368 8) (Phase.odd .parity (i%2)),
   twins 2153 (shared x 2392 4) (shared x 2396 4) B 0,release 2156 (shared x 2376 8)]

variable {e : Env Reg Location} {m n x B i k : Nat} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0)

include text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1100000 in
theorem receive (bound : B ≤ 4) (box : Mail e (shared x))
    (mem : e.elems (.sp .shared) 4 2 3416 = some [shared x 2392 4,shared x 2396 4])
    (next : Walk e n 2159 m [(1170,0),(43,12)] tail) :
    Walk e (n+7) 2152 m (finished B i k) (pickup x B i ++ tail) := by
  refine wait (v:=i%2) text rfl rfl rfl box.full rfl ?_
  refine readPair (l:=B) (r:=0) text rfl rfl rfl mem (by omega) (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl (by rw [a_lts,ind_zero (lt_irrefl _)]) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl box.empty rfl rfl (by decide) fun y => ?_
  refine Go.alu text rfl rfl rfl rfl rfl (advance i) ?_
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  exact ⟨rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.receive
