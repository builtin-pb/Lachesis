import Kernels.FA4SplitContext.PrepareFields

/-! # Sixteen bytes moved as two packed 64-bit data words -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {e : Env Reg L} {m n N W pc : Nat} {b : Regs}
  {tail : List (Entry L)} {line : Nat → Flow.Line}

theorem get_pair (text : OfText e line N W)
    {x y l r a : Nat} {src : Src Reg} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .shared) 8 [x,y] src))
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

def pairOut (pc : Nat) (left right : List L) (l r : Nat) : Entry L where
  pc := pc
  shape _ out := out = ⟨[[.acc ⟨left,.write .weak (l % 2^64)⟩,
    .acc ⟨right,.write .weak (r % 2^64)⟩]],[]⟩

theorem put_pair (text : OfText e line N W)
    {l r a : Nat} {dst x y : Src Reg} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st .weak (.sp .global) 8 dst [x,y]))
    (addr : opd W b dst = some a)
    (mem : e.elems (.sp .global) 8 2 a = some [left,right])
    (vals' : vals W b [x,y] = some [l,r])
    (next : Walk e n (pc+1) m b tail) :
    Walk e (n+1) pc m b (pairOut pc left right l r :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step e s u d (.st .weak (.sp .global) 8 dst [x,y]) =
        some (⟨[[.acc ⟨left,.write .weak (l % 2^64)⟩,
          .acc ⟨right,.write .weak (r % 2^64)⟩]],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd text addr,List.length_cons,List.length_nil,
      Nat.zero_add,mem,hs.kn.opds text vals',Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s recd z hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.put_pair
