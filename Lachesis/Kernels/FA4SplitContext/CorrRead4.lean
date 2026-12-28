import Kernels.FA4SplitContext.PreparePlan

/-! # Four words loaded together -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat}
  {pc m n : Nat} {regs : Regs} {tail : List (Entry L)}

def read4 (pc : Nat) (f₀ f₁ f₂ f₃ : List L) (v₀ v₁ v₂ v₃ : Nat) : Entry L where
  pc := pc
  shape _ r := ∃ x y z w, r = ⟨[[.acc ⟨f₀,.read .weak .ret x⟩,.acc ⟨f₁,.read .weak .ret y⟩,
    .acc ⟨f₂,.read .weak .ret z⟩,.acc ⟨f₃,.read .weak .ret w⟩]],[]⟩
  reply r := r = ⟨[[.acc ⟨f₀,.read .weak .ret (.num v₀)⟩,.acc ⟨f₁,.read .weak .ret (.num v₁)⟩,
    .acc ⟨f₂,.read .weak .ret (.num v₂)⟩,.acc ⟨f₃,.read .weak .ret (.num v₃)⟩]],[]⟩

theorem get4 (text : OfText env line N W)
    {a x y z w l r p q k : Nat} {src : Src Reg} {sp : Win} {left right third fourth : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak sp k [x,y,z,w] src))
    (addr : opd W regs src = some a)
    (mem : env.elems sp k 4 a = some [left,right,third,fourth])
    (hl : l < 2^(8*k)) (hr : r < 2^(8*k))
    (ht : p < 2^(8*k)) (hf : q < 2^(8*k))
    (next : Walk env n (pc+1) m ((w,q)::(z,p)::(y,r)::(x,l)::regs) tail) :
    Walk env (n+1) pc m regs (read4 pc left right third fourth l r p q :: tail) := by
  let op : Instr Reg := .ld .weak sp k [x,y,z,w] src
  have step (s : State) (hs : At (fun _ => True) s pc m regs) (u : Told) (d : Pick) :
      Instr.step env s u d op =
        some (⟨[[.acc ⟨left,.read .weak .ret (u.own 0)⟩,.acc ⟨right,.read .weak .ret (u.own 1)⟩,
          .acc ⟨third,.read .weak .ret (u.own 2)⟩,.acc ⟨fourth,.read .weak .ret (u.own 3)⟩]],[]⟩,
          ((((s.set x ((u.own 0).loaded k (d.num 0))).set y ((u.own 1).loaded k (d.num 1))).set
            z ((u.own 2).loaded k (d.num 2))).set w ((u.own 3).loaded k (d.num 3))).adv) := by
    simp only [op,Instr.step,loadStep,hs.kn.opd text addr,
      List.length_cons,List.length_nil,Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s recd t hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,_,_,_,rfl⟩,fun rep => ?_⟩
  have value : u.own 0 = .num l ∧ u.own 1 = .num r ∧ u.own 2 = .num p ∧ u.own 3 = .num q := by
    simpa [read4] using rep
  rw [value.1,value.2.1,value.2.2.1,value.2.2.2,Val.loaded,Val.loaded,Val.loaded,Val.loaded,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hf]
  exact ⟨_,_,((((hs.set x l).set y r).set z p).set w q).next,next⟩


end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.get4
