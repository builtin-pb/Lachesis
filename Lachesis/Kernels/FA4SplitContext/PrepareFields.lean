import Kernels.FA4SplitContext.PrepareLayout
import Kernels.FA4SplitContext.PrepareParams

/-! # The scheduler's by-value fields, including the paired byte loads

Addresses are resolved against the declarations. The values to be
justified on issued steps are the corresponding slices of 'arg'. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat}
  {pc n m : Nat} {regs : Regs} {tail : List (Entry L)}

def twins (pc : Nat) (left right : List L) (x y : Nat) : Entry L where
  pc := pc
  shape _ r := ∃ v w, r = ⟨[[.acc ⟨left,.read .weak .ret v⟩,.acc ⟨right,.read .weak .ret w⟩]],[]⟩
  reply r := r = ⟨[[.acc ⟨left,.read .weak .ret (.num x)⟩,.acc ⟨right,.read .weak .ret (.num y)⟩]],[]⟩

theorem get2From (text : OfText env line N W)
    {a x y l r k : Nat} {src : Src Reg} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .param) k [x,y] src))
    (addr : opd W regs src = some a)
    (mem : env.elems (.sp .param) k 2 a = some [left,right])
    (hl : l < 2^(8*k)) (hr : r < 2^(8*k))
    (next : Walk env n (pc+1) m ((y,r)::(x,l)::regs) tail) :
    Walk env (n+1) pc m regs (twins pc left right l r :: tail) := by
  let op : Instr Reg := .ld .weak (.sp .param) k [x,y] src
  have step (s : State) (hs : At (fun _ => True) s pc m regs) (u : Told) (d : Pick) :
      Instr.step env s u d op =
        some (⟨[[.acc ⟨left,.read .weak .ret (u.own 0)⟩,.acc ⟨right,.read .weak .ret (u.own 1)⟩]],[]⟩,
          ((s.set x ((u.own 0).loaded k (d.num 0))).set y ((u.own 1).loaded k (d.num 1))).adv) := by
    simp only [op,Instr.step,loadStep,hs.kn.opd text addr,
      List.length_cons,List.length_nil,Nat.zero_add,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s recd z hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,_,rfl⟩,fun rep => ?_⟩
  have value : u.own 0 = .num l ∧ u.own 1 = .num r := by simpa [twins] using rep
  rw [value.1,value.2,Val.loaded,Val.loaded,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr]
  exact ⟨_,_,((hs.set x l).set y r).next,next⟩

theorem get2N (text : OfText env line N W)
    {a x y l r k : Nat} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .param) k [x,y] (.imm a)))
    (mem : env.elems (.sp .param) k 2 a = some [left,right])
    (hl : l < 2^(8*k)) (hr : r < 2^(8*k))
    (next : Walk env n (pc+1) m ((y,r)::(x,l)::regs) tail) :
    Walk env (n+1) pc m regs (twins pc left right l r :: tail) := by
  exact get2From (src := .imm a) text hp hc rfl mem hl hr next

theorem get2 (text : OfText env line N W)
    {a x y l r : Nat} {left right : List L}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak (.sp .param) 1 [x,y] (.imm a)))
    (mem : env.elems (.sp .param) 1 2 a = some [left,right])
    (hl : l < 256) (hr : r < 256)
    (next : Walk env n (pc+1) m ((y,r)::(x,l)::regs) tail) :
    Walk env (n+1) pc m regs (twins pc left right l r :: tail) := by
  exact get2N (k:=1) text hp hc mem hl hr next

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

noncomputable def par (t : S.Thread) (p : Launched) (pc i o k : Nat) : Entry (Option Nat × Loc) :=
  read pc (paramBytes (S:=S) t.1 (argVar scheduler.program i) o k) ((p.ℓ.arg i).field o k)

noncomputable def pair (t : S.Thread) (p : Launched) (pc i : Nat) : Entry (Option Nat × Loc) :=
  let bytes := paramBytes (S:=S) t.1 (argVar scheduler.program i)
  twins pc (bytes 8 1) (bytes 9 1) ((p.ℓ.arg i).field 8 1) ((p.ℓ.arg i).field 9 1)

theorem field_small (x o k : Nat) : x.field o k < 2^(8*k) := by
  rw [Nat.field,pow_mul]
  exact Nat.mod_lt _ (by positivity)

theorem parStep (H : History c S p f a) (ht : t.1.val = 0)
    {i o k x : Nat} {rest : List (Entry (Option Nat × Loc))}
    (hp : Nat.blt pc 117 = true)
    (hc : scheduler.line pc = (none,.ld .weak (.sp .param) k [x] (.imm ((argVar scheduler.program i).base + o))))
    (decl : scheduler.program.params[i]? = some (argVar scheduler.program i))
    (fits : 0 < k ∧ (argVar scheduler.program i).align % k = 0 ∧ o % k = 0 ∧
      o+k ≤ (argVar scheduler.program i).size)
    (next : Walk (S.prog.env t) n (pc+1) m ((x,(p.ℓ.arg i).field o k)::regs) rest) :
    Walk (S.prog.env t) (n+1) pc m regs (par t p pc i o k :: rest) := by
  obtain ⟨hk,ha,ho,he⟩ := fits
  have mem : argVar scheduler.program i ∈ S.launches[t.1].d.params := by
    rw [first H ht,kernel H]
    exact List.mem_of_getElem? decl
  exact getN (text H ht) hp hc rfl (H.param_bytes t mem hk ha ho he)
    (field_small _ _ _) next

private theorem pairMem (H : History c S p f a) (ht : t.1.val = 0)
    {i : Nat} (hi : i = 8 ∨ i = 10) :
    let v := argVar scheduler.program i
    (S.prog.env t).elems (.sp .param) 1 2 (v.base+8) =
      some [paramBytes (S:=S) t.1 v 8 1,paramBytes (S:=S) t.1 v 9 1] := by
  simp only [Env.elems,History.locate,first H ht,kernel H,KLaunch.locate,
    Vars.locateIn,KDecoded.vars_locate _ _ (show Space.param ≠ .shared by decide)]
  rcases hi with rfl|rfl <;> rfl

theorem pairStep (H : History c S p f a) (ht : t.1.val = 0)
    {i x y : Nat} {rest : List (Entry (Option Nat × Loc))}
    (hp : Nat.blt pc 117 = true)
    (hc : scheduler.line pc = (none,.ld .weak (.sp .param) 1 [x,y] (.imm ((argVar scheduler.program i).base + 8))))
    (hi : i = 8 ∨ i = 10)
    (next : Walk (S.prog.env t) n (pc+1) m
      ((y,(p.ℓ.arg i).field 9 1)::(x,(p.ℓ.arg i).field 8 1)::regs) rest) :
    Walk (S.prog.env t) (n+1) pc m regs (pair t p pc i :: rest) :=
  get2 (text H ht) hp hc (pairMem H ht hi) (field_small _ _ 1) (field_small _ _ 1) next

end Lachesis.FA4SplitContext.Prepare
