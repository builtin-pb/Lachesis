import Kernels.FA4SplitContext.PreparePlan

/-! # The five word loads and the one atomic addition of prepare

A load that receives something other than the expected word can end
the trace. The atomic's return register is dead. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def read (pc : Nat) (bytes : List L) (v : Nat) : Entry L where
  pc := pc
  shape _ r := ∃ w, r = ⟨[[.acc ⟨bytes,.read .weak .ret w⟩]],[]⟩
  reply r := r = ⟨[[.acc ⟨bytes,.read .weak .ret (.num v)⟩]],[]⟩

theorem getN (text : OfText env line N W)
    {sp : Win} {addr : Src Reg} {x a v k : Nat} {bytes : List L}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak sp k [x] addr))
    (address : opd W b addr = some a) (mem : env.bytes sp k k a = some bytes)
    (fit : v < 2^(8*k)) (next : Walk env n (pc+1) m ((x,v)::b) tail) :
    Walk env (n+1) pc m b (read pc bytes v :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d (.ld .weak sp k [x] addr) =
        some (⟨[[.acc ⟨bytes,.read .weak .ret (u.own 0)⟩]],[]⟩,(s.set x ((u.own 0).loaded k (d.num 0))).adv) := by
    simp only [Instr.step,loadStep,hs.kn.opd text address,List.length_singleton,Env.elems_one,
      mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,rfl⟩,fun hr => ?_⟩
  have value : u.own 0 = .num v := by simpa [read] using hr
  rw [value,Val.loaded,Nat.mod_eq_of_lt fit]
  exact ⟨_,_,(hs.set x v).next,next⟩

theorem get (text : OfText env line N W)
    {sp : Win} {addr : Src Reg} {x a v : Nat} {bytes : List L}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak sp 4 [x] addr))
    (address : opd W b addr = some a) (mem : env.bytes sp 4 4 a = some bytes)
    (fit : v < 2^32) (next : Walk env n (pc+1) m ((x,v)::b) tail) :
    Walk env (n+1) pc m b (read pc bytes v :: tail) := by
  exact getN text hp hc address mem fit next

def total (bytes : List L) (w : Nat) : Entry L where
  pc := 87
  shape _ r := ∃ v, r = ⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.add 32)) [w] 4) (some .ret) v⟩]],[]⟩

theorem atomic (text : OfText env scheduler.line 117 0) {w : Nat} {bytes : List L}
    (addr : b.lookup 20 = some 1024) (val : b.lookup 88 = some w)
    (mem : env.bytes (.sp .shared) 4 4 1024 = some bytes) (fit : w < 2^32)
    (next : ∀ y, Walk env n 88 m ((90,y)::b) tail) :
    Walk env (n+1) 87 m b (total bytes w :: tail) := by
  let i : Instr Reg := .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .shared) 4
    (.alu (.add 32)) 90 (.disp 20 32 0) [.reg 88]
  have step (s : State) (hs : At (fun _ => True) s 87 m b) (u : Told) (d : Pick) :
      Instr.step env s u d i = some (⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.relaxed) .gpu)
        (.atom (.alu (.add 32)) [w] 4) (some .ret) (u.own 0)⟩]],[]⟩,
        (s.set 90 ((u.own 0).loaded 4 (d.num 0))).adv) := by
    have ha : opd 0 b (.disp 20 32 0) = some 1024 := by rw [opd,addr]; rfl
    have hv : vals 0 b [.reg 88] = some [w] := by rw [vals,opd,val]; rfl
    simp only [i,Instr.step,hs.kn.opd text ha,mem,hs.kn.opds text hv,Option.bind_eq_bind,
      Option.bind_some,List.map_cons,List.map_nil,show w % 2^(8*4) = w from Nat.mod_eq_of_lt fit]
    rfl
  refine act text rfl (i:=i) rfl (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨_,rfl⟩,fun _ => ⟨_,_,(hs.set _ _).next,next _⟩⟩

end Lachesis.FA4SplitContext.Prepare
