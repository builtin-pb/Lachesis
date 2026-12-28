import Kernels.FA4SplitContext.PreparePlan

/-! # Four packed FP32 words issued in one store -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat}
  {pc m n : Nat} {regs : Regs} {tail : List (Entry L)}

def write4 (pc : Nat) (fs : List (List L)) (allow : List Nat → Prop) : Entry L where
  pc := pc
  shape _ r := ∃ vs, allow vs ∧ r = ⟨[(fs.zip vs).map fun (l,x) => .acc ⟨l,.write .weak (x % 2^32)⟩],[]⟩

theorem put4 (text : OfText env line N W)
    {a : Nat} {dst : Src Reg} {src : List (Src Reg)} {sp : Win} {fs : List (List L)}
    {allow : List Nat → Prop} {vs : List Nat}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st .weak sp 4 dst src))
    (len : src.length = 4)
    (addr : opd W regs dst = some a)
    (mem : env.elems sp 4 4 a = some fs)
    (values : vals W regs src = some vs) (yes : allow vs)
    (next : Walk env n (pc+1) m regs tail) :
    Walk env (n+1) pc m regs (write4 pc fs allow :: tail) := by
  let op : Instr Reg := .st .weak sp 4 dst src
  have step (s : State) (hs : At (fun _ => True) s pc m regs) (u : Told) (d : Pick) :
      Instr.step env s u d op =
        some (⟨[(fs.zip vs).map fun (l,x) => .acc ⟨l,.write .weak (x % 2^32)⟩],[]⟩,s.adv) := by
    simp only [op,Instr.step,hs.kn.opd text addr,len,mem,hs.kn.opds text values,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s recd t hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨vs,yes,rfl⟩,fun _ => ⟨_,_,hs.next,next⟩⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.put4
