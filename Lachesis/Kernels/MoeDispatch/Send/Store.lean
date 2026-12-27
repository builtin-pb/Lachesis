import Kernels.AllReduce.Poll.Read
import Kernels.MoeDispatch.Prefix

/-! # A vector store with an unverified destination

Walk through the instruction before justifying its address. Failure of
address resolution emits only failure and advances without changing
registers. After proving the pointer read, the same record reduces to
the ordinary vector write into the peer's heap. -/

namespace Lachesis
open Front Flow Dispatch

def Dispatch.vectorStore (e : Env Reg Location) (addr : Nat) (xs : List Nat) : Record :=
  match e.elems (.sp .global) 4 xs.length addr with
  | some ls => writeVec ls .weak 4 xs
  | none => StepOut.fail ⟨[],[]⟩

namespace AllReduce.Track.Walk

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {line : Nat → Flow.Line} {N i j pc m v : Nat} {a : Src Reg}
    {b : Regs} {rs : List (Nat × Record)} {as : List (Src Reg)} {xs : List Nat}

theorem scatter (p : T.Walk i j pc m b rs)
    (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st .weak (.sp .global) 4 a as))
    (ha : opd 0 b a = some v) (hv : vals 0 b as = some xs) (len : as.length = xs.length) :
    T.Walk i (j+1) (pc+1) m b (rs ++ [(j,vectorStore e v xs)]) := by
  unfold vectorStore
  rw [← len]
  cases mem : e.elems (.sp .global) 4 as.length v with
  | some ls => exact p.put h hp hc ha hv mem
  | none =>
    obtain ⟨c,hr,hz⟩ := Poll.broken p h hp hc (by
      intro s kn u c
      rw [Instr.step,kn.opd h ha]
      simp only [Option.bind_eq_bind,Option.bind_some,mem,Option.bind_none])
    exact ⟨p.path.act (p.live h hp) hr,by rw [hz]; exact p.here.next⟩

end AllReduce.Track.Walk
end Lachesis
#print axioms Lachesis.AllReduce.Track.Walk.scatter
