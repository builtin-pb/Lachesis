import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Entry
import Kernels.AllReduce.Push.Turn

/-! # The two kinds of tickets

The rank counters use relaxed increments and the block counter uses
release increments. Both return the old word. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open AllReduce (VectorRead)

def increment (k r off : Nat) (w : Wr) (a : VectorRead) : Record :=
  ⟨[[.acc ⟨heapBytes k r off 4, .rmw (.strong (.relaxed,w) .gpu)
    (.atom (.alu (.add 32)) [1] 4) (some .ret) (a.told.own 0)⟩]],[]⟩

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i j pc d m base r off len N : Nat} {b : Regs} {rs : Actions} {a : Src Reg}
    {w : Wr} {line : Nat → Flow.Line}

theorem ticket (H : History S C) (h : OfText (S.prog.env t) line N 0)
    (g : Region S.launches[t.1] r r base len) (ho : off+4 ≤ len) (al : (base+off)%4 = 0)
    (p : T.Walk i j pc m b rs) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.atom (.strong (.relaxed,w) .gpu) (.sp .global)
      4 (.alu (.add 32)) d a [.imm 1]))
    (ha : opd 0 b a = some (base+off)) :
    ∃ y : VectorRead, T.Walk i (j+1) (pc+1) m ((d,y.get 0)::b)
      (rs ++ [(j,increment t.1.val r off w y)]) := by
  have mem := H.bytes_heap t (.inl rfl) g (by decide : 0 < 4) al ho
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.atom (.strong (.relaxed,w) .gpu)
        (.sp .global) 4 (.alu (.add 32)) d a [.imm 1]) =
        some (increment t.1.val r off w ⟨u,c⟩, ((T.state j).set d (reply u c 0)).adv) := by
    rw [Instr.step,p.here.kn.opd h ha]
    simp only [Option.bind_eq_bind,Option.bind_some,mem]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨⟨u,c⟩,p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.ticket
