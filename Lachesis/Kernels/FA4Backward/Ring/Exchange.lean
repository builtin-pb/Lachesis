import Kernels.FA4Backward.Ring.Shared
import Kernels.FA4Backward.Handoff

/-!
# Chaining earlier waits

A phase already heard in this prefix supplies all its arrival seats.
Select a seat whose issuer had to pass the next test in the chain.
The repeated dS exchange uses separate paths through its local reader
and its peer's completion. See Main.PulseReuse.
-/

namespace Lachesis.Exec.Ring

variable {I : Ids} {E W : Type} {G : Exec I E} {e q b : E}

/-- Either the arrival itself or its issuing instruction follows the
acquiring step of the wait loop. -/
theorem Acquire.before {d : Cond} (hq : Acquire G q d) (h : G.Admitted)
    (hp : G.po q b) (on : e = b ∨ G.issueOf e = some b) : G.Before q e := by
  have hr := hq.blocking.facts h
  obtain ⟨_,_,_,_,_,_,eq⟩ := hq
  have hb : G.Before q b := .single (.inl (.inl ⟨.inl hr.blocks,hp,.inl (by simp [acq,acc?,eq,Op.acq])⟩))
  rcases on with rfl | he
  · exact hb
  · exact hb.tail (.inl (.inr (.inl he)))

namespace Plan
variable {P : Plan W E} {shape : W → Nat → Mode} {w v : W} {m j n p : Nat}

/-- One step back through a seat of a previous wait, as in the Past.hop
case of Kernels.FA4Causal.Laws, here directly on events. -/
theorem Previous.hop (prev : P.Previous shape G e)
    (seen : ∃ q, P.wait w m q ∧ G.Before q e)
    (hj : j < m) (hp : p < (shape w j).slots)
    (edge : ∀ b, P.arr w j p b → ∃ r, P.wait v n r ∧ G.Before r b) :
    ∃ r, P.wait v n r ∧ G.Before r e := by
  obtain ⟨q,hq,hqe⟩ := seen
  obtain ⟨b,hb,hbq,_⟩ := prev w m q hq hqe j hj p hp
  obtain ⟨r,hr,hrb⟩ := edge b hb
  exact ⟨r,hr,hrb.trans (hbq.trans hqe)⟩

end Plan
end Lachesis.Exec.Ring
