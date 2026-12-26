import Kernels.GemmFp4.Contribute
import Kernels.GemmFp4.Ledger

/-! # Completed instructions have made all their contributions -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

namespace Stall
variable {ℓ : KLaunch} {C : Stall ℓ} {w : Word} {n m : Nat} {q : Seat} {t : Thread ℓ} {c : Slot} {f : Ref}

/-- The full execution names even events that have not completed.
The restriction retains the names of the completed events. -/
noncomputable def eventName (C : Stall ℓ) (e : {x // C.D x}) := C.exec.choose e.1

theorem present (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (lt : m < C.stop t) (slot : (tape t (wins ℓ t))[m]? = some c) (op : c.op.isSome)
    (real : w.Real ℓ) (due : q ∈ due w) (pay : Pays ℓ w n q t c.spot f) : ∃ e, C.eventName e = f.name t m := by
  obtain ⟨r,s,z,row,_,run⟩ := C.window.passed h a C.run C.admitted lt (C.limit t) slot op
  have does : (∃ x, (r.own[0]?).bind (·[f.issue]?) = some x) ∧
      (f = .own 0 0 ∨ ∃ i l y, f = .unit i l ∧ (r.unit[i]?).bind (·[l]?) = some y) := by
    rcases pay.record (c := c) h real due ⟨_,List.mem_of_getElem? slot,op,rfl⟩ run with
      ⟨_,_,_,rfl,hit⟩|⟨u,j,_,_,rfl,hit,post⟩
    · exact ⟨⟨_,hit⟩,.inl rfl⟩
    exact ⟨⟨_,hit⟩,.inr ⟨u,j,_,rfl,post⟩⟩
  obtain ⟨⟨x,hit⟩,rest⟩ := does
  have own : ownAt C.runs t m 0 f.issue = some x := by rw [ownAt,row]; exact hit
  obtain ⟨inj,all,named,_⟩ := C.exec.choose_spec
  obtain ⟨i,issuer⟩ := all (.own t m 0 f.issue) (by simp [Prog.evAt,own])
  have ev := Prog.ev_own named issuer own
  have done : C.D i := by
    rcases C.atStop t with ⟨b,u,y,wait,hb⟩|⟨yes,_⟩
    · exact wait.2.2 i (C.exec.upTo.order ev hb (.inl lt))
    exact yes i (by simp [Exec.thOf,ev])
  rcases rest with rfl|⟨u,j,y,rfl,unit⟩
  · exact ⟨⟨i,done⟩,issuer⟩
  obtain ⟨e,ne⟩ := all (.unit t m u j) (by rw [Prog.evAt,row,Option.bind_some,unit]; rfl)
  obtain ⟨i',b,at_,ni,_⟩ := Prog.unit_ev named ne row unit
  obtain rfl := inj (ni.trans issuer.symm)
  exact ⟨⟨e,C.hang.2.2.1 _ _ done (by rw [issueOf,at_])⟩,ne⟩

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.present
