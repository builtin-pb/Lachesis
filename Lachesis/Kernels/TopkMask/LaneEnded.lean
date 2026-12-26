import Kernels.TopkMask.LaneHalt
import Kernels.TopkMask.Terminal

/-! # An exited thread cannot still be waiting

Cancellation is absent. A recorded exit therefore ends the thread
and is the only event of its instruction. Any pending wait of the
same thread would have to precede that completed exit.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {t : S.Thread}

variable (H : History S) (hi : S.prog.Runs H.runs) (hx : S.prog.Executes H.runs X)

include hi hx in
theorem exit_of_ended (h : X.Ended D t) :
    ∃ e, D e ∧ ∃ r k, X.ev e = .own t r k .exit := by
  obtain ⟨e,de,ex|⟨_,_,_,_,he,_⟩⟩ := h
  · exact ⟨e,de,ex⟩
  · exact (hx.noCancel (no_cancel H.accepts) hi.1 _ _ _ _ he).elim

include hi hx in
theorem pending (hang : X.HangAt D R) {b : E} (hw : X.WaitsAt D b)
    (ht : X.thOf b = some t) : ¬X.Ended D t := by
  intro done
  obtain ⟨e,de,q,l,he⟩ := exit_of_ended H hi hx done
  obtain ⟨u,r,k,x,hb⟩ := blocks_thread hw.2.1
  have eq : u = t := by simpa [thOf,hb] using ht
  subst u
  obtain ⟨_,_,_,hn,ro,_⟩ := hx.upTo
  obtain ⟨i,j,rfl,_,ho⟩ := Prog.own_name hn he
  obtain ⟨n,m,rfl,_,ho'⟩ := Prog.own_name hn hb
  obtain ⟨len,hr⟩ := H.exit_position ho
  obtain ⟨r',hr',hh'⟩ := Option.bind_eq_some_iff.mp ho'
  have hn := (List.getElem?_eq_some_iff.mp hr').1
  rcases Nat.lt_or_ge n i with lt|ge
  · exact hw.1 (hang.before (fun _ _ _ => hx.upTo.po_trans) _ _ de (Prog.po_own ro hb he (.inl lt)))
  have eq : n = i := by omega
  subst n
  obtain rfl := Option.some.inj (hr'.symm.trans hr)
  have block := hw.2.1
  cases k <;> cases m <;> simp at hh'
  subst x
  simp [blocks,acc?,hb] at block

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.pending
