import Kernels.FA4Backward.Main.HandleTailScan

/-! # Closing the disputed-answer induction

A disagreement before the deallocation would already require a
disagreement at a smaller slot of the same physical warp. This does
not require every lane to have issued a record at the current slot,
or the thread's execution to have reached the end of the program. -/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {r : Record} {g : List Act} {i n m : Nat}

private theorem all_forms (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (seq : ∀ v : S.Thread, Active D v → warp v = 12 →
      ∃ g, f v = front D v ++ .handle :: g ∧ Act.handle ∉ g) :
    Slots.Form H t m (Aligned f) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v i r o ins hr pe hm
    rw [shuffle_slot] at hm
    obtain ⟨hv,bc,bw⟩ := Slots.loc hr hm
    have hv' : Active D v := ⟨hv.trans h.launch⟩
    have eq (k : Nat) : (S.prog.env v).meet full k = (S.prog.env t).meet full k := by
      rw [shuffle_slot,shuffle_slot,hv,bc,bw]
    rw [← shuffle_slot,← eq] at hm
    rcases frontOffer P ok hv' hr pe hm with known | ⟨j,lt,c,hc⟩
    · exact known
    obtain ⟨g,program,absent⟩ := seq v hv' c.issuer
    rcases later P ok hv' program absent lt c hc hr pe with seen|⟨l,sm,q,k,a,b,atQ,met,bad⟩
    · exact seen.aligned hm
    apply False.elim
    apply bad
    unfold Slots.Form
    rw [eq]
    apply ih k
    rw [shuffle_slot] at met hm
    exact Slots.order atQ met hr hm sm

theorem found (P : Paths D f finish) (ok : H.Sound) (h : Active D t)
    (seq : ∀ v : S.Thread, Active D v → warp v = 12 →
      ∃ g, f v = front D v ++ .handle :: g ∧ Act.handle ∉ g)
    (program : f t = front D t ++ .handle :: g) (absent : Act.handle ∉ g)
    (lt : n < i) (c : Cut D H t n) (hc : H.Covered t n)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) : Found f t g r := by
  rcases later P ok h program absent lt c hc hr pe with done|⟨_,_,_,_,_,_,_,_,bad⟩
  · exact done
  exact (bad (all_forms P ok h seq)).elim

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.found
