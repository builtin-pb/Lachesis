import Kernels.SpeculativeTree.FineEffects
import Kernels.SpeculativeTree.Observed

/-! # The full prefix of a final thread

At the end of its actual run, a stopped state forces an explicit exit.
The phase construction preserves the existence of a stopped endpoint,
so this conclusion needs no uniqueness of the floating point replies. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E}
  (P : Plans H) (ht : t.1.val%3 = 2)
  (eq : (P.atThread t ht).lane.cut = (H.runs t).length)

include eq

theorem length : (H.runs t).length ≤ 2^23 := by
  rw [←eq]
  exact (P.atThread t ht).lane.before.trans (Trace.bound (P.atThread t ht).fit)

theorem no_fail {q k} (he : H.X.ev e = .own t q k .fail) : False := by
  let Q := P.atThread t ht
  obtain ⟨i,j,rfl,hj⟩ := H.own he
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hj
  have cut : i < Q.lane.cut := by rw [eq]; exact (List.getElem?_eq_some_iff.mp hr).1
  obtain rfl : r = Q.lane.recd i := Option.some.inj (hr.symm.trans (Q.lane.agree i cut))
  rcases (Q.walk.path.at_step (Nat.zero_le _) (cut.trans_le Q.lane.before)).2 with silent|mem
  · rw [silent] at h; cases k <;> cases h
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  exact Bool.false_ne_true ((Trace.clean Q.fit ((H.thread_lt t).2.2 ht).2 mem).symm.trans
    (StepOut.fails_iff.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩))

theorem exits (present : H.Present t) {z : Flow.State}
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  let Q := P.atThread t ht
  obtain ⟨w,suffix,last⟩ := Q.lane.stops ⟨z,run.issues,stop⟩
  rw [show (H.runs t).drop Q.lane.cut = [] by rw [eq,List.drop_length]] at suffix
  obtain rfl : w = Q.lane.state Q.lane.cut := suffix
  have end' : Q.lane.cut = (Q.d.plan (calls (t.1.val/3)) t).count := by
    apply Q.lane.before.eq_or_lt.resolve_right
    intro live
    obtain ⟨here,silent|mem⟩ := Q.walk.path.at_step (Nat.zero_le _) live
    · have err := (Q.lane.next Q.lane.cut here).resolve_left (last _ _)
      exact Bool.false_ne_true ((by rw [silent];rfl : (Q.lane.recd Q.lane.cut).fails = false).symm.trans err.fail)
    · have err := (Q.lane.next Q.lane.cut here).resolve_left (last _ _)
      exact Bool.false_ne_true ((Trace.clean Q.fit ((H.thread_lt t).2.2 ht).2 mem).symm.trans err.fail)
  obtain ⟨i,mem⟩ := Q.d.exit (calls (t.1.val/3)) t
  obtain ⟨_,lt,h⟩ := Q.walk.path.record mem
  obtain ⟨e,he⟩ := present (i:=i) (k:=0) (j:=0) (x:=.exit)
    (by rw [ownAt,Q.lane.agree i (lt.trans_eq end'.symm),h]; rfl)
  exact ⟨_,_,e,he⟩

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.no_fail
#print axioms Lachesis.SpeculativeTree.Fine.exits
#print axioms Lachesis.SpeculativeTree.Fine.length
