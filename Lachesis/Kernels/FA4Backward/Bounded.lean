import Kernels.FA4Backward.Main.Uniform
import Kernels.FA4Backward.Pre.Run
import Kernels.FA4Backward.Post.Program

/-! # Bounded execution and no failed lines across the whole stream

Choose fuel for each path before quantifying over event histories.
The finite maximum depends only on the invocation. A run may stop
before any particular launch or during an iteration. -/

namespace Lachesis.Backward
open Front Setup Script

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}

namespace Main

theorem prefix_run (all : S.prog.Executes H.runs H.X) (h : Active D t) :
    ∃ n z, (schedule (actions D) (finish D) t).Traced t (H.runs t) (actions D t) n z := by
  obtain ⟨n,sim⟩ := (paths D).run h
  exact ⟨n,(uniform D (.inl all)).prefix D h.launch sim all⟩

theorem complete (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs) (h : Active D t) :
    (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t) := by
  obtain ⟨_,sim⟩ := (paths D).run h
  exact (uniform D (.inl all)).complete D h.launch sim all hc

theorem departed (ok : H.Sound) (h : Active D t) {e : H.E} {rr k}
    (he : H.X.ev e = .own t rr k .exit) :
    (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t) := by
  obtain ⟨_,sim⟩ := (paths D).run h
  exact (uniform D ok).exit D h.launch sim he

end Main

theorem Setup.post_job (D : Setup S) (t : S.Thread)
    (hp : t.1.val ≠ 0) (hm : t.1.val ≠ 1) : ∃ x, t.1.val = Post.launchId x := by
  have h := D.jobs t
  rcases show t.1.val = 2 ∨ t.1.val = 3 ∨ t.1.val = 4 by omega with h|h|h
  · exact ⟨.q,h⟩
  · exact ⟨.k,h⟩
  · exact ⟨.v,h⟩

namespace History

theorem bound (D : Setup S) (t : S.Thread) :
    ∃ n, ∀ H : History S, S.prog.Executes H.runs H.X →
      (H.runs t).length ≤ n ∧ ∀ r ∈ H.runs t, r.fails = false := by
  by_cases hp : t.1.val = 0
  · refine ⟨573,fun H all => ?_⟩
    obtain ⟨_,tr⟩ := Pre.prefix_run all (D:=D) (t:=t) ⟨hp⟩
    exact ⟨tr.bound.le,tr.clean⟩
  by_cases hm : t.1.val = 1
  · obtain ⟨n,sim⟩ := (Main.paths D).run (t:=t) ⟨hm⟩
    refine ⟨n,fun H all => ?_⟩
    obtain ⟨_,tr⟩ := (Main.uniform D (.inl all)).prefix D hm sim all
    exact ⟨tr.bound.le,tr.clean⟩
  obtain ⟨x,hx⟩ := D.post_job t hp hm
  refine ⟨Post.bound x,fun H all => ?_⟩
  obtain ⟨_,tr⟩ := Post.prefix_run all (D:=D) (t:=t) (x:=x) ⟨hx⟩
  exact ⟨tr.bound.le,tr.clean⟩

theorem bounded (D : Setup S) :
    ∃ n, ∀ H : History S, S.prog.Executes H.runs H.X →
      (∀ t, (H.runs t).length ≤ n) ∧ ¬H.X.Failed ∧ ¬H.X.RetryCancel := by
  choose b hb using bound D
  refine ⟨Finset.univ.sup b,?_⟩
  intro H all
  refine ⟨fun t => (hb t H all).1.trans (Finset.le_sup (f:=b) (Finset.mem_univ t)),?_,?_⟩
  · intro h
    obtain ⟨t,r,hr,fail⟩ := all.failed_iff.mp h
    exact Bool.false_ne_true (((hb t H all).2 r hr).symm.trans (StepOut.fails_iff.mpr fail))
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩
    exact no_request D H e

end History
end Lachesis.Backward
#print axioms Lachesis.Backward.History.bounded
