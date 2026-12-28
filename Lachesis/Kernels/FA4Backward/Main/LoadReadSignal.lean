import Kernels.FA4Backward.Main.LoadReadShared
import Kernels.FA4Backward.Ring.Shared

/-! # Publication at the complete-transaction barrier

The signal's performing CTA is the barrier's home, including for
a copy whose issuer belongs to the odd CTA. At that CTA either a
CTA-scope wait (statistics) or a cluster-scope wait (TMA tiles)
can synchronize with the actual completion, including when the
arm supplied the last update. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {o s q : H.E} {p n c k : Nat} {dt : Int}
    {sc : Scope} {v z : Val} {odd : Bool}

theorem signal_strength (h : Active D t) (home : c = block t)
    (own : H.X.ev o = .own u (u,n) 0 (.issue .bulkMb))
    (sig : H.X.ev s = .unit o (.signal (sharedBytes c p 8) (.mb 0 dt) v))
    (wait : H.X.ev q = .own t (t,k) 1 (.acc ⟨sharedBytes c p 8,
      .read (.strong .acquire sc) (.wait (.parity odd)) z⟩)) :
    H.X.MorallyStrong s q := by
  classical
  have place : H.X.ctaOf s = (1,c) := by
    refine (shared_unit D own sig ?_ ?_).1
    · intro l hl
      obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
      exact ⟨p+i,rfl⟩
    exact List.ne_nil_of_mem (List.mem_of_getElem? (sharedBytes_get (c:=c) (p:=p)
      (show 0 < 8 by decide)))
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  refine MorallyStrong.of_strong ?_ ?_ ?_ ?_ ?_ ?_
  · simp [strong,scope?,acc?,sig,Access.signal,Op.scope?]
  · simp [strong,scope?,acc?,wait,Op.scope?]
  · rw [place,ctaOf_own wait,ct]
    exact Prod.ext h.launch.symm home
  · rw [Ring.Plan.Protocol.object_proxy (a:=s) ((obj_unit sig).trans rfl),proxy_own wait]
  · exact (fp_unit sig).trans (fp_own wait).symm
  exact (Exec.address_unit sig).trans (Exec.address_own wait).symm

variable {W : Type} {P : Ring.Plan W H.E} {mode : W → Nat → Ring.Mode}
    {w : W} {m j b : Nat}

theorem completion (h : Active D t) (home : c = block t)
    (own : H.X.ev o = .own u (u,n) 0 (.issue .bulkMb))
    (sig : H.X.ev s = .unit o (.signal (sharedBytes c p 8) (.mb 0 dt) v))
    (wait : H.X.ev q = .own t (t,k) 1 (.acc ⟨sharedBytes c p 8,
      .read (.strong .acquire sc) (.wait (.parity odd)) z⟩))
    (proto : P.Protocol mode H.X) (pay : P.arr w j b s)
    (ask : P.wait w m q) (prior : j < m) :
    H.X.Obs s q ∧ H.X.MorallyStrong s q ∧ H.X.Sync s q := by
  obtain ⟨e,he,_,heard⟩ := ((proto.good H.ok q).wait ask).reached j prior b (proto.bounds pay)
  have eq := proto.unique he pay
  subst e
  have ms := signal_strength h home own sig wait
  exact ⟨(heard ms).1,ms,(heard ms).2 (by simp [rel,acc?,sig,Access.signal,Op.rel])
    (by simp [acq,acc?,wait,Op.acq])⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.completion
