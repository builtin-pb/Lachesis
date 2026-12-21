import Proofs.FA4Clc.Stats.Sites
import Proofs.FA4Clc.Stats.Touch
import Proofs.FA4.Stats.Order

/-!
# Ordering the statistic at each row

The named barrier orders every earlier store before this load.
A later store requires the return of the row from this load.
The same producer lane owns a given row across the entire stream.
-/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow
open FA4 (Thread Profile prior_reached)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem Execution.synchronized (H : Execution w f tape G) (hd : decodeKernelText text = .ok d) :
    (cells w).Synchronized d f G where
  threads := H.input.matrix.threads
  events := H.input.matrix.events
  admitted := H.input.matrix.admitted
  prior := H.prior
  record := H.record hd
  publish {t t' b b' e} h u hc hr hm := by
    obtain ⟨p,hp,hs⟩ := (show b'.Uses t' true from u).send f
    obtain ⟨q,hq,hw⟩ := (show b.Uses t false from h.uses).receive f
    change b'.row = b.row at hr
    rw [hr] at hs
    have reached := prior_reached (H.input.site hw).1 h.point.reached hq
    obtain ⟨-,x,y,h1,h2,-,ho,hy,ha,hc'⟩ :=
      H.input.flow.hand hw rfl reached hc hs rfl (Nat.lt_succ_of_le hm)
    have hb := Exec.Obs.path H.input.matrix.admitted ho hy
    exact ⟨p,q,hp,hq,x,y,2,3,h1,h2,hb,ha,hc'⟩
  retire {t t' b b' e x} h h' hc hr hm := by
    obtain ⟨p,hp,ha⟩ := (show b.Uses t false from h.uses).retire f
    obtain ⟨q,hq,hw⟩ := (show b'.Uses t' true from h'.uses).reuse f
    change b.row = b'.row at hr
    rw [hr] at ha
    have reached := prior_reached (H.input.site hw).1 h'.point.reached hq
    obtain ⟨-,a,y,h1,h2,-,ho,hy,ha',hc'⟩ := H.input.flow.hand hw rfl reached hc ha rfl hm
    have hb := Exec.Obs.path H.input.matrix.admitted ho hy
    exact ⟨p,q,hp,hq,a,y,0,1,h1,h2,hb,ha',hc'⟩

end Lachesis.FA4Clc.Proof.Stats
