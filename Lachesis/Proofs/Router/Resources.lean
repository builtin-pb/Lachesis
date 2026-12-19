import Proofs.Router.Barrier
import Proofs.Kit.Warp.Protect

/-!
# Safety of the CTA barrier word

The rendezvous words use `Warp.protect_meet`. On the CTA word, the count
in every nonempty state matches the count of this barrier. Consequently
every update is defined even in an execution in which some lanes stop.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

theorem protect_bar (hc : barrierCheck d) (hb : ℓ.block = (256,1,1))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted) (c : Fin ℓ.nctas) :
    G.Protected (.bar c 0) ((ℓ.prog d).Complete runs) := by
  have hw := bar_word hc hb hr he c
  have reads {e : E} (hi : ¬G.IsInit e) (hl : G.In e (.bar c 0)) : G.Reads e ∧ G.obj e := by
    obtain ⟨_,_,⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩⟩ := hw.acc e hl hi <;>
      simp [Exec.Reads,Exec.obj,Exec.acc?,h,Op.reads,Op.obj,Upd.obj,Cond.obj]
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => reads hi hl)
    (fun _ _ hi hj hl hm => hw.atomic hl hm hi hj) ?_ ?_
  · intro e hi hl op hop
    obtain ⟨s,hs,hc⟩ := hw.rv_bar ha (reads hi hl).1 hl
    obtain ⟨_,_,⟨_,_,_,h⟩ | ⟨_,_,_,_,h⟩⟩ := hw.acc e hl hi <;>
      simp only [Exec.acc?,h,Option.mem_def,Option.some.injEq,Op.mapR] at hop <;>
      subst hop <;> simp [Exec.rv,h,Op.rv?,Exec.acc?] at hs <;> subst hs
    · rcases hc with hc | hc <;> simp [Op.defined,Upd.eval,BarState.arrive,hc]
    · simp [Op.defined,Cond.eval]
  · intro _ e h _ hl _
    obtain ⟨_,hv,_⟩ := hw.wv_bar ha h hl
    rw [hv]
    rfl

#print axioms protect_bar

end Lachesis.Router
