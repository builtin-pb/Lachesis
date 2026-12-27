import Kernels.DeepSeekRouter.Cluster.Shows
import Kernels.DeepSeekRouter.Final
import Kernels.DeepSeekRouter.Threads

/-! # Moving from issued records to final words -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched}
    {t : S.Thread} {V : Values A.ℓ} {weight : Nat → Nat} {H : History g S A B}

/-- Every store by the second launch is the last write of its bytes. -/
def StoresFinal (H : History g S A B) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → ∀ i l x j n v,
    ownAt H.runs t i 0 l = some (.acc ⟨arrayBytes (S := S) A.ℓ t x (n*j) n,.write .weak v⟩) →
    n = x.width g → j < x.length A.ℓ → H.Stored x (n*j) n v

/-- Every record of this continuation was actually issued. -/
def Complete (H : History g S A B) (R : Trace t V weight) : Prop :=
  ∀ {i r}, (i,r) ∈ R.events → (H.runs t)[i]? = some r

theorem Trace.Origin.final {R : Trace t V weight} {i l p v : Nat} {x : Arr}
    (src : R.Origin i l x p v) (ht : t.1.val = 1)
    (issued : Complete H R) (last : StoresFinal H)
    (small : v < 256^(x.width g)) :
    Final A.ℓ H.X x p v := by
  obtain ⟨_,_,bound⟩ := src.bounds H ht
  obtain ⟨r,h,hit⟩ := src.shows H ht
  have size : x.width g = (if x = .weight then 2 else 4) := by cases src <;> rfl
  have stored := last t ht i l x p (x.width g) v
    (by rw [ownAt,issued h]; exact hit) rfl (bound.trans_le (written_le A.ℓ V x))
  exact stored.final size small

theorem winner (H : History g S A B) :
    ∃ t : S.Thread, t.1.val = 1 ∧ lastWarp t ∧ chosen t := by
  obtain ⟨u,⟨hu,cr,ct⟩,_⟩ := H.thread (show 1 < 2 by decide) (c := 0) (by change 0 < 8; decide)
    (n := 224) (by decide)
  obtain ⟨t,⟨eq,rankEq,warpEq,lane⟩,_⟩ := H.same_warp u (leader u)
  have ht := eq.trans hu
  refine ⟨t,ht,⟨rankEq.trans cr,by unfold warp tid; rw [warpEq,ct]⟩,?_⟩
  have same : leader t = leader u := by
    change rank t = rank u at rankEq
    change tid t/32 = tid u/32 at warpEq
    unfold leader
    rw [second H ht,second H hu,rankEq,warpEq]
  rw [chosen,same]
  exact lane.symm

theorem owner (H : History g S A B) {e : Nat} (he : e < 256) (j : Nat) :
    ∃ t : S.Thread, t.1.val = 1 ∧ tid t = e ∧ j%8 = rank t := by
  obtain ⟨t,⟨ht,hr,hu⟩,_⟩ := H.thread (show 1 < 2 by decide) (c := j%8) (by simp; omega) he
  exact ⟨t,ht,hu,hr.symm⟩

end Lachesis.Router.Cluster
