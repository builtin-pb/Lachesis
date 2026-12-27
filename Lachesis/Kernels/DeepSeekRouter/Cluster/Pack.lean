import Kernels.DeepSeekRouter.Cluster.Trace

/-! # Attaching the machine's writes to the logical labels -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {d : Contribution} {s : Sheet} {z : Suffix} {allow : Record → Prop} {ys : Events}

theorem Trace.pack (c : Call g A B) (V : Values A.ℓ) (weight : Nat → Nat)
    (u v : Told) (j : Nat)
    (good : s.Good t A.ℓ allow) (scan : s.Exact t V)
    (facts : TileFacts t A.ℓ (upTo A.ℓ V.expert (tid t))
      (count A.ℓ V.expert (tid t)) ys)
    (active : slot t < 8*rows A.ℓ →
      d.high.bits = V.expert (slot t) ∧ d.low.bits = weight (slot t))
    (live : slot t < 8*rows A.ℓ → d.high.bits < 256 →
      d.ticket = V.ticket (slot t) ∧ z.offset.value = V.base (rank t) d.high.bits ∧
        TokenStore t A.ℓ (placed d z.offset) z.token) :
    ∃ R : Trace t V weight, R.u = u ∧ R.v = v ∧ R.d = d ∧ R.s = s ∧ R.z = z ∧
      R.j = j ∧ R.events = headEvents t A.ℓ u v d ++ s.events t A.ℓ d ++ ys ++
        z.events t A.ℓ d s j := by
  obtain ⟨zs,rfl,cover⟩ := facts
  rw [rounded_exact c] at cover
  exact ⟨⟨u,v,d,s,z,j,zs,allow,good,scan,cover,active,live⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lachesis.Router.Cluster
