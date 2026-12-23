import Proofs.Snapshot.Shared.Project.Gather

/-! # A restricted initialization fence released by a cluster arrival -/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p m i j : Nat}

namespace Cluster
open Exec
variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {s : Fin ℓ.nctas × Fin ℓ.nthreads} {a b f seed : E} {v z : Val} {o : Wr}

theorem carried (he : (ℓ.prog d).ExecutesUpTo runs G) (same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1)
    (ea : G.ev a = .own s (s,i) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩))
    (eb : G.ev b = .own t (t,j) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog d).env t).cluSize)) z⟩))
    (seen : G.Obs a b)
    (init : G.IsMbarInit seed) (fence : G.ev f = .own s (s,p) 0 (.fence (.restricted .mbarInit)))
    (first : G.po seed f) (second : G.po f a) : G.BaseCause seed b := by
  have group : G.cluOf f = G.cluOf b := by
    have ⟨_,_,_,_,_,_,clu,_⟩ := he
    rw [cluOf,cluOf,he.own_cta fence,he.own_cta eb,clu]
    exact same
  have strong : G.MorallyStrong f b := by
    refine ⟨.inr ⟨?_,?_⟩,by rw [proxy,proxy,fence,eb],?_⟩
    · simp [ScopeIncludes,scope?,fence,group]
    · simp [ScopeIncludes,scope?,acc?,eb,Op.scope?,group]
    simp [IsMemOp,Exec.Reads,Writes,acc?,fence]
  have release : G.RelPattern f a := by
    refine ⟨by rw [rel,fence]; rfl,.inr ⟨?_,.inl ⟨second,.inl ?_⟩⟩⟩
    · rw [Exec.strong,scope?,acc?,ea]; rfl
    simp [Writes,acc?,fence]
  have acquire : G.AcqPattern b b :=
    ⟨Exec.heads_own eb rfl (by simp [Op.query]),by simp [acq,acc?,eb,Op.acq],.inl rfl⟩
  have ordinary : G.tcgen05 seed = false := by obtain ⟨_,_,_,_,_,hz⟩ := init; rw [tcgen05,hz]
  exact (CausalPo.ordinary first ordinary (by rw [tcgen05,fence])).base.reach.trans (.single (.inr (.inl
    ⟨⟨.inr ⟨a,b,release,seen,acquire⟩,strong,by rintro rfl; rw [fence] at eb; cases eb⟩,
      by rw [Restricts,fence]; exact ⟨init,first⟩,restricts_all (not_restrictedFence_acc eb) seed⟩)))

end Cluster
end Lachesis.Project
