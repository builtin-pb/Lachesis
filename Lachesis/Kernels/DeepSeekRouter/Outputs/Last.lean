import Kernels.DeepSeekRouter.Outputs.Scope
import Kernels.DeepSeekRouter.Cluster.Completed

/-! # A completed cluster leaves each written cell in its final state

The weight also has a producer write. The grid edge puts that write
before the cluster's in coherence. No other cluster event can compete,
by identity of the element within the unique writer's store.
-/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {V : Values A.ℓ} {weight : Nat → Nat} (D : Watch H)

include D in
theorem stores_final (ticket : Tickets A.ℓ V.expert V.ticket)
    (full : S.prog.Executes H.runs H.X)
    (seen : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Seen H t R.events) :
    StoresFinal H := by
  intro t ht i l x j n v rec width bound
  have size : n*j+n ≤ x.bytes g A.ℓ := by
    rw [← Nat.mul_succ,width]
    exact Nat.mul_le_mul_left _ bound
  obtain ⟨e,ev⟩ := full.own_event rec
  have wr : H.X.Writes e := by simp [Writes,acc?,ev,Op.writes]
  have fp := H.array_fp size ev
  refine ⟨size,e,wr,fp,by rw [wv,acc?,ev];rfl,?_⟩
  rintro f wf ⟨p,hf,he⟩ ne
  by_cases init : H.X.IsInit f
  · exact H.ok.wf.co_init _ _ init wr ⟨_,hf,he⟩ ne
  have space : H.X.space p = .global := by
    rw [In,fp] at he
    exact Producer.global_of_mem H he
  obtain ⟨u,m,k,a,atF,no,_⟩ := H.payload init (.inr wf) hf (.inl (by rw [space];decide))
  by_cases hu : u.1.val = 0
  · exact H.ok.co_of_cause wf wr ⟨_,hf,he⟩ ne (D.cross hu ht atF ev rfl he space)
  have limit := (H.coords u).1
  have second : u.1.val = 1 := by omega
  obtain ⟨rfl,ls,sem,w,rfl⟩ := D.global_write second atF no wf hf space
  exact (ne (writes_eq H V weight ticket seen second ht atF ev ⟨_,hf,space⟩ ⟨_,hf,he⟩)).elim

end Lachesis.Router.Cluster.Watch
