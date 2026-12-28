import Kernels.FA4Backward.Main.LifeLoad
import Kernels.FA4Backward.Main.LifePulse

/-! # Each remote mbarrier access has a live destination -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include emb rounds all hc prot in
theorem port (hp : p ∈ Init.offsets) (hl : l ∈ sharedBytes c p 8)
    (remote : H.X.Remote e l) : H.X.InLifetime (H.X.home l) e := by
  have used := Port.touch emb hp hl remote.not_init remote.2.1
  have away := remote.2.2.2
  obtain ⟨r,_,rfl⟩ := mem_sharedBytes.mp hl
  rw [home_shared] at away ⊢
  rcases used with ⟨t,h,ct,_,_,_,_,ev⟩|⟨t,j,row⟩
  · exact (away ((origin h ⟨_,_,_,ev,.inl rfl⟩).trans (by rw [ct]))).elim
  obtain ⟨o,b,x,ev,src,lt,_⟩ := row.root
  have atI : AtIssue H t (pos t j) e := ⟨_,_,_,ev,src⟩
  obtain ⟨a,ha,ct,before⟩ := opened emb rounds row.active row.owner atI lt
  refine ⟨⟨_,ha,ct,.inr before⟩,?_⟩
  have diff : block t ≠ c := fun eq => away ((origin row.active atI).trans (by rw [eq]))
  obtain ⟨i,k,pay⟩ := row.update (row.foreign diff)
  rcases pay with pay|pay|pay
  · exact input emb all hc prot pay
  · exact internal emb all hc prot pay
  obtain ⟨_,_,bad⟩ := pay.words
  cases bad

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.port
