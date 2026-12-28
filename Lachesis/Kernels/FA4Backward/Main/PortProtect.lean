import Kernels.FA4Backward.Main.PortDefined
import Proofs.Kit.ByLocation

/-! # Protection of the mbarrier array

An arbitrary prefix suffices for every property but the final exit
of a peer. That last step uses the destination's actual waits. -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec
open FA4Causal (sm sm_eq)

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {c d p q j : Nat} {e z : H.E} {l : Place}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem settled {w : Word} (prot : (plan D H pos).Protocol Word.mode H.X)
    (ha : (plan D H pos).Arr w e) : (H.X.wv e).owed = false := by
  obtain ⟨m,k,ar⟩ := ha
  obtain ⟨n,A,v⟩ := ((prot.good H.ok e).arr ar).history
  rw [v.value]
  cases Word.mode w n <;> rfl

theorem unused (hl : l ∈ sharedBytes c p 8) (ini : H.X.IsInit e)
    (hi : H.X.In e l) : (H.X.wv e).obj = false := by
  obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
  obtain ⟨l,v,ev⟩ := ini
  simp only [In,fp,ev,List.mem_singleton] at hi
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  change (((some 1).bind (S.launches[·]?)).elim Val.leftover
      (fun g => g.ℓ.init g.d (sm c (p+i)))).obj = false
  rw [Option.bind_some]
  cases S.launches[1]? <;> simp [Option.elim,sm_eq,KLaunch.init,Loc.init,Val.obj]

theorem protect {done : Prop}
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (prot : (plan D H pos).Protocol Word.mode H.X)
    (hp : p ∈ Init.offsets) (hl : l ∈ sharedBytes c p 8)
    (life : done → ∀ {e}, H.X.Remote e l → H.X.InLifetime (H.X.home l) e) :
    H.X.Protected l done := by
  have space : H.X.space l ≠ .local := by
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
    rw [Load.shared_space D]
    decide
  refine ⟨?_,?_,fun _ _ ni _ hi => defined emb rounds prot hp hl ni hi,?_,
    fun _ _ _ _ _ _ => space,life,?_⟩
  · intro a b ne _ _ ia ib ha hb _
    rcases touch emb hp hl ia ha with s|⟨_,_,r⟩ <;>
      rcases touch emb hp hl ib hb with v|⟨_,_,u⟩
    · exact (ne (s.eq v)).elim
    · obtain ⟨z,w,bc⟩ := visible emb rounds hp u
      exact .inr (.inl (s.eq w ▸ bc))
    · obtain ⟨z,w,bc⟩ := visible emb rounds hp r
      exact .inr (.inr (.inl (v.eq w ▸ bc)))
    exact .inl (.inr ⟨r.obj,u.obj,plan.aligned r.fp u.fp⟩)
  · intro a b reads ni plain atA _ _
    rcases touch emb hp hl ni atA with fresh|⟨_,_,r⟩
    · exact ((initial_facts fresh).2.2.1 reads).elim
    rw [r.obj] at plain
    contradiction
  · intro a b co _ prior wo ni atA atB
    rcases touch emb hp hl ni atB with fresh|⟨_,_,r⟩
    · by_cases ini : H.X.IsInit a
      · rw [unused hl ini atA] at prior
        contradiction
      rcases touch emb hp hl ini atA with first|⟨_,_,u⟩
      · obtain rfl := first.eq fresh
        exact H.ok.wf.co_irrefl _ co
      have word := plan.seeded emb rounds hp fresh
      exact H.ok.co_cycle co (prot.init_co word H.ok (u.update (H.ok.wf.co_wf _ _ co).1))
    exact wo.2 r.reads
  intro _ _ a writes ni atA _
  rcases touch emb hp hl ni atA with fresh|⟨_,_,r⟩
  · rw [fresh.value]
    cases Word.mode (.mb c p) 0 <;> rfl
  exact settled prot (show (plan D H pos).Arr (.mb c p) a from r.update writes)

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.protect
