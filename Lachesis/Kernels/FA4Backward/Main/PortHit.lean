import Kernels.FA4Backward.Main.PortView

/-! # Physical isolation of each eight-byte mbarrier -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec
open FA4Causal (sm sm_eq)

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {c d p q j : Nat} {e z : H.E} {l : Place}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem low (hp : p ∈ Init.offsets) : p%8 = 0 ∧ p + 8 ≤ 360 := by
  simp [Init.offsets] at hp
  omega

theorem overlap (hp : p ∈ Init.offsets) (hq : q ∈ Init.offsets)
    (hl : l ∈ sharedBytes c p 8) (hr : l ∈ sharedBytes d q 8) :
    c = d ∧ p = q := by
  obtain ⟨i,hi,rfl⟩ := mem_sharedBytes.mp hl
  obtain ⟨k,hk,eq⟩ := mem_sharedBytes.mp hr
  simp [sm_eq] at eq
  exact ⟨eq.1.symm,by have h1 := (low hp).1; have h2 := (low hq).1; omega⟩

theorem reserved (hp : p ∈ Init.offsets) (hl : l ∈ sharedBytes c p 8) :
    ¬clear 1024 l := by
  obtain ⟨i,hi,rfl⟩ := mem_sharedBytes.mp hl
  have h := (low hp).2
  have sep := Init.separated hp
  simp [clear,sm_eq]
  omega

theorem touch
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (hp : p ∈ Init.offsets) (hl : l ∈ sharedBytes c p 8) (ni : ¬H.X.IsInit e)
    (hi : H.X.In e l) :
    Init.Seeded D H pos c p e ∨
      ∃ t j, Receipt D H pos t j e c p (plan D H pos).arr (plan D H pos).wait := by
  have which : (H.X.ctaOf e).1 = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
    exact (Option.some.inj (History.private_tag ni hi
      (by rw [Load.shared_space D]; decide))).symm
  cases classify emb ni which with
  | ordinary _ all => exact (reserved hp hl (all _ hi)).elim
  | init hq _ fresh =>
    rw [In,fresh.fp] at hi
    obtain ⟨rfl,rfl⟩ := overlap hp hq hl hi
    exact .inl fresh
  | use hq _ hit =>
    rw [In,hit.fp] at hi
    obtain ⟨rfl,rfl⟩ := overlap hp hq hl hi
    exact .inr ⟨_,_,hit⟩

theorem address (ni : ¬H.X.IsInit e) (fp : H.X.fp e = sharedBytes c p 8) :
    H.X.address e = some 0 := by
  obtain ⟨xs,hx,addr⟩ := fp_raw ni
  have raw : xs.map (I).byte = xs := by
    apply Ids.Lone.map
    rw [← hx,fp]
    intro l hl
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
    exact Launches.lone (by simp [sm_eq])
  rw [addr,← raw,← hx,fp]
  change S.host.address (sharedBytes c p 8) = some 0
  rw [sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact Launches.address_own (by simp [sm_eq]) _

theorem initial_facts (fresh : Init.Seeded D H pos c p z) :
    ¬H.X.IsInit z ∧ H.X.Writes z ∧ ¬H.X.Reads z ∧ H.X.proxy z = .generic := by
  obtain ⟨_,_,_,_,b,_,_,ev⟩ := fresh
  exact ⟨not_init_own ev,by rw [Writes,ev,acc?,ev]; rfl,
    by simp [Reads,acc?,ev,Op.reads],by rw [proxy,ev]⟩

theorem visible
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hp : p ∈ Init.offsets)
    (r : Receipt D H pos t j e c p (plan D H pos).arr (plan D H pos).wait) :
    ∃ z, Init.Seeded D H pos c p z ∧ H.X.Cause z e := by
  obtain ⟨o,k,x,ev,issued,lt,fences⟩ := r.root
  obtain ⟨z,fresh,bc,all⟩ := Init.before emb (rounds t r.active 0) r.active r.owner hp ev lt fences
  refine ⟨z,fresh,?_⟩
  rcases issued with rfl|iss
  · obtain ⟨ni,_,nr,generic⟩ := initial_facts fresh
    have ne : z ≠ e := by rintro rfl; exact nr r.reads
    exact bc.cause ne generic (proxy_thread ev (.inl r.obj))
      ((address ni fresh.fp).trans (address (not_init_own ev) r.fp).symm)
  exact all e iss r.obj

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.visible
