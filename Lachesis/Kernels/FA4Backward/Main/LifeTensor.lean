import Kernels.FA4Backward.Main.LifeMatrix
import Kernels.FA4Backward.Main.LifeCross

/-! # A paired allocation lives through the far grant -/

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
theorem tensor_lifetime (gnt : Tensor.GrantCells D H pos c e) :
    H.X.InLifetime (1,c) e := by
  obtain ⟨b,hb,ct,prior⟩ := grant_opened emb rounds gnt
  refine ⟨⟨_,hb,ct,.inr prior⟩,?_⟩
  obtain ⟨t,h,hw,_,ct,_,_,ev⟩ := gnt
  have alloc : H.X.allocator e := by simp [allocator,tcgen05,acc?,ev]
  by_cases eq : block t = c
  · obtain ⟨y,n,hy,after⟩ := leaves emb all hc h
    exact ⟨_,⟨_,_,_,hy⟩,(cta h hy).trans (by rw [eq]),
      .inl (BaseCause.of_allocator (H.po ev hy (.inl (after ev nofun))) alloc)⟩
  obtain ⟨a,x,y,ha,_,path,exit,whereY⟩ := cross emb all hc prot h hw
  rw [show Issuer.other t = c by unfold Issuer.other Issuer.rank; omega] at whereY
  have lt : Forward.atTake D t < Forward.atStop D t+5 := by unfold Forward.atStop; omega
  exact ⟨y,exit,whereY,.inl ((BaseCause.of_allocator
    (H.po ev ha (.inl ((emb t h).mono lt))) alloc).path path)⟩

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.tensor_lifetime
