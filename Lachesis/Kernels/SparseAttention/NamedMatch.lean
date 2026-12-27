import Kernels.SparseAttention.NamedCover
import Kernels.SparseAttention.SoftBarrier

/-! # Matching equal turns of the same named barrier -/

namespace Lachesis.SparseAttention.Named
open Front Exec

variable {k : KLaunch} {d : KDecoded} {s t : Thread k} {H : History k d}
  {i j c : Nat} {b : Bar} {a q : H.E} {y : Ev Loc}

theorem arrives (ha : H.X.ev a = .own s (s,i) 2 y) (hl : H.X.In a (.bar c b.id)) :
    (plan H c b).arr () (turn (H.runs s) c b i) (seat s b) a := by
  obtain ⟨t,j,u,v,m,h|h⟩ := covered H c b a hl (by simp [IsInit,ha])
  · have eq := ha.symm.trans h
    simp only [Event.own.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,⟨_,rfl⟩,_⟩ := eq
    exact ⟨_,_,u,v,m,rfl,rfl,h⟩
  · cases ha.symm.trans h

theorem waits (hq : H.X.ev q = .own t (t,j) 3 y) (hl : H.X.In q (.bar c b.id)) :
    (plan H c b).wait () (turn (H.runs t) c b j+1) q := by
  obtain ⟨s,i,u,v,m,h|h⟩ := covered H c b q hl (by simp [IsInit,hq])
  · cases hq.symm.trans h
  · have eq := hq.symm.trans h
    simp only [Event.own.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,⟨_,rfl⟩,_⟩ := eq
    exact ⟨_,_,u,v,m,rfl,h⟩

theorem matched (hc : s.1 = t.1)
    (eq : turn (H.runs s) s.1 b i = turn (H.runs t) s.1 b j) :
    Soft.Matched H.X s t i j b := by
  intro a q u p v ha hq
  rw [← hc] at hq
  have A := arrives (H := H) (b := b) (c := s.1) ha (by simp [In,fp,ha,Ev.fp])
  have Q := waits (H := H) (b := b) (c := s.1) hq (by simp [In,fp,hq,Ev.fp])
  have R := rules (covered H s.1 b)
  rw [← eq] at Q
  obtain ⟨e,he,_,seen⟩ := ((R.good H.ok q).wait Q).reached _
    (Nat.lt_succ_self _) _ (R.bounds A)
  obtain rfl := R.unique A he
  exact (seen (.of_cta ha hq (by
    rw [H.graph.own_cta ha,H.graph.own_cta hq]
    exact congrArg Fin.val hc) rfl rfl)).2

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.matched
