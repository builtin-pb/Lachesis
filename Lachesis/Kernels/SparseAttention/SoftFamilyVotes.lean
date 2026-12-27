import Kernels.SparseAttention.SoftFamily

/-! # The 32 offers underlying each vote, indexed by head -/

namespace Lachesis.SparseAttention.Soft.Family
open Front
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
  {c : Fin k.nctas} {r I j b h g : Nat}

variable (F : Family k runs c r I)

private theorem view (hb : b < 2) (hg : g < 2) (hh : h < 32) :
    (F.lane b (32*g+h)).Valid (F.thread b (32*g+h)) (runs (F.thread b (32*g+h))) r I
      (F.clock (2*b+g)) := by
  have v := F.valid b hb (32*g+h) (by omega)
  rwa [show (32*g+h)/32 = g by omega] at v

private theorem same (hb : b < 2) (hg : g < 2) (hh : h < 32) (l : Fin 32) :
    (F.thread b (32*g+l.val)).1 = (F.thread b (32*g+h)).1 ∧
    wp (F.thread b (32*g+l.val)) = wp (F.thread b (32*g+h)) ∧
    ln (F.thread b (32*g+l.val)) = l.val := by
  refine ⟨(F.block b hb _ (by omega)).trans (F.block b hb _ (by omega)).symm,?_,?_⟩
  · rw [F.warp hb (by omega),F.warp hb (by omega)]
    omega
  · unfold ln
    rw [F.index b hb _ (by omega)]
    omega

theorem tile (hg : g < 2) (hj : j < tiles k r) (hb : b < 2) (hh : h < 32) :
    (F.part g j b h).Facts k
      (if j = 0 then negInf else (F.part g (j-1) b h).lane.top)
      (if j = 0 then 0 else (F.part g (j-1) b h).lane.total)
      (if j = 0 then 0xf149f2ca else (F.part g (j-1) b h).lane.center) := by
  have facts := ((F.view hb hg hh).steps j hj).facts
  by_cases zero : j = 0
  · rw [ite_eq_left zero] at facts
    rw [ite_eq_left zero,ite_eq_left zero,ite_eq_left zero]
    exact facts
  rw [ite_eq_right zero] at facts
  rw [ite_eq_right zero,ite_eq_right zero,ite_eq_right zero]
  exact facts

theorem finish (hg : g < 2) (hb : b < 2) (hh : h < 32) :
    ∃ t : Thread k, wp t/2 = b ∧
      (F.last g b h).Facts t (F.part g (tiles k r-1) b h).lane :=
  ⟨F.thread b (32*g+h),by rw [F.warp hb (by omega)]; omega,(F.view hb hg hh).facts⟩

theorem move (met : (k.prog d).Met runs) (hg : g < 2) (hj : j < tiles k r) (hb : b < 2)
    (hh : h < 32) :
    ∃ v : Offers, (F.part g j b h).moves = (voteOf .any v != 0) ∧ ∀ l : Fin 32,
      v l = some ⟨526,(cmp ⟨false,false,true,false⟩
        (F.part g j b l.val).lane.change 0x40c00000).toNat⟩ := by
  have x := F.view hb hg hh
  have a := x.steps j hj
  refine a.sites.vote.ballot (args := fun l => cmp ⟨false,false,true,false⟩
    (F.part g j b l).lane.change 0x40c00000) a.body.here met ?_
  intro l
  have y := F.view hb hg l.isLt
  have z := y.steps j hj
  obtain ⟨cta,warp,lane⟩ := F.same hb hg hh l
  have eq := ((y.sync x met cta warp).1 j hj).1
  obtain ⟨p,ins,ev,_⟩ := z.sites.vote.offer (runs := runs) z.body.here
  rw [cta,warp,eq] at ev
  exact ⟨_,p,ins,ev,Fin.ext lane⟩

theorem live (met : (k.prog d).Met runs) (hg : g < 2) (hb : b < 2) (hh : h < 32) :
    ∃ v : Offers, (F.last g b h).live = (voteOf .any v != 0) ∧ ∀ l : Fin 32,
      v l = some ⟨1201,(cmp ⟨true,false,true,true⟩ (F.last g b l.val).den 0).toNat⟩ := by
  have x := F.view hb hg hh
  refine x.endSites.vote.ballot (args := fun l => cmp ⟨true,false,true,true⟩
    (F.last g b l).den 0) x.stats.here met ?_
  intro l
  have y := F.view hb hg l.isLt
  obtain ⟨cta,warp,lane⟩ := F.same hb hg hh l
  have eq := (y.sync x met cta warp).2.1
  obtain ⟨p,ins,ev,_⟩ := y.endSites.vote.offer (runs := runs) y.stats.here
  rw [cta,warp,eq] at ev
  exact ⟨_,p,ins,ev,Fin.ext lane⟩

end Lachesis.SparseAttention.Soft.Family
#print axioms Lachesis.SparseAttention.Soft.Family.move
#print axioms Lachesis.SparseAttention.Soft.Family.live
