import Kernels.SparseAttention.MmaProfileSites
import Kernels.SparseAttention.GeometryQK
import Kernels.SparseAttention.GeometryPV

/-! # The products of a visit, indexed by tile and strip
The first two score instructions use the single rotary buffer.
For those instructions the stage field of K has no effect at all. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I i j u : Nat}

private theorem rotary {c s : Nat} : Tree.qk c (if i < 2 then 0 else s) i .done =
    Tree.qk c s i .done := by
  split
  · rename_i hi
    have fp : keys c 0 i = keys c s i := by
      simp only [keys,rows16,List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
      refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
      have := List.mem_range.mp hz
      have big : ¬feature (x/64) (16*i+z) < 512 := by
        rw [feature,ite_eq_left (by omega : 16*i+z < 32)]
        omega
      simp only [kv,ite_eq_right big]
    have h : kWord 0 i = kWord s i := by simp [kWord,hi]
    simp only [Tree.qk,fp]
    exact congrArg (fun word =>
      Tree.ask { effect := fun _ w v r => r = (Layout.record ({ qk 0 i with b := word } : Lachesis.Mma)
        (Numerics.dot wsKey Numerics.blackwell) (rectangle c (qCol i) 128 8) (keys c s i)
        (Layout.dst c 400 128) w v) } (fun _ _ => Tree.done)) h
  · rfl

structure Events (X : Exec (ids (Thread k) Nat Nat Loc) E) {rs : List Rec} (w : Profile t rs r p I) where
  copies : Nat → Issue E
  scores : Nat → Nat → Issue E
  values : Nat → Nat → Nat → Issue E
  cpIndex : ∀ i < 18, (copies i).n = w.pos (copyAt i)
  cp : ∀ i < 18, Copied X t ((I+1)%3) i (copies i)
  qkIndex : ∀ j < tiles k r, ∀ i < 18, (scores j i).n = w.pos (qkAt j i)
  qk : ∀ j < tiles k r, ∀ i < 18,
    Issued X t (Layout.qk ((I+j)%3) i) (Numerics.dot wsKey Numerics.blackwell)
      (rectangle t.1 (qCol i) 128 8) (keys t.1 ((I+j)%3) i) (dst t.1 400 128) (scores j i)
  pvIndex : ∀ j < tiles k r, ∀ u < 2, ∀ i < 4, (values j u i).n = w.pos (pvAt (tiles k r) j u i)
  pv : ∀ j < tiles k r, ∀ u < 2, ∀ i < 4,
    Issued X t (Layout.pv ((I+j)%3) u i (j != 0 || i != 0)) (Numerics.dot wsKey Numerics.blackwell)
      (probs t.1 i) (vals t.1 ((I+j)%3) u i) (dst t.1 (128*u) 256) (values j u i)

theorem Profile.events (w : Profile t (runs t) r p I) (exe : (k.prog d).Executes runs X) :
    Nonempty (Events X w) := by
  obtain ⟨p0,_⟩ := cp_site exe (w.copy (i := 0) (by decide)) w.placed
  let _ : Nonempty (Issue E) := ⟨p0⟩
  choose! copies cpIndex _ _ cp using fun i hi => cp_site exe (w.copy (i := i) hi) w.placed
  choose! scores qkIndex _ _ qk using fun j hj i hi => qk_site exe
    (by have h := w.qk (j := j) (i := i) hj hi; rw [rotary] at h; exact h :
      Soft.Site w.items (qkAt j i) w.m (Tree.qk t.1 ((I+j)%3) i .done)) w.placed
  choose! values pvIndex _ _ pv using fun j hj u hu i hi =>
    pv_site exe (w.pv (j := j) (u := u) (i := i) hj hu hi) w.placed
  exact ⟨copies,scores,values,cpIndex,cp,qkIndex,qk,pvIndex,pv⟩

namespace Events
variable {rs : List Rec} {w : Profile t rs r p I} (h : Events X w)

theorem beforeScore (hj : j < tiles k r) (hi : i < 18) :
    (h.copies i).n < (h.scores j i).n := by
  rw [h.cpIndex i hi,h.qkIndex j hj i hi]
  apply w.placed.mono
  unfold copyAt qkAt halfAt scoreAt
  split_ifs <;> omega

theorem scoreOrder (hj : j < tiles k r) (hi : i < 18) (nz : i ≠ 0) :
    (h.scores j (i-1)).n < (h.scores j i).n := by
  rw [h.qkIndex _ hj _ (by omega),h.qkIndex j hj i hi]
  apply w.placed.mono
  unfold qkAt halfAt
  split_ifs <;> omega

theorem valueOrder (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) (nz : i ≠ 0) :
    (h.values j u (i-1)).n < (h.values j u i).n := by
  rw [h.pvIndex _ hj _ hu _ (by omega),h.pvIndex _ hj _ hu _ hi]
  apply w.placed.mono
  unfold pvAt; omega

end Events
end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Profile.events
