import Kernels.FA4SplitContext.MatrixCellWriter

/-! # The only object value in a tensor cell comes from release or initialization -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x row col : Nat} {w : H.E}

private theorem unheld (init : H.X.IsInit w)
    (hit : H.X.In w (some 1,.cell x row col)) : H.X.wv w = .unheld := by
  obtain ⟨l,v,ev⟩ := init
  rw [In,fp,ev,List.mem_singleton] at hit
  subst l
  rw [wv,ev,H.graph.initial_value ev]
  simp only [Launches.prog,Option.bind_some,H.launches]
  rfl

private theorem grant {v : Val} {b n} (good : v.obj → v = .unheld) :
    (((Upd.alloc b n).eval v).getD v).obj = false := by
  by_cases obj : v.obj
  · rw [good obj]; rfl
  cases v <;> first | rfl | exact (obj rfl).elim

private theorem release {v : Val} {side addr n} (good : v.obj → v = .unheld)
    (obj : (((Upd.dealloc side addr n).eval v).getD v).obj) :
    ((Upd.dealloc side addr n).eval v).getD v = .unheld := by
  by_cases hv : v.obj
  · rw [good hv]; rfl
  cases v <;> first | rfl | exact (hv rfl).elim | cases obj

theorem cell_object (F : Frame H) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (some 1,.cell x row col)) (obj : (H.X.wv w).obj) :
    H.X.wv w = .unheld ∧ FreeAt H x w := by
  refine Exec.Ring2.before_induction H.ok H.graph.finite_noninitial
    (P:=fun e => ¬H.X.IsInit e → H.X.Writes e → (H.X.wv e).obj →
      ∀ i j k, H.X.In e (some 1,.cell i j k) → H.X.wv e = .unheld ∧ FreeAt H i e)
    ?_ w ni wr obj x row col hit
  intro z ih nz writes object i j k mem
  cases ev : H.X.ev z with
  | init => exact (nz ⟨_,_,ev⟩).elim
  | unit =>
    obtain ⟨_,num⟩ := (unit_cell F ev mem).1 writes
    rw [num] at object
    cases object
  | own =>
    obtain ⟨list,reads,update⟩ := own_cell F ev writes mem
    have prior : (H.X.rv z).obj → H.X.rv z = .unheld := by
      intro hv
      obtain ⟨u,l,rf,eq⟩ := (H.ok.wf.rv_wf _ reads).object_source hv
      obtain ⟨wu,_,hu,hz⟩ := H.ok.wf.rf_wf _ _ _ rf
      obtain ⟨x,y,c,rfl⟩ := list l hz
      rw [←eq] at hv ⊢
      by_cases init : H.X.IsInit u
      · exact unheld init hu
      have before : H.X.Before u z := .single (.inr (.inr ⟨_,rf⟩))
      exact (ih u before init init wu hv x y c hu).1
    rcases update with ⟨b,n,eq⟩|⟨free,s,d,n,eq⟩
    · rw [eq,grant prior] at object
      contradiction
    rw [eq] at object ⊢
    exact ⟨release prior object,free⟩
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.cell_object
