import Kernels.FA4SplitContext.W15Operation
import Kernels.FA4SplitContext.W15EffectPath

/-! # Per-event soundness obligations for warp 15 -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Prepare
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location} {x : Buffer} {i b k n : Nat}

theorem data_space (ht : t.1.val=1) (fit : 4*b+4 ≤ c.bytes x)
    {v} (ev : H.X.ev w = .own t (t,i) k
      (.acc ⟨Tile.words c p.ℓ x b,.read .weak .ret v⟩))
    (h : H.X.In w l) : H.X.space l = .global := by
  have e : H.X.ev w = .own t (t,i) k (.acc ⟨
      (arrayBytes c p.ℓ x (4*b) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
    rw [ht]
    exact ev
  rw [In,H.array_fp fit e] at h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rw [H.graph.space]; rfl

theorem parameter (H : History c S p f a) (ht : t.1.val=1) (fit : n < 26) :
    argVar S.launches[t.1].d n ∈ S.launches[t.1].d.params := by
  have le : n < S.launches[t.1].d.params.length := by
    rw [Tile.second H ht,Tile.kernel H]
    exact fit
  simp only [argVar,List.getElem?_eq_getElem le,Option.getD_some,List.getElem_mem]


set_option maxHeartbeats 1100000 in
theorem sound (F : Frame H) (D : Domains H) (G : Setup H) (R : Returns H)
    (Q : Queries H) {κ : Fin S.launches.length} (idx : κ.val=1) (B : H.Barriers κ)
    (A : Adjustments H t.2.1.val (t.2.2.val/128) 180)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    (who : H.X.thOf w = some t) : Proper H w := by
  obtain ⟨i,k,y,ev,_,role⟩ := observe F D G ht warp pres who
  cases role with
  | quiet fp non => exact Proper.empty ev fp non
  | arg fit =>
    apply Proper.lift ht who
    apply Prepare.Proper.read ev ⟨_,rfl⟩
    intro l hl
    rw [In,fp_own ev] at hl
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact .inr (.inl (H.param_space _ (parameter H ht fit) _))
  | input _ fit =>
    apply Proper.lift ht who
    apply Prepare.Proper.read ev ⟨_,rfl⟩
    exact fun _ h => .inl (data_space ht fit ev h)
  | warp m fp =>
    have hit : H.X.In w ((S.prog.env t).meet full m) := by
      rw [In,fp_own ev,fp,History.meet]
      exact .head _
    rw [History.meet,ht] at hit
    refine Proper.lift ht who (counted_proper H (W15.counted H _ _ _ _) ?_ hit (not_init_own ev))
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl

  | bar fp =>
    refine Proper.lift ht who (barrier_proper H B (ht.trans idx.symm) ?_ (not_init_own ev))
    rw [In,fp_own ev,fp,History.bar]
    exact .head _
  | adj => exact Proper.adjusts ht A ev
  | inc => exact Proper.increment ht ev
  | wait odd => exact Proper.waiting G Q ht (odd:=odd) ev
  | arrive odd => exact Proper.arrives F D G R ht (odd:=odd) ev
  | receive => exact Proper.receive ht ev
  | store lo hi => exact Proper.store ht ev lo hi

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.sound
