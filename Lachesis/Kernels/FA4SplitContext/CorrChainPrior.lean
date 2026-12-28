import Kernels.FA4SplitContext.CorrChainRunning
import Kernels.FA4SplitContext.CorrChainPosted
import Kernels.FA4SplitContext.CorrChainSweep

/-! # Every read of an accumulator cell has a preceding data write
Initialization of the allocation alone would not suffice. This includes
all issues at a cut, without assuming successful exit or a full trace. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i x row col : Nat} {z e : H.E} {o : Access Location H.E .unit} {y : Ev Location}

private theorem drained (C : Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (issue : H.X.ev z=.own t (t,i) 0 y) (unit : H.X.ev e=.unit z o)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) (read : H.X.Reads e) :
    ∃ u, 128+128*u≤col ∧ col < 128+128*u+128 ∧ ¬ H.X.Writes e ∧
      ∃ A : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 A ∧ H.X.BaseCause A.write e := by
  obtain ⟨B,owner,_,P,ok,at_⟩ := C.locate U ht hw issue unit
  cases at_ with
  | @store j u d hj hu hd run pos =>
    rw [Exec.Reads,acc?,unit] at read
    contradiction
  | @load j u d hj hu hd run pos v =>
    have eq := (Loc.cell.inj (Prod.mk.inj (List.mem_singleton.mp (raw_cell unit hit))).2).2.2
    obtain ⟨⟨_,post,path⟩,_⟩ := Block.between F K C ok owner ht hw hj hu
      (Soft.Feed.protocol F D G R K C hu) run issue (.inl rfl) unit rfl pos
      (by unfold Block.sliceAt; omega) (by unfold Block.sliceAt; omega)
    exact ⟨u,by omega,by omega,by simp [Writes,acc?,unit,Op.writes],
      next_score F D G R U owner hu post path⟩
  | @final u d hu hd pos v =>
    have eq := (Loc.cell.inj (Prod.mk.inj (List.mem_singleton.mp (raw_cell unit hit))).2).2.2
    obtain ⟨_,post,after⟩ := Block.final_gate F D G R owner hu issue unit rfl pos
    exact ⟨u,by omega,by omega,by simp [Writes,acc?,unit,Op.writes],
      ending F D G R U owner hu post after⟩

theorem prior (C : Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (hcol : 128≤col)
    (unit : H.X.ev e=.unit z o) (hit : H.X.In e (some 1,.cell x row col)) (read : H.X.Reads e) :
    ∃ h, (∃ d b, H.X.ev h=.unit d b) ∧ H.X.Writes h ∧
      H.X.In h (some 1,.cell x row col) ∧ h≠e ∧ H.X.Cause h e := by
  have access := (identify C F D G R U K hcol unit hit).1
  obtain ⟨hr,_,_,t,i,ht,rfl,kind⟩ := Tensor.Seat.source F unit hit
  obtain ⟨u,lo,hi,pure,A,pa,path⟩ :
      ∃ u, 128+128*u≤col ∧ col < 128+128*u+128 ∧ ¬ H.X.Writes e ∧
        ∃ A : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 A ∧ H.X.BaseCause A.write e := by
    rcases kind with ⟨lim,_,issue,_⟩|⟨warp,_,_,_,issue⟩
    · by_cases low : t.2.2.val<256
      · exact (hcol.not_gt (Soft.Order.lane_range K U ht low issue unit hit)).elim
      exact drained C F D G R U K ht (by omega) issue unit hit read
    exact running F D G R U ht warp issue unit hcol hit read
  have data : UnitCell H t.2.1.val row col A.write := by
    have out := pa.written hr (d:=col-(128+128*u)) (by omega)
    rwa [Nat.add_sub_of_le lo] at out
  have ne : A.write ≠ e := by rintro rfl;exact pure pa.writes
  exact ⟨_,data.unit,pa.writes,data.hit,ne,data.cause access path ne⟩

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.prior
