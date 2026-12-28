import Kernels.FA4SplitContext.MatrixData
import Kernels.FA4SplitContext.CorrOverlayRead

/-! # The matrix reader uses the asynchronous proxy of its local CTA -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
open Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u k i j m d off n : Nat}
  {e z : H.E} {v : Val} {ofs : Nat → Nat → Nat → Nat}

structure Fetch (H : History c S p f a) (x off n : Nat) (e : H.E) : Prop where
  proxy : H.X.proxy e=.async
  cta : H.X.ctaOf e=(1,x)
  address : H.X.address e=some 0
  reads : H.X.Reads e
  plain : ¬H.X.Writes e
  inside : ∀ l, H.X.In e l → ∃ o, l=Output.atByte x o ∧ off≤o ∧ o<off+n

private theorem element {l} (h : l ∈ operand x m ofs) :
    ∃ r < m, ∃ k<16, ∃ y<2, l=Output.atByte x (ofs r k y) := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨_,List.mem_range.mp hr,_,List.mem_range.mp hk,_,List.mem_range.mp hy,rfl⟩

private theorem home {l} (h : l ∈ operand x m ofs) :
    H.X.space l=.shared ∧ H.X.home l=(1,x) := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := element h
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := H.graph
  rw [eq]
  simp only [Output.atByte,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  exact ⟨rfl,rfl⟩

theorem fetch {tag dims ws}
    (issue : H.X.ev z=.own t (t,i) 0 (.issue (.mma tag dims ws)))
    (unit : H.X.ev e=.unit z ⟨operand x m ofs,.read .weak (.feed .src) v⟩)
    (pos : 0 < m)
    (bounds : ∀ r < m, ∀ k<16, ∀ y<2, off≤ofs r k y ∧ ofs r k y<off+n) :
    Fetch H x off n e := by
  have job : H.X.asyncOp z=some (.mma tag dims ws) := by rw [asyncOp,issue]
  have pr := proxy_async unit rfl job rfl
    (fun _ h => by rw [(home (H:=H) h).1];decide) (by simp [Op.operand?])
  have eq : H.X.fp e=operand x m ofs := by
    rw [fp_unit unit];simp only [operand,List.map_flatMap,List.map_map];rfl
  have ne : operand x m ofs ≠ [] := by
    have mem : Output.atByte x (ofs 0 0 0) ∈ operand x m ofs :=
      List.mem_flatMap.mpr ⟨0,List.mem_range.mpr pos,
        List.mem_flatMap.mpr ⟨0,by simp,List.mem_map.mpr ⟨0,by simp,rfl⟩⟩⟩
    exact List.ne_nil_of_mem mem
  refine ⟨pr,?_,?_,by rw [Exec.Reads,acc?,unit];rfl,by rw [Writes,acc?,unit];simp [Op.writes],?_⟩
  · refine ctaOf_shared pr (fun l h => home (by rwa [In,eq] at h)) (by rwa [eq]) ?_
    intro l h
    rw [In,eq] at h
    obtain ⟨_,_,_,_,_,_,rfl⟩ := element h
    unfold Output.atByte
    infer_instance
  · rw [address,unit]
    change S.host.address (operand x m ofs)=some 0
    generalize he : operand x m ofs=ls at ne ⊢
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := element (show l ∈ operand x m ofs by rw [he]; exact .head _)
      rfl
  intro l h
  rw [In,eq] at h
  obtain ⟨_,hr,_,hk,_,hy,rfl⟩ := element h
  exact ⟨_,rfl,bounds _ hr _ hk _ hy⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.fetch
