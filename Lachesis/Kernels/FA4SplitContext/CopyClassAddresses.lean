import Kernels.FA4SplitContext.CopyClassWriter
import Proofs.Kit.Commit

/-! # Swizzled shared bytes of a strip
The byte swizzle is injective, so the bounds test assigns a shared byte
to either the copy or the zero fill. -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Flow Exec
open FA4Causal (spot_inj)
open Dispatch (Location)
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i b n col row h off : Nat}
  {z e : H.E} {fp : List Location} {op : Op H.E .unit} {x : Buffer} {l : Location}

theorem no_double (copy : l ∈ written b x n row off) (fill : l ∈ zeroed b x n row off) :
    False := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp copy
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp fill
  obtain ⟨hu,pos⟩ := List.mem_filter.mp hu
  obtain ⟨hv,neg⟩ := List.mem_filter.mp hv
  obtain ⟨_,eu,yu⟩ := mem.mp hu
  obtain ⟨_,ev,yv⟩ := mem.mp hv
  simp [toByte,dst] at eq
  have same := (spot_inj ev yv eu yu eq).1
  simp [inside,same] at pos neg
  omega

theorem Region.within (box : Region c x n col row h off)
    (part : fp=written b x n row off ∨ fp=zeroed b x n row off)
    (l : Location) (hit : l ∈ fp) :
    ∃ o, l=atByte b o ∧ off≤o ∧ o<off+128*rows x := by
  rcases part with rfl|rfl
  all_goals
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
    exact ⟨dst off u,rfl,box.places (List.mem_filter.mp hu).1⟩

theorem copy_fp (unit : H.X.ev e=.unit z ⟨fp,op⟩)
    (part : fp=written b x n row off ∨ fp=zeroed b x n row off) : H.X.fp e=fp := by
  rw [fp_unit unit]
  rcases part with rfl|rfl <;>
    simp only [written,zeroed,List.map_map] <;> rfl

private theorem local_byte {o : Nat} : H.X.space (atByte b o)=.shared ∧
    H.X.home (atByte b o)=(1,b) := by
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [home]
  simp only [atByte,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  exact ⟨rfl,rfl⟩

theorem Region.access (box : Region c x n col row h off)
    (ht : t.1.val=1) (issue : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb))
    (unit : H.X.ev e=.unit z ⟨fp,op⟩) (kind : (∃ d, op=.copy d) ∨ op=.write .weak 0)
    (part : fp=written t.2.1.val x n row off ∨ fp=zeroed t.2.1.val x n row off) :
    H.X.proxy e=.async ∧ H.X.ctaOf e=(1,t.2.1.val) ∧
    ((∃ l, H.X.In e l) → H.X.address e=some 0) ∧
    ∀ l, H.X.In e l → ∃ o, l=atByte t.2.1.val o ∧ off≤o ∧ o<off+128*rows x := by
  have plain : op.obj=false := by rcases kind with ⟨_,rfl⟩|rfl <;> rfl
  have data : ∀ b, op.operand? ≠ some (.map b) := by
    rcases kind with ⟨_,rfl⟩|rfl <;> simp [Op.operand?]
  have job : H.X.asyncOp z=some .bulkMb := by rw [asyncOp,issue]
  have bytes := box.within part
  have eq := copy_fp unit part
  refine ⟨proxy_async unit plain job rfl ?_ data,?_,?_,?_⟩
  · intro l hl
    obtain ⟨o,rfl,_⟩ := bytes l hl
    rw [(local_byte (H:=H)).1]
    decide
  · simp only [ctaOf,thOf,unit,issue,H.cta_location,ht]
    cases hf : fp.find? (H.X.space · = .shared) with
    | none => rfl
    | some loc =>
      obtain ⟨o,rfl,_⟩ := bytes loc (List.mem_of_find?_eq_some hf)
      exact (local_byte (H:=H)).2
  · rintro ⟨l,hit⟩
    rw [In,eq] at hit
    rw [address,unit]
    cases fp with
    | nil => simp at hit
    | cons y ys =>
      obtain ⟨_,rfl,_⟩ := bytes y (by simp)
      rfl
  intro l hit
  rw [In,eq] at hit
  exact bytes l hit

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.Region.access
#print axioms Lachesis.FA4SplitContext.Tile.Strip.no_double
