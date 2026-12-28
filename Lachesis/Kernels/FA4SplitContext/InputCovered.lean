import Kernels.FA4SplitContext.CopyClassArea
import Kernels.FA4SplitContext.CopyMoved

/-! # A visible bulk issue writes the entire swizzled rectangle
For each address the inverse permutation picks one position. The row
test partitions those positions into source copies and padding. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
open Corr.Fix.Output (atByte)
open Strip (zeroed)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k o idx amt pc n col row h off sig b : Nat} {x : Buffer}
  {z e : H.E} {r : Record} {fp dst fill : List Location} {op : Op H.E .unit}
open FA4Causal (spot_onto spot_low mem_idx)

theorem covers_byte (cta n row : Nat) (lo : off≤o) (hi : o<off+128*Strip.rows x) :
    atByte cta o ∈ Strip.written cta x n row off ∨ atByte cta o ∈ zeroed cta x n row off := by
  have sz : Strip.rows x ≤ 128 := by unfold Strip.rows;split <;> decide
  obtain ⟨p,hp,eq⟩ := spot_onto (p:=o-off) (by omega)
  obtain ⟨_,he,hy⟩ := mem_idx.mp hp
  obtain ⟨low,_⟩ := spot_low (r:=p.1) he hy
  have fit : p ∈ Strip.indices x := Strip.mem.mpr ⟨by omega,he,hy⟩
  have where_ : Strip.toByte cta off p = atByte cta o := by
    unfold Strip.toByte Strip.dst atByte
    rw [eq,Nat.add_sub_of_le lo]
  rw [← where_]
  cases test : Strip.inside n row p
  · exact .inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨fit,by simp [test]⟩,rfl⟩)
  exact .inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨fit,test⟩))

theorem Target.covers
    (T : R.Target j idx (Strip.written t.2.1.val x n row off) (zeroed t.2.1.val x n row off))
    (U : H.Units) (pt : R.Point i j) (issue : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb))
    (lo : off≤o) (hi : o<off+128*Strip.rows x) :
    ∃ w, R.StripWrite j w ∧ H.X.Writes w ∧ H.X.In w (atByte t.2.1.val o) ∧ ¬H.X.IsInit w := by
  obtain ⟨r,hr,_⟩ := W15.Check.occurs issue
  have moved : ∃ s m a, Strip.Moved H z s (Strip.written t.2.1.val x n row off) m
      (zeroed t.2.1.val x n row off) a := by
    rcases T pt issue hr with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,rfl,_⟩
    · exact ⟨_,_,_,Strip.moved U hr issue⟩
    exact ⟨_,_,_,Strip.moved_indirect U hr issue⟩
  obtain ⟨_,_,_,T'⟩ := moved
  obtain ⟨d,w,_,_,_,_,copy,_,pad⟩ := T'.events
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) o) := inferInstance
  rcases covers_byte t.2.1.val n row lo hi with hit|hit
  · exact ⟨w,⟨_,_,_,pt,issue,.inl ⟨d,copy⟩⟩,by rw [Writes,acc?,copy];rfl,
      by rw [In,fp_unit copy];exact lone.mem.mpr hit,by rintro ⟨_,_,h⟩;cases h.symm.trans copy⟩
  obtain ⟨w,h⟩ := pad (List.ne_nil_of_mem hit)
  exact ⟨w,⟨_,_,_,pt,issue,.inr h⟩,by rw [Writes,acc?,h];rfl,
    by rw [In,fp_unit h];exact lone.mem.mpr hit,by rintro ⟨_,_,hh⟩;cases hh.symm.trans h⟩

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Target.covers
