import Kernels.FA4SplitContext.CorrQueryOther
import Kernels.FA4SplitContext.CorrWriterSite

/-! # K/V transfers cannot contribute to either Q word or Q data -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {x j d n row q a : Nat} {buf : Buffer} {ls map : List Location} {v y w : Val}

def Region (j : Nat) := j<16 ∨ 3072≤j ∧ j<134144

def Avoids (x : Nat) (r : Record) :=
  ∀ b ∈ r.unit.flatten, b.op.writes → ∀ q, Region q → Output.atByte x q ∉ b.fp

private theorem data_off (gap : Region q) {xs : List (Nat × Nat × Nat)} :
    Output.atByte x q ∉ xs.map (toByte x (slice j d)) := by
  intro hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  simp only [Output.atByte,toByte,Strip.dst,slice,Prod.mk.injEq,Loc.byte.injEq] at eq
  unfold Region at gap
  omega

private theorem bar_off (gap : Region q) : Output.atByte x q ∉ shared x (fullOff j) 8 := by
  intro hit
  obtain ⟨_,_,eq⟩ := W15.shared_byte hit
  simp [Output.atByte,fullOff] at eq
  unfold Region at gap
  omega

theorem key_away : Avoids x
    (tileRec ls (Strip.written x .k n row (slice j d)) (shared x (fullOff j) 8)
      (zeroed x .k n row (slice j d)) (128*rows .k) v w) := by
  intro b hb wr q gap
  simp only [tileRec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hb
  rcases hb with (rfl|rfl|rfl)|⟨_,rfl⟩
  · cases wr
  · exact data_off gap
  · exact bar_off gap
  exact data_off gap

theorem value_away : Avoids x
    (indirectRec a map ls (Strip.written x .v n row (slice j d)) (shared x (fullOff j) 8)
      (zeroed x .v n row (slice j d)) (128*rows .v) v y w) := by
  intro b hb wr q gap
  simp only [indirectRec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hb
  rcases hb with (rfl|rfl|rfl|rfl)|⟨_,rfl⟩
  · cases wr
  · cases wr
  · exact data_off gap
  · exact bar_off gap
  exact data_off gap

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.value_away
