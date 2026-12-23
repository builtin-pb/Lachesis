import Proofs.Snapshot.Shared.Project.Series

/-! # Compare the shape of a concrete input without unfolding its values -/
namespace Lachesis.Project.Relay
open Flow

def parameters (ds : List Nat) : Fields := ds.map (fun d => (d, some (.var d)))

def valuation (input : Values) : Valuation := fun d => ((input.lookup d).join).getD 0

private theorem get {vs : Values} (unique : (vs.map Prod.fst).Nodup)
    {d : Nat} {v : Option Nat} (mem : (d,v) ∈ vs) : vs.lookup d = some v := by
  induction vs with
  | nil => simp at mem
  | cons p vs ih =>
    obtain ⟨r,w⟩ := p
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain he|he := List.mem_cons.mp mem
    · cases he; simp
    have diff : r ≠ d := by rintro rfl; exact unique.1 (List.mem_map.mpr ⟨_,he,rfl⟩)
    simp [List.lookup,show (d == r) = false by simpa using Ne.symm diff,ih unique.2 he]

theorem inputs {vs : Values} {ins : List Nat} (unique : ins.Nodup)
    (keys : vs.map Prod.fst = ins) (full : vs.all fun p => p.2.isSome) :
    values (valuation vs) (parameters ins) = vs := by
  subst ins
  unfold values parameters
  rw [List.map_map,List.map_map]
  conv_rhs => rw [← List.map_id vs]
  apply List.map_congr_left
  intro p mem
  obtain ⟨d,_|v⟩ := p
  · have := List.all_eq_true.mp full _ mem
    contradiction
  simp [valuation,Term.eval,get unique mem]

end Lachesis.Project.Relay
