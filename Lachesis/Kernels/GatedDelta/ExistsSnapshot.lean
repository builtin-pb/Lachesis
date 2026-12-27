import Proofs.Exist.History
import Proofs.Kit.Value.Final

/-! # A serial snapshot reads the coherence-last bytes -/

namespace Lachesis.Exist

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {G : Exec (ids Th Cta Clu L) E} {ρ : E → Nat} {M : Mem L}

theorem Snapshot.ends (snap : Snapshot G ρ (fun _ => True) M)
    (serial : ∀ w z, G.co w z ↔ G.Writes w ∧ G.Writes z ∧ G.Overlap w z ∧ ρ w < ρ z)
    (writes : ∀ w, G.Writes w → (G.fp w).Nodup)
    {fp : List L} (width : ∃ k, ∀ l ∈ fp, (G.space l).bits = k)
    {n : Nat} (read : Mem.Read G.space M fp (.num n)) :
    Ends G fp n := by
  unfold Ends
  apply read width _ G _ rfl
  · intro z l hz
    obtain ⟨hl,hw,hi,last⟩ := hz
    obtain ⟨w,_,wr,inside,eq,highest⟩ := snap l
    rcases highest z trivial hw hi with rfl | lt
    · exact ⟨hl,eq⟩
    exact False.elim (last w wr inside ((serial z w).mpr ⟨hw,wr,⟨l,hi,inside⟩,lt⟩))
  · intro l hl
    obtain ⟨w,_,wr,inside,_,highest⟩ := snap l
    refine ⟨w,hl,wr,inside,fun z hw hi co => ?_⟩
    have lt := ((serial w z).mp co).2.2.2
    rcases highest z trivial hw hi with rfl | gt
    · exact lt_irrefl _ lt
    exact lt_asymm lt gt
  · intro l _
    obtain ⟨w,_,wr,_,eq,_⟩ := snap l
    rw [← eq]
    exact writes w wr

end Lachesis.Exist
