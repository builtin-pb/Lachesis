import Kernels.FA4Backward.Main.LoadReadWriter
import Kernels.FA4Backward.Main.LoadReadSpill

/-! # The two possible writers of a tensor-source byte -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open FA4Causal (sm sm_eq)

def TileWriters (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) : Prop :=
  ∀ ⦃x c p⦄, TileByte p → H.X.Writes x → H.X.In x (some 1,sm c p) → ¬ H.X.IsInit x →
    (∃ u a i j, Writer D H pos u a i j x) ∨ (∃ t d s k, Spill D H pos t d s k x)

namespace Writer

theorem contains (w : Writer D H pos u a i j x) (all : S.prog.Executes H.runs H.X)
    {c p : Nat} (hit : H.X.In x (some 1,sm c p)) :
    block u = c ∧ Contains a j p := by
  obtain ⟨r,hr,eq⟩ := mem_sharedBytes.mp (w.footprint all hit)
  simp [sm_eq] at eq
  exact ⟨by omega,by omega,by omega⟩

theorem classify (w : Writer D H pos u a i j x) (all : S.prog.Executes H.runs H.X)
    (census : TileWriters D H pos) {l : Place}
    (left : H.X.In x l) (right : H.X.In y l)
    (write : H.X.Writes y) (other : ¬ H.X.IsInit y) :
    (∃ t m k, Writer D H pos t a m k y ∧ block t = block u ∧
      Feed.splitNo a k = Feed.splitNo a j) ∨
    ∃ t d s k, Spill D H pos t d s k y ∧ block t = block u ∧
      (a = .k ∧ d = .k ∨ a = .v ∧ d = .v) := by
  obtain ⟨r,_,rfl⟩ := mem_sharedBytes.mp (w.footprint all left)
  have tile := (w.contains all left).2
  rcases census (tile.region w.split) write right other with ⟨t,g,m,k,v⟩|⟨t,d,s,k,v⟩
  · obtain ⟨e,hit⟩ := v.contains all right
    obtain ⟨rfl,eq⟩ := hit.unique tile v.split w.split
    exact .inl ⟨t,m,k,v,e,eq⟩
  exact .inr ⟨t,d,s,k,v,v.meet right tile w.split⟩

end Writer
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.classify
