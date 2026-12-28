import Kernels.FA4Backward.Main.LoadReadAlias

/-! # Competing fills of one shared byte in a prefix

Even if the issuing warp has not finished, its identity and the
ordinals of its instructions are fixed. Equal phases correspond to
one instruction. Distinct phases are ordered by their return edge. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem Writer.no_operand (w : Writer D H pos t a i j x) (path : Evidence D H pos) :
    H.X.operand? x = none := by
  obtain ⟨_,_,hr,own,part⟩ := w.event
  obtain ⟨e,ev,_,none,_⟩ := tile_body path.runs hr own part w.writes w.numeric
  rw [operand?,acc?,ev]
  exact none

theorem Writer.compare {g : Tile.Plane} (left : Writer D H pos u a i j x)
    (right : Writer D H pos t g n k y) (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : x ≠ y)
    (sep : H.X.SameUnit x y → (H.X.operand? y).any (· != .acc)) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  obtain ⟨A,f⟩ := left.contains path.runs hx
  obtain ⟨B,h⟩ := right.contains path.runs hy
  obtain ⟨eqPlane,sp⟩ := h.unique f right.split left.split
  subst g
  have cta := B.trans A.symm
  rcases lt_trichotomy (Feed.tileNo a i) (Feed.tileNo a n) with lt|eq|lt
  · exact .inl (left.overwrite right path cta.symm lt hx hy ne)
  · obtain ⟨rfl,posEq⟩ := left.site right cta eq.symm sp
    obtain ⟨o,own,origin⟩ := left.issued
    rw [← posEq] at own
    have bad := sep ⟨o,origin.2,right.source path.runs own⟩
    rw [right.no_operand path] at bad
    cases bad
  exact .inr (right.overwrite left path cta lt hy hx ne.symm)

theorem Writer.before_store {d : Grad} {s : Nat} (w : Writer D H pos u a i j x)
    (store : Spill D H pos t d s k y) (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) :
    H.X.ProxyPreserved x y := by
  obtain ⟨A,tile⟩ := w.contains path.runs hx
  obtain ⟨B,h⟩ := store.meet hy tile w.split
  exact store.after_fill w path (A.trans B.symm)
    (h.imp And.left And.left) hx

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.compare
