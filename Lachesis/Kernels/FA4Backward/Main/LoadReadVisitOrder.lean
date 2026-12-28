import Kernels.FA4Backward.Main.LoadReadVisit

/-! # Comparing all accesses to one loader-storage byte -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


private theorem compare_tile (path : Evidence D H pos)
    (w : Writer D H pos t a i j x) (site : Visit D H pos c p y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : x ≠ y)
    (sep : H.X.SameUnit x y → (H.X.operand? y).any (· != .acc)) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  have loc := (w.contains path.runs hx).2.region w.split
  cases site with
  | tile z => exact w.compare z path hx hy ne sep
  | store z => exact .inl (.inl (w.before_store z path hx hy))
  | fill z => exact (tile_only loc (z.region path.runs hy).2.2.2).elim
  | bulk r => exact .inl (r.from_tile path w hy hx ne)
  | operand b => exact b.vs_fill path w hy hx ne
  | use r => exact (tile_only loc (r.region hy).2.2.2).elim

private theorem compare_spill {d : Grad} {s : Nat} (path : Evidence D H pos)
    (w : Spill D H pos t d s k x) (site : Visit D H pos c p y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : x ≠ y) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  have loc := (w.bay hx).1.region
  cases site with
  | tile z => exact .inr (.inl (z.before_store w path hy hx))
  | @store u d' s' j z =>
    rcases lt_trichotomy s s' with lt|eq|lt
    · exact .inl (w.order path z hx hy lt)
    · obtain ⟨rfl,rfl,rfl⟩ := w.meet_store z hx hy
      subst s'
      exact (ne (w.unique z path hx hy)).elim
    exact .inr (z.order path w hy hx lt)
  | fill z => exact (tile_only loc (z.region path.runs hy).2.2.2).elim
  | @bulk u d' s' r =>
    rcases (show s ≤ s' ∨ s' < s by omega) with le|lt
    · exact .inl (r.from_store path w hy hx le).1
    exact .inr (r.reuse path w hy hx lt)
  | operand b => exact .inr (b.vs_store path w hy hx)
  | use r => exact (tile_only loc (r.region hy).2.2.2).elim

theorem same_page {z' : Feed}
    (kind : z = .log ∨ z = .dot) (other : z' = .log ∨ z' = .dot)
    (a : block t = c ∧ statBase z ≤ p ∧ p < statBase z+512 ∧ StatsByte p)
    (b : block u = c ∧ statBase z' ≤ p ∧ p < statBase z'+512 ∧ StatsByte p) :
    block t = block u ∧ z = z' := by
  refine ⟨a.1.trans b.1.symm,?_⟩
  rcases kind with rfl|rfl <;> rcases other with rfl|rfl <;> first | rfl |
    (simp [statBase] at a b; omega)

private theorem compare_stat (path : Evidence D H pos)
    (w : StatFill D H pos t z i x) (site : Visit D H pos c p y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : x ≠ y) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  have loc := w.region path.runs hx
  cases site with
  | tile a => exact (tile_only ((a.contains path.runs hy).2.region a.split) loc.2.2.2).elim
  | store a => exact (tile_only (a.bay hy).1.region loc.2.2.2).elim
  | bulk a => exact (tile_only (a.bay hy).region loc.2.2.2).elim
  | operand a => exact (tile_only (a.span.region a.split) loc.2.2.2).elim
  | @fill u z' j a =>
    obtain ⟨same,rfl⟩ := same_page w.kind a.kind loc (a.region path.runs hy)
    rcases lt_trichotomy i j with lt|eq|lt
    · exact .inl (w.overwrite a path same hx hy ne lt)
    · subst j
      exact (ne (w.unique a path same)).elim
    exact .inr (a.overwrite w path same.symm hy hx ne.symm lt)
  | @use u z' j r =>
    obtain ⟨same,rfl⟩ := same_page w.kind r.kind loc (r.region hy)
    rcases (show i ≤ j ∨ j < i by omega) with le|lt
    · exact .inl (w.publish r path same le)
    exact .inr (r.before_fill w path same.symm hx lt)

theorem Visit.order (path : Evidence D H pos)
    (a : Visit D H pos c p x) (b : Visit D H pos c p y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (wr : H.X.Writes x) (ne : x ≠ y)
    (sep : H.X.SameUnit x y → (H.X.operand? y).any (· != .acc)) :
    H.X.Cause x y ∨ H.X.Cause y x := by
  rcases a.writer wr with ⟨_,_,_,_,w⟩|⟨_,_,_,_,w⟩|⟨_,_,_,w⟩
  · exact compare_tile path w b hx hy ne sep
  · exact compare_spill path w b hx hy ne
  exact compare_stat path w b hx hy ne

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Visit.order
