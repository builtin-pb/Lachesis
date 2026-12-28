import Kernels.FA4Backward.Main.LoadReadAlias

/-! # Rights to read one tile

The readiness index counts fills. For K and V it stays at zero on
every iteration. Their lifetime ends only upon the corresponding
commit at the epilogue, not upon an intervening return of Q or G.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open Issuer

structure Lease (D : Setup S) (t : S.Thread) (a : Tile.Plane) (i k : Nat) : Prop where
  ready : Uses D t (Feed.channel a) (Feed.tileNo a i) k
  back : ∀ n, Feed.tileNo a i < Feed.tileNo a n →
    i+1 < work D t → Issuer.site D t k < (Feed.channel a).sendAt false D t i 0
  final : (a = .k ∨ a = .v) → Issuer.site D t k < Pulse.sendAt D t 112 0 0

theorem Writer.past (w : Writer D H pos u a i j x)
    (path : Evidence D H pos)
    (who : Selected D t) (census : TileWriters D H pos)
    (rank : block u = block t+h) (hh : h < 2)
    (access : Lease D t a i k)
    (issue : H.X.ev f = .own t (t,pos t (Issuer.site D t k)) 0 (.issue op))
    (tracked : op.committed = true)
    (edge : H.X.IssueEdge f q) (page : Page H (block u) q) (read : ¬ H.X.Writes q)
    {o : H.E} (own : H.X.ev o = .own u (u,pos u (Feed.tensorAt D u a i j)) 0 (.issue .bulkMb))
    {l : Place} (left : H.X.In x l) (right : H.X.In y l)
    (write : H.X.Writes y) (live : ¬H.X.IsInit y) (other : H.X.issueOf y ≠ some o) :
    H.X.Cause y x ∨ H.X.Cause q y := by
  have diff : y ≠ x := by
    rintro rfl
    exact other (w.source path.runs own)
  rcases w.classify path.runs census left right write live with
    ⟨b,n,r,z,cta,split⟩|⟨b,d,s,r,z,cta,assoc⟩
  · rcases lt_trichotomy (Feed.tileNo a n) (Feed.tileNo a i) with lt|eq|lt
    · exact .inl (z.overwrite w path cta lt right left diff)
    · obtain ⟨rfl,eqAt⟩ := w.site z cta eq split
      rw [← eqAt] at own
      exact (other (z.source path.runs own)).elim
    rw [← cta] at page
    exact .inr (z.after_use path who (cta.trans rank) hh lt issue tracked edge page
      (by rintro rfl; exact read write) right (access.back _ lt))
  rw [← cta] at page
  exact .inr (z.after_read path who (cta.trans rank) hh issue tracked edge page
    (access.final (assoc.imp And.left And.left)))

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.past
