import Kernels.FA4Backward.Main.LoadReadLeaseRead
import Kernels.FA4Backward.Main.LoadReadCompare

/-! # A paired operand read at one physical byte

The origin may be the elected lane of another CTA. A fill in any
phase up to the acquired phase precedes the read. The release
corresponding to the read holds back every subsequent fill. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


structure Holding (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (a : Tile.Plane) (i j k h c p : Nat) (x : H.E) : Prop where
  who : Issuer.Selected D t
  rank : c = block t+h
  peer : h < 2
  turn : i < work D t
  split : j < 2
  span : Contains a j p
  lease : Lease D t a i k
  read : ∃ o op rows g v,
    H.X.ev o = .own t (t,pos t (Issuer.site D t k)) 0 (.issue op) ∧
    op.tcgen05 = true ∧ op.committed = true ∧ op.asyncProxy = true ∧
    H.X.ev x = .unit o ⟨sharedFp t h rows g,.read .weak (.feed .src) v⟩

namespace Holding

theorem valid (b : Holding D H pos t a i j k h c p x) :
    (Feed.channel a).Valid false (work D t) (Feed.tileNo a i) := by
  have hi := b.turn
  refine ⟨?_,?_⟩
  · change Feed.tileNo a i < work D t
    cases a <;> simp [Feed.tileNo] <;> omega
  cases a <;> simp [Feed.channel,Feed.tileNo]

theorem receives {s : Nat} (b : Holding D H pos t a i j k h c p x)
    (path : Evidence D H pos) (w : Writer D H pos u a n s y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p))
    (lt : Feed.tileNo a n < Feed.tileNo a i+1) : H.X.Cause y x := by
  obtain ⟨_,_,_,_,_,issue,tc,_,_,read⟩ := b.read
  have rank := (w.contains path.runs hy).1.trans b.rank
  obtain ⟨_,_,through⟩ := path.operand b.who rank b.peer b.valid issue tc b.lease.ready
  obtain ⟨_,_,hr,own,part⟩ := w.event
  exact published b.who.active rank path.runs hr own part w.writes w.numeric
    (through n s y w lt) issue tc read hy hx

theorem vs_fill {s : Nat} {g : Tile.Plane} (b : Holding D H pos t a i j k h c p x)
    (path : Evidence D H pos) (w : Writer D H pos u g n s y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) (ne : y ≠ x) :
    H.X.Cause y x ∨ H.X.Cause x y := by
  obtain ⟨cta,plane⟩ := w.contains path.runs hy
  obtain ⟨eq,_⟩ := plane.unique b.span w.split b.split
  subst g
  rcases lt_or_ge (Feed.tileNo a i) (Feed.tileNo a n) with lt|le
  · obtain ⟨_,_,_,_,_,issue,_,tracked,kind,read⟩ := b.read
    have rank := cta.trans b.rank
    exact .inr (w.after_use path b.who rank b.peer lt issue tracked
      ⟨(obj_unit read).trans rfl,by rw [issueOf,read]⟩
      (mma_page b.who.active rank issue kind read hx) ne.symm hy (b.lease.back n lt))
  exact .inl (b.receives path w hx hy (Nat.lt_succ_of_le le))

theorem vs_store {s : Nat} {d : Grad} (b : Holding D H pos t a i j k h c p x)
    (path : Evidence D H pos) (w : Spill D H pos u d n s y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) :
    H.X.Cause x y := by
  obtain ⟨cta,assoc⟩ := w.meet hy b.span b.split
  obtain ⟨_,_,_,_,_,issue,_,tracked,kind,read⟩ := b.read
  have rank := cta.trans b.rank
  exact w.after_read path b.who rank b.peer issue tracked
    ⟨(obj_unit read).trans rfl,by rw [issueOf,read]⟩
    (mma_page b.who.active rank issue kind read hx) (b.lease.final (assoc.imp And.left And.left))

end Holding
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Holding.vs_fill
