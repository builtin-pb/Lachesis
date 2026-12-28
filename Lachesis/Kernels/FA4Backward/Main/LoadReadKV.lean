import Kernels.FA4Backward.Main.LoadReadMatch
import Kernels.FA4Backward.Main.ReductionOrder

/-! # Which shared spill supplies an arbitrary reduction read? -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Final (leftAt rightAt stageRound headAt issueAt)

variable {d d' : Grad} {s s' : Nat}

theorem Transfer.latest (z : Transfer D H pos t d s x)
    (w : Spill D H pos u d s k y) (path : Evidence D H pos)
    (traffic : Traffic D H pos)
    (subset : ∀ l, H.X.In y l → H.X.In x l)
    (wr : H.X.Writes q) (ni : ¬ H.X.IsInit q) (ov : H.X.Overlap q y) (diff : q ≠ y) :
    H.X.Cause q y ∨ H.X.Cause x q := by
  obtain ⟨l,hq,hy⟩ := ov
  obtain ⟨r,_,_,store⟩ := w.event
  have loc := hy
  rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)] at loc
  obtain ⟨b,_,rfl⟩ := mem_sharedBytes.mp loc
  rcases traffic.writers path.runs (w.bay hy).1.region wr hq ni with
    ⟨_,_,_,_,a⟩|⟨t',d',s',j,a⟩
  · exact .inl (.inl (a.before_store w path hq hy))
  rcases lt_trichotomy s' s with lt|eq|lt
  · exact .inl (a.order path w hq hy lt)
  · obtain ⟨rfl,rfl,rfl⟩ := a.meet_store w hq hy
    subst s'
    exact (diff (a.unique w path hq hy)).elim
  exact .inr (z.reuse path a (subset _ hy) hq lt)

theorem issue_ordinal {n p a k j : Nat} {b : Told}
    (path : Evidence D H pos) (hc : S.prog.Complete H.runs) (once : Reduction.Once D H)
    (h : Active D t)
    (tag : (Main.actions D t)[j]? = some (.cpReduce D t p a k))
    (run : (H.runs t)[n]? = some (Reduce.bulk D t p a k b))
    (issue : H.X.ev x = .own t (t,n) 0 (.issue .bulkGroup)) :
    n = pos t j := by
  obtain ⟨_,_,trace⟩ := (path.emb h).finish (Main.complete path.runs hc h)
  obtain ⟨_,_,hr,sh,_⟩ := trace.lookup_action tag
  obtain ⟨u,rfl⟩ := sh.1.1
  have lifted := hr
  unfold Reduce.bulk at lifted
  obtain ⟨o,_,_,ev,_⟩ := Bulk.events path.runs lifted
  exact once h run hr ⟨x,_,_,issue⟩ ⟨o,_,_,ev⟩

theorem key_rf {cell : Cell} {l i n p a k val b : Nat} {w : Told}
    (path : Evidence D H pos) (traffic : Traffic D H pos)
    (hc : S.prog.Complete H.runs) (once : Reduction.Once D H)
    (hx : cell.x ≠ .q) (strip : Reduction.Strip D t cell.x l p a k)
    (run : (H.runs t)[n]? = some (Reduce.bulk D t p a k w))
    (issue : H.X.ev f = .own t (t,n) 0 (.issue .bulkGroup))
    (read : H.X.ev x = .unit f ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (w.unit 0 0)⟩)
    (hj : j < k) (hy : cell.Valid {D.c with keys := D.c.padded .k})
    (addr : accumulator D.c cell = a+4*j) (times : Reduction.Times D H u cell l i b)
    (store : H.X.ev y = .own u (u,b) 0
      (.acc ⟨sharedBytes (block t) (p+4*j) 4,.write .weak val⟩)) :
    ∀ l' ∈ sharedBytes (block t) (p+4*j) 4, H.X.rf y l' x := by
  obtain ⟨h,elect,guards⟩ := strip
  rw [ite_eq_right hx] at guards
  obtain ⟨lo,hi,first,label,rfl,s,hs,rfl,rfl⟩ := guards
  obtain ⟨_,_,piece,word⟩ := Final.sender_indices h hy hx label hs hj addr
  have ordinal := issue_ordinal path hc once h
    (Final.at_reduce D ⟨lo,hi⟩ first elect hx hs) run issue
  subst n
  have z : Transfer D H pos t cell.x s x :=
    ⟨h,⟨lo,hi⟩,first,elect,hx,hs,f,w.unit 0 0,issue,read⟩
  obtain ⟨_,spill⟩ := store_seen path traffic hc hx hs hj piece word times store
  have subset : ∀ l, H.X.In y l → H.X.In x l := by
    intro l mem
    rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)] at mem
    obtain ⟨b,hb,rfl⟩ := mem_sharedBytes.mp mem
    rw [In,Load.source_fp read]
    exact mem_sharedBytes.mpr ⟨4*j+b,by omega,by rw [Nat.add_assoc]⟩
  have here : H.X.In y (some 1,sm (block t) (Final.src t cell.x+4*j)) := by
    rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)]
    exact mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  exact Reduction.read_from read hj store (z.from_store path spill (subset _ here) here le_rfl).1
    (fun _ => z.latest spill path traffic subset)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.key_rf
