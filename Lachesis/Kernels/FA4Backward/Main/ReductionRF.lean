import Kernels.FA4Backward.Main.ReductionMatch

/-! # One shared source per dQ summand, including wrapped pages -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


theorem Copy.latest (r : Copy D H pos t n x) (w : Store D H pos u n k y)
    (path : Evidence D H pos)
    (subset : ∀ l, H.X.In y l → H.X.In x l)
    (wr : H.X.Writes q) (ni : ¬ H.X.IsInit q) (ov : H.X.Overlap q y) (diff : q ≠ y) :
    H.X.Cause q y ∨ H.X.Cause x q := by
  obtain ⟨l,hq,hy⟩ := ov
  obtain ⟨v,_,_,store⟩ := w.event
  have loc := hy
  rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)] at loc
  obtain ⟨b,_,rfl⟩ := mem_sharedBytes.mp loc
  have other := classify path (by unfold offset source; omega) ni hq
  obtain ⟨t',m,j,a⟩ := other.writer wr
  rcases lt_trichotomy m n with lt|eq|lt
  · exact .inl (a.order path w hq hy lt)
  · obtain ⟨rfl,rfl,_⟩ := a.meet_store w hq hy
    subst m
    exact (diff (a.unique w path hq hy)).elim
  exact .inr (r.reuse path a (subset _ hy) hq lt)

theorem query_rf {cell : Cell} {l i n p a k val b : Nat} {w : Told}
    (path : Evidence D H pos)
    (hc : S.prog.Complete H.runs) (once : Reduction.Once D H)
    (hx : cell.x = .q) (strip : Reduction.Strip D t cell.x l p a k)
    (run : (H.runs t)[n]? = some (Reduce.bulk D t p a k w))
    (issue : H.X.ev f = .own t (t,n) 0 (.issue .bulkGroup))
    (read : H.X.ev x = .unit f ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (w.unit 0 0)⟩)
    (hj : j < k) (hy : cell.Valid {D.c with keys := D.c.padded .k})
    (addr : accumulator D.c cell = a+4*j) (cta : block u = block t)
    (times : Reduction.Times D H u cell l i b)
    (store : H.X.ev y = .own u (u,b) 0
      (.acc ⟨sharedBytes (block t) (p+4*j) 4,.write .weak val⟩)) :
    ∀ l' ∈ sharedBytes (block t) (p+4*j) 4, H.X.rf y l' x := by
  obtain ⟨h,elect,guards⟩ := strip
  rw [ite_eq_left hx] at guards
  obtain ⟨role,label,rfl,m,s,hi,hs,rfl,rfl⟩ := guards
  have valid : cell.Valid D.c := by
    unfold Cell.Valid at hy ⊢
    rw [hx] at hy ⊢
    exact hy
  obtain ⟨_,iter,piece,word⟩ := sender_indices h valid hx label hi hs hj addr
  have count : 8*m+s < 8*work D t := by omega
  have hs' : (8*m+s)%8 = s := by omega
  have atN := send D role elect count
  rw [hs',show (8*m+s)/8=m by omega] at atN
  have ordinal := Load.issue_ordinal path hc once h atN run issue
  subst n
  have z : Copy D H pos t (8*m+s) x := by
    refine ⟨h,role,elect,count,f,w.unit 0 0,issue,?_⟩
    rw [hs']; exact read
  obtain ⟨_,spill⟩ := store_seen path hc hx hi hs hj iter piece word cta times store
  have subset : ∀ l, H.X.In y l → H.X.In x l := by
    intro l mem
    rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)] at mem
    obtain ⟨d,hd,rfl⟩ := mem_sharedBytes.mp mem
    rw [In,Load.source_fp read]
    exact mem_sharedBytes.mpr ⟨4*j+d,by omega,by rw [Nat.add_assoc]⟩
  have here : H.X.In y (some 1,sm (block t) (source s+4*j)) := by
    rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)]
    exact mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  exact Reduction.read_from read hj store (z.from_store path spill (subset _ here) here le_rfl)
    (fun _ => z.latest spill path subset)

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.query_rf
