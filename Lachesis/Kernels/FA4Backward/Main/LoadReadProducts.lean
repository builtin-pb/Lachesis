import Kernels.FA4Backward.Main.LoadReadChunks
import Kernels.FA4Backward.Main.ComputeValueKV

/-! # Input edges for all five products -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Exec Load
open FA4Causal (spot spot2)

set_option maxHeartbeats 640000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {p : Product t}
  {pos : S.Thread → Nat → Nat} {i j k m n s : Nat}
  {a : Tile.Plane} {b : Nat → Nat}

theorem score_rows_cols (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    (h.score all hj hs hi).Rows .k s (i/4) ∧ (h.score all hj hs hi).Cols .q s (i/4) := by
  have half : i/4 < 2 := by omega
  unfold score
  constructor
  · exact h.chunk_rows all hc path census hj (score_at h.elect hs hi)
      (Product.ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) hi)
      (Lease.k h.selected hs hi) hs half ⟨128,fun r z y => spot2 17408 r (16*i+z) y,rfl⟩
  exact h.chunk_cols all hc path census hj (score_at h.elect hs hi)
    (Product.ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) hi)
    (Lease.q h.selected hs hi) hs half (fun _ => ⟨64,fun r z y => 1024 + 8192*((16*i+z)/64) + spot r ((16*i+z)%64) y,rfl⟩)

theorem gv_rows_cols (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    (h.gv all hj hs hi).Rows .v s (i/4) ∧ (h.gv all hj hs hi).Cols .gt s (i/4) := by
  have half : i/4 < 2 := by omega
  unfold gv
  constructor
  · exact h.chunk_rows all hc path census hj (gv_at h.elect hs hi)
      (Product.ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) hi)
      (Lease.v h.selected hs hi) hs half ⟨128,fun r z y => spot2 50176 r (16*i+z) y,rfl⟩
  exact h.chunk_cols all hc path census hj (gv_at h.elect hs hi)
    (Product.ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) hi)
    (Lease.gt h.selected hs hi) hs half (fun _ => ⟨64,fun r z y => 115712 + 8192*((16*i+z)/64) + spot r ((16*i+z)%64) y,rfl⟩)

theorem query_cols (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (hj : j < 2) (hm : m < work D t) (hs : s < 2) (hi : i < 8) :
    (h.query all hj hm hs hi).Cols .kt m 0 :=
  h.chunk_cols all hc path census hj (dq_at h.elect hm hs hi)
    (Product.ready_dq h.active h.even hs hi _)
    (Lease.kt h.selected hm hi hs) hm (by decide) (fun _ => ⟨64,fun r z y => 148480 + spot (128*s+16*i+z) r y,rfl⟩)

theorem kv_cols (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (x : Grad) (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    (h.kv all x hj hs hi).Cols (if x = .v then .g else .qt) s 0 := by
  unfold kv
  split
  · exact h.chunk_cols all hc path census hj (dv_at h.elect hs hi)
      (Product.ready_kv h.active h.even (.inl rfl) (.inl rfl) hi _)
      (Lease.g h.selected hs hi) hs (by decide) (fun _ => ⟨64,fun r z y => 82944 + spot (16*i+z) r y,rfl⟩)
  exact h.chunk_cols all hc path census hj (dk_at h.elect hs hi)
    (Product.ready_kv h.active h.even (.inr rfl) (.inr rfl) hi _)
    (Lease.qt h.selected hs hi) hs (by decide) (fun _ => ⟨64,fun r z y => 99328 + spot (16*i+z) r y,rfl⟩)

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.query_cols
#print axioms Lachesis.Backward.Main.Issuer.Elected.kv_cols
