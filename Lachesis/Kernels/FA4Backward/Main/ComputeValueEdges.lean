import Kernels.FA4Backward.Main.ComputeValueRoute
import Kernels.FA4Backward.Main.ComputeValueReadFrom
import Kernels.FA4Backward.Main.ComputeValueCarryEdges
import Kernels.FA4Backward.Main.ComputeValueTerminal
import Kernels.FA4Backward.Main.LoadReadProducts

/-! # The complete arithmetic trace with relative-order obligations

The products, both rank-local TMA panels, and both directions of
the tensor hand-off are fixed. The remaining inequalities concern
overwrites of tensor cells and the shared-memory dS operand. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Issuer

set_option maxHeartbeats 1700000
set_option maxRecDepth 24576

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {t : S.Thread} {b : Nat → Nat} {j s i : Nat}

def PackedBorder (C : Logged D H) : Prop :=
  ∀ (t : S.Thread) b, Elected D H t b → ∀ j < 2, ∀ (x : Grad), x ≠ .q →
  ∀ p : Producer D, block p.t = block t+j → p.i < work D t → ∀ i < 8, p.column/16 = i →
    let d := if x = .v then 0 else 1
    Other H p.t (C.pos p (p.tensorSite d)) t
      (b (site D t (if x = .v then dvAt p.i i else dkAt D t p.i i)))
      (.mma (if x = .v then 128 else 384) (256,128) false)
      (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column/2))

theorem factor (path : Load.Evidence D H pos)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (placed : ∀ p, C.Placed p) (border : C.PackedBorder)
    (h : Elected D H t b) (hj : j < 2) (hs : s < work D t) (hi : i < 8)
    (x : Grad) (hx : x ≠ .q) :
    C.Packed (h.kv all x hj hs hi) s (if x = .v then 0 else 1) i := by
  have crew := (h.kv_layout all x hj hs hi).1
  have idx : (h.kv all x hj hs hi).n =
      b (site D t (if x = .v then dvAt s i else dkAt D t s i)) := by
    cases x <;> rfl
  have op : (h.kv all x hj hs hi).p.x.issue =
      .mma (if x = .v then 128 else 384) (256,128) false := by
    cases x <;> rfl
  apply packed
  · intro p rank turn _
    rw [crew] at rank
    rw [crew,idx,← turn]
    exact route path.pulse all hc p (placed p) h rank hj (turn.symm ▸ hs) hi x
  intro p rank turn col
  rw [crew] at rank
  rw [op,crew,idx,← turn]
  exact border t b h j hj x hx p rank (turn.symm ▸ hs) i hi col

theorem edges (path : Load.Evidence D H pos)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (census : Load.TileWriters D H pos) (placed : ∀ p, C.Placed p)
    (streams : ∀ (t : S.Thread) b, Elected D H t b → Foreign D H t b)
    (scores : C.ScoreBorder) (factors : C.PackedBorder)
    (shared : ∀ (t : S.Thread) b (h : Elected D H t b) j (hj : j < 2)
      m (hm : m < work D t) s (hs : s < 2) i (hi : i < 8),
      C.Across (h.query all hj hm hs hi) m s i) :
    C.ScoreEdges all ∧ C.GradientEdges all := by
  refine ⟨?_,?_,?_⟩
  · intro p t b h j hj rank hs
    obtain ⟨raw,gv⟩ := score_load path.pulse all hc p (placed p) h hj rank hs scores
    exact ⟨h.score_pipe all (streams t b h) hj hs,h.gv_pipe all (streams t b h) hj hs,raw,gv,
      fun _ hi => ⟨h.score_rows_cols all hc path census hj hs hi,
        h.gv_rows_cols all hc path census hj hs hi⟩⟩
  · intro t b h j hj m hm
    exact ⟨h.query_pipe all (streams t b h) hj hm,fun s hs i hi =>
      ⟨shared t b h j hj m hm s hs i hi,h.query_cols all hc path census hj hm hs hi⟩⟩
  intro t b h j hj x hx
  exact ⟨h.kv_pipe all (streams t b h) hj x,fun _ hs _ hi =>
    ⟨factor path all hc placed factors h hj hs hi x hx,h.kv_cols all hc path census x hj hs hi⟩⟩

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.edges
