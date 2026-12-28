import Kernels.FA4Backward.Main.LoadReadLeaseRead
import Kernels.FA4Backward.Main.ComputeValueAlign
import Kernels.FA4Backward.Main.ComputeValueInputs

/-! # Shared source rows and columns for a recorded product

Resolve the same dynamic operation in the loader protocol's position
map as in the completed execution chosen by the arithmetic proof.
-/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Exec Load

set_option maxHeartbeats 640000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {p : Product t}
  {pos : S.Thread → Nat → Nat} {i j k m n s : Nat}
  {a : Tile.Plane} {b : Nat → Nat}


theorem chunk_issue (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos)
    (hj : j < 2) (hit : (products D t)[k]? = some (.mma p)) (ready : p.Ready) :
    H.X.ev (h.chunk all hj hit ready).o = .own t (t,pos t (site D t k)) 0 (.issue p.x.issue) := by
  obtain ⟨_,left⟩ := h.index
  obtain ⟨_,_,right⟩ := (path.emb h.active).finish (Main.complete all hc h.active)
  rw [← h.active.align_mma left right (h.action hit)]
  exact (h.chunk all hj hit ready).seen.issue

theorem chunk_rows (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (hj : j < 2) (hit : (products D t)[k]? = some (.mma p)) (ready : p.Ready)
    (access : Lease D t a m k) (hm : m < work D t) (hn : n < 2)
    (shared : ∃ rows g, p.rows j = sharedFp t j rows g) :
    (h.chunk all hj hit ready).Rows a m n := by
  obtain ⟨u,⟨hu,rank,role,elect⟩,_⟩ := Load.sender h.active hj
  rw [h.even,Nat.sub_zero] at rank
  refine ⟨u,hu,rank,?_⟩
  intro e read
  let y := h.chunk all hj hit ready
  change H.X.ev e = .unit y.o ⟨p.rows j,.read .weak (.feed .src) (y.u.unit j 0)⟩ at read
  obtain ⟨_,_,eq⟩ := shared
  rw [eq] at read
  exact access.read path h.selected census hu rank hj role elect hm hn
    (h.chunk_issue all hc path hj hit ready) rfl rfl rfl read
theorem chunk_cols (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (path : Evidence D H pos) (census : TileWriters D H pos)
    (hj : j < 2) (hit : (products D t)[k]? = some (.mma p)) (ready : p.Ready)
    (access : Lease D t a m k) (hm : m < work D t) (hn : n < 2)
    (shared : ∀ j, ∃ rows g, p.cols j = sharedFp t j rows g) :
    (h.chunk all hj hit ready).Cols a m n := by
  intro l hl
  obtain ⟨u,⟨hu,rank,role,elect⟩,_⟩ := Load.sender h.active hl
  rw [h.even,Nat.sub_zero] at rank
  refine ⟨u,hu,rank,?_⟩
  intro e read
  let y := h.chunk all hj hit ready
  change H.X.ev e = .unit y.o ⟨p.cols l,.read .weak (.feed .src) (y.u.unit j (1+l))⟩ at read
  obtain ⟨_,_,eq⟩ := shared l
  rw [eq] at read
  exact access.read path h.selected census hu rank hl role elect hm hn
    (h.chunk_issue all hc path hj hit ready) rfl rfl rfl read

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.chunk_cols
