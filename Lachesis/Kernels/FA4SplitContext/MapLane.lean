import Kernels.FA4SplitContext.MapBands
import Kernels.FA4SplitContext.MapWriter
import Kernels.FA4SplitContext.W15Seen

/-! # Visible writes and their positions in the elected lane -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

structure Lane (H : History c S p f a) (t : S.Thread) (b : Nat) : Prop where
  editor : Editor S f t.2.1.val t
  host : b < c.batch
  low : c.tickets b ≤ t.2.1.val
  high : t.2.1.val < c.tickets (b+1)
  frame : Frame H
  inputs : W15.Domains H
  setup : W15.Setup H
  receipts : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t

theorem locate_write {d : Access Location Empty .thread}
    (ok : Combine.Checked P (active c p f t b).length)
    (ev : H.X.ev w = .own t (t,i) k (.acc d)) (raw : MapProtect.Raw (workspace c p.ℓ x) d) :
    ∃ (q : Nat) (y : Entry Location) (v : Record) (m : Nat),
      Combine.Point P i q ∧ (active c p f t b)[q]? = some y ∧
      (H.runs t)[i]? = some v ∧ y.shape m v ∧ ¬Blank y := by
  obtain ⟨v,hv,mem⟩ := W15.Check.occurs ev
  obtain ⟨q,y,pos,hy,shape⟩ := Combine.at_point P (ok.seen ev) hv (by rintro rfl; simp at mem)
  exact ⟨q,y,v,_,pos,hy,hv,shape,fun no => no shape raw mem⟩

theorem Lane.small (L : Lane H t b) : t.2.1.val < c.slots := (map_slot H L.editor.1).1

theorem Lane.writer (L : Lane H t b) (fit : i+n ≤ 128) (mem : l ∈ slot c p.ℓ t.2.1.val i n)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ j k d, H.X.ev w = .own t (t,j) k (.acc d) ∧ MapProtect.Raw (workspace c p.ℓ t.2.1.val) d := by
  obtain ⟨u,j,k,d,hu,ux,warp,ev,raw⟩ := slot_writer L.frame L.receipts L.small fit mem wr ni hit
  have chosen : Editor S f u.2.1.val u := by
    by_contra lose
    obtain ⟨_,_,ok⟩ := live_path L.frame L.inputs L.setup L.receipts hu warp L.host
      (ux.symm ▸ L.low) (ux.symm ▸ L.high)
    obtain ⟨_,y,_,_,_,hy,_,_,no⟩ := locate_write ok ev raw
    have ne : b ≠ 4294967295 := by have := L.host; have := H.contract.batch_le; omega
    exact no (no_edits hu warp ne lose _ (List.mem_of_getElem? hy))
  obtain rfl := L.editor.unique (show Editor S f t.2.1.val u by rwa [← ux])
  exact ⟨_,_,_,ev,raw⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Lane.writer
