import Kernels.SparseAttention.MemoryPiece

/-! # Operations whose units never access Tensor Memory -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k} {x : Option AsyncOperand} {b : Bool} {r : Rec}
    {tick : Option MbOp} {c h z n i j u w v s a : Nat}

theorem host_ne_cell {addr : Nat} : Box.hostAt k addr ≠ .cell c h z := by
  unfold Box.hostAt
  cases hx : k.allocLoc 1 addr with
  | none => simp [sm]
  | some l =>
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hx
    simp

theorem shared_ne_cell {m : Nat} {f : Nat → Nat → Nat → Nat} :
    Loc.cell c h z ∉ Layout.rows16 n m f := by
  simp [Layout.rows16,sm]

namespace Piece

private theorem outside {α : Type} {src dst pad : List α} {f g : α → Nat}
    {tx : Nat} {y y' : Val}
    (p : Piece (tileRec (src.map fun v => Box.hostAt k (f v)) (dst.map fun v => sm n (g v))
      (mb n a) (pad.map fun v => sm n (g v)) tx y y') (.cell c h z) x b) : False := by
  rcases p.tile with ⟨src,_,_⟩|⟨dst,_,_⟩|bar|⟨pad,_,_⟩
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp src
    exact host_ne_cell eq
  · simp [sm] at dst
  · simp [mb,smBytesAt,sm] at bar
  · simp [sm] at pad

theorem noGather (ev : Effect tick r (Tree.gather k n i j s u w v a .done))
    (p : Piece r (.cell c h z) x b) : False := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  exact outside p

theorem noLoad {rot : Bool} (ev : Effect tick r (Tree.qLoad k n i s rot j a .done))
    (p : Piece r (.cell c h z) x b) : False := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  rcases p.tile with ⟨src,_,_⟩|⟨dst,_,_⟩|bar|⟨pad,_,_⟩
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp src
    exact host_ne_cell eq
  · simp [Box.Head.bank,sm] at dst
  · simp [mb,smBytesAt,sm] at bar
  · contradiction

theorem noRotary (ev : Effect tick r (Tree.rotaryCopy k n i j s .done))
    (p : Piece r (.cell c h z) x b) : False := by
  rcases p.rotary ev with ⟨_,⟨_,_,eq⟩,_⟩|⟨dst,_⟩
  · exact host_ne_cell eq.symm
  · simp [smBytesAt,sm] at dst

theorem noSend (ev : Effect tick r (Tree.oStore k n i s j .done))
    (p : Piece r (.cell c h z) x b) : False := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  rcases p.output with ⟨src,_,_⟩|⟨dst,_,_⟩
  · simp [Box.Head.bank,sm] at src
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp dst
    exact host_ne_cell eq

end Piece
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Piece.noSend
