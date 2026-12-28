import Kernels.FA4SplitContext.FPlain

/-! # Small non-mailbox footprints and vector accesses -/
namespace Lachesis.FA4SplitContext.Tile
open Front
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {w : Win} {addr al n k m : Nat} {l : Location} {fp : List Location}
  (H : History c S p f a) (ht : t.1.val = 1)

def outside (addr n : Nat) := Nat.ble (addr+n) 3392 || Nat.ble 3424 addr

include H ht
theorem away_loc (win : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).locate w al addr = some l)
    (clear : addr < 3392 ∨ 3424 ≤ addr) : Away l := by
  obtain ⟨j,eq,rfl⟩ := window H ht win loc
  intro x i h1 h2 bad
  simp at bad
  omega

theorem away_bytes (win : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).bytes w al n addr = some fp) (clear : outside addr n) :
    ∀ l ∈ fp, Away l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨j,hj,here⟩ := mapM_mem mem l hl
  have lt := List.mem_range.mp hj
  simp only [outside,Bool.or_eq_true,Nat.ble_eq] at clear
  exact away_loc H ht win here (by omega)

theorem away_elems {fps : List (List Location)}
    (loc : (S.prog.env t).elems (.sp .shared) k m addr = some fps) (clear : outside addr (k*m))
    (hf : fp ∈ fps) : ∀ l ∈ fp, Away l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨i,hi,h⟩ := mapM_mem mem _ hf
  obtain ⟨j,hj,here⟩ := mapM_mem h l hl
  have lt := List.mem_range.mp hj
  have le := Nat.mul_le_mul_right k (show i+1 ≤ m from List.mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm m] at le
  simp only [outside,Bool.or_eq_true,Nat.ble_eq] at clear
  exact away_loc H ht (.inl rfl) here (by omega)

end Lachesis.FA4SplitContext.Tile
