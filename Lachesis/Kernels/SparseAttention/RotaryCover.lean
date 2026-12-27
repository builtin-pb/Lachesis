import Kernels.SparseAttention.RotaryCopy

/-! # Each rotary byte has exactly one issuer

The issuer is the same whether the slot supplies data or zeros. In
the first case the cache byte and shared byte occupy the same place
in the two footprints of the copy. -/

namespace Lachesis.SparseAttention.Rotary
open Front

variable {l g z j e y : Nat}

theorem placed (s l g : Nat) (hz : z < 16) :
    offset l g + z = Layout.kv s (l/8 + 8*g) (512 + 8*(l%8) + z/2) (z%2) := by
  unfold offset
  rw [Layout.kv, ite_eq_right (by omega), Layout.kv, ite_eq_right (by omega),
    ← Layout.sw_add 64 (by omega)]
  apply congrArg (Layout.sw 64)
  omega

theorem cover (k : KLaunch) (r t s : Nat) (hj : j < 64) (he : 512 ≤ e)
    (he' : e < 576) (hy : y < 2) :
    let l := 8*(j%8) + (e-512)/8
    let g := j/8
    let z := 2*(e%8) + y
    let a := slot k r (64*t+j)
    l < 64 ∧ g < 8 ∧ z < 16 ∧ index t l g = 64*t+j ∧
      offset l g + z = Layout.kv s j e y ∧
      source k a l + z = Arr.kv.addr k + 2*(576*a+e) + y := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by unfold index; omega, ?_, ?_⟩
  · rw [placed s _ _ (by omega)]
    congr 1 <;> omega
  · unfold source
    omega

theorem disjoint {l' g' z' : Nat}
    (hl : l < 64) (hg : g < 8) (hz : z < 16)
    (hl' : l' < 64) (hg' : g' < 8) (hz' : z' < 16)
    (he : offset l g + z = offset l' g' + z') : l = l' ∧ g = g' ∧ z = z' := by
  rw [placed 0 _ _ hz, placed 0 _ _ hz'] at he
  obtain ⟨hj,he,hy,_⟩ := Layout.kv_inj (by decide) (by omega) (by omega) (by omega)
    (by decide) (by omega) (by omega) (by omega) he
  omega

theorem apart {l' g' : Nat} (c : Nat) (hl : l < 64) (hg : g < 8)
    (hl' : l' < 64) (hg' : g' < 8) (hne : (l,g) ≠ (l',g')) :
    List.Disjoint (smBytesAt c (offset l g) 16) (smBytesAt c (offset l' g') 16) := by
  intro x hx hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z',hz',he⟩ := List.mem_map.mp hy
  obtain ⟨rfl,rfl,_⟩ := disjoint hl' hg' (List.mem_range.mp hz') hl hg
    (List.mem_range.mp hz) (Loc.byte.inj he).2.2
  exact hne rfl

theorem paired (k : KLaunch) (c a l g : Nat) (hz : z < 16) :
    ((List.range 16).map fun i => Box.hostAt k (source k a l + i))[z]? =
      some (Box.hostAt k (source k a l + z)) ∧
    (smBytesAt c (offset l g) 16)[z]? = some (sm c (offset l g + z)) := by
  have hi : (List.range 16)[z]? = some z := by simp [hz]
  simp only [smBytesAt, List.getElem?_map, hi, Option.map_some, and_self]

end Lachesis.SparseAttention.Rotary
