import Kernels.FA4SplitContext.TileEntry
import Kernels.FA4SplitContext.PrepareMemory
import Kernels.FA4SplitContext.PrepareParams

/-! # Locations used in the ticket paths -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow

structure Layout {L : Type} (e : Env Reg L) (c : Call)
    (M : Buffer → Nat → List L) (A : Nat → List L) : Prop where
  data : ∀ x ∈ [Buffer.cuQ,.counts,.counter], ∀ i, 4*i + 4 ≤ c.bytes x →
    e.bytes (.sp .global) 4 4 (c.base x + 4*i) = some (M x i) ∧ c.base x + 4*i < 2^64
  args : ∀ j ∈ [16,17,18], e.bytes (.sp .param) 4 4 (2^18*(j+1)) = some (A j)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def words (c : Call) (k : KLaunch) (x : Buffer) (i : Nat) :=
  (arrayBytes c k x (4*i) 4).map (some 1,·)

noncomputable def params (t : S.Thread) (j : Nat) :=
  paramBytes (S := S) t.1 (argVar forward.program j) 0 4

set_option maxRecDepth 8192 in
theorem arg_info {j : Nat} (hj : j ∈ [16,17,18]) :
    let v := argVar forward.program j
    forward.program.params[j]? = some v ∧ v.base + 0 = 2^18*(j+1) ∧
      v.align % 4 = 0 ∧ 0+4 ≤ v.size := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,le_refl 4⟩

theorem layout (H : History c S p f a) (ht : t.1.val = 1) :
    Layout (S.prog.env t) c (words c p.ℓ) (params t) := by
  constructor
  · intro x hx i hi
    have hal := (H.contract.arrays x).1
    have hv : Call.alignment x = 4 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    rw [hv,Nat.dvd_iff_mod_eq_zero] at hal
    have mem := H.array_bytes x t (off := 4*i) (Or.inr rfl) (by decide : 0 < 4) (by omega) hi
    rw [ht] at mem
    exact mem
  · intro j hj
    obtain ⟨he,base,align,size⟩ := arg_info hj
    have arg : S.launches[t.1].d.params[j]? = some (argVar forward.program j) := by
      rw [second H ht,kernel H]
      exact he
    have hm := H.param_bytes t (List.mem_of_getElem? arg) (by decide : 0 < 4) align
      (by decide : 0 % 4 = 0) size
    rw [base] at hm
    exact hm

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.layout
