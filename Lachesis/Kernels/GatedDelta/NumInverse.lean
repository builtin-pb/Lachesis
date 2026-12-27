import Kernels.GatedDelta.NumCorrection

/-! # The inverses of a pair of chunks -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)
namespace Inverse

/-- The accesses of the diagonal blocks. -/
def blocks : List (Bool × Acc) :=
  [(true,⟨1291,none,fun p => p/64,fun p => p%64,fun p => 8*(p%64/8),[1155,1156,1157,1158]⟩),
   (false,⟨1413,none,fun p => p/64,fun p => p%64,fun p => 8*(p%64/8),[1301,1302,1303,1304]⟩)]

/-- **The block inverse** of the matrices `M` that the warps wrote: what stands in the end, `U`. -/
theorem inverse_of {F : Nat → Nat → Nat} {M U : Nat → Mat}
    (preds : ∀ p < 128, ∀ q ∈ List.range' 970 13, eqAt (F p) q) (row : ∀ p < 128, F p 334 = p%8)
    (diag : ∀ p < 128, ∀ q ∈ linesOf (diagonal 0 0), eqAt (F p) q) (join : ∀ p < 128, ∀ q ∈ linesOf (joined 0 0), eqAt (F p) q)
    (told : ∀ p < 128, ∀ c ∈ crosses, F p c.2.2 = F (8*(p/8) + c.1) c.2.1 % 2^32) (dots : Dots (joined 0 0) F)
    (held : ∀ x ∈ blocks ++ joinReads, x.2.Held (if x.1 then M else U) F) (above : ∀ u < 2, ∀ i < 64, ∀ j < 64, i/8 < j/8 → U u i j = M u i j)
    {u : Nat} (hu : u < 2) : Inverse (M u) (U u) := by
  have heldJ := fun x h => held x (List.mem_append_right _ h)
  have get := fun i {x} (h : joinReads[i]? = some x) => heldJ x (List.mem_of_getElem? h)
  have zero : ∀ p < 128, bits (F p 1318) 0 32 = 0 := fun p hp => made (join p hp) zero_reg
  refine ⟨above u hu,fun t ht => ?_,?_⟩
  · have D := diagonal_of (F := fun i => F (64*u+8*t+i)) (fun i hi => by rw [row _ (by omega)]; omega) (fun i hi => preds _ (by omega)) (fun i hi => diag _ (by omega))
      (fun i hi c hc => by rw [told _ (by omega) c hc,show 8*((64*u+8*t+i)/8) + c.1 = 64*u+8*t+c.1 by omega])
    obtain ⟨r,h0,h1,h2⟩ := D
    have block {k a : Nat} {b : Bool} {pc : Nat} {V : Nat → Mat} (hk : blocks[k]? = some (b,⟨pc,none,fun p => p/64,fun p => p%64,fun p => 8*(p%64/8),four a⟩)) (hV : (if b then M else U) = V) :
        ∀ i < 8, ∀ j < 8, bits (F (64*u+8*t+i) (a+j/2)) (16*(j%2)) 16 = V u (8*t+i) (8*t+j) := by
      intro i hi j hj
      have := held _ (List.mem_append_left _ (List.mem_of_getElem? hk)) (64*u+8*t+i) (by omega) (j/2) (by change _ < 4; omega) (j%2) (by omega)
      dsimp only [Acc.at_] at this
      rw [four_get (by omega),hV,show (64*u+8*t+i)/64 = u by omega,show (64*u+8*t+i)%64 = 8*t+i by omega,show 8*((8*t+i)/8)+2*(j/2)+j%2 = 8*t+j by omega] at this
      exact this
    refine ⟨r,fun i hi j hj => ?_,h1,fun i hi j hj => ?_⟩
    · have e := h0 i hi j hj
      beta_reduce at e
      rw [block (k := 0) (a := 1155) (V := M) rfl rfl i hi j hj] at e
      exact e
    · have e := h2 i hi j hj
      beta_reduce at e
      rw [block (k := 1) (a := 1301) (V := U) rfl rfl i hi j hj] at e
      exact e
  · intro n hn t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · have o : u = 0 ∨ u = 1 := by omega
      have neg {d r : Nat} (T : ∀ h < 2, term joinEdges 8 (.reg r h 16) = .cast f32 bf16 (.two f32 .sub (.leaf (.imm 0)) (.leaf (.reg (d+h) 0 32)))) :
          ∀ p < 128, ∀ h < 2, ∃ v, Calc f32 .sub [0,bits (F p (d+h)) 0 32] v ∧ Cast f32 bf16 v (bits (F p r) (16*h) 16) := fun p hp h hh => by
        obtain ⟨v,⟨a,b,ha,hb,h1⟩,h2⟩ := made (join p hp) (T h hh)
        cases ha; cases hb
        exact ⟨v,h1,h2⟩
      have out {d r : Nat} (T : ∀ h < 2, term joinEdges 2 (.reg r h 16) = .cast f32 bf16 (.leaf (.reg (d+h) 0 32))) :
          ∀ p < 128, ∀ h < 2, Cast f32 bf16 (bits (F p (d+h)) 0 32) (bits (F p r) (16*h) 16) := fun p hp h hh => by
        obtain ⟨a,ha,h2⟩ := made (join p hp) (T h hh)
        cases ha
        exact h2
      rcases o with rfl | rfl
      · exact correction8 (get 0 rfl) (get 1 rfl) (get 2 rfl) (get 3 rfl) dots zero (rP' := 1338) (d₁ := 1319) (d₂ := 1339) (by decide +kernel) (by decide +kernel)
            (neg fun h hh => (terms8 h hh).1) (out fun h hh => (terms8 h hh).2.1) (t := t) (by omega)
      · exact correction8 (get 4 rfl) (get 5 rfl) (get 6 rfl) (get 7 rfl) dots zero (rP' := 1374) (d₁ := 1356) (d₂ := 1375) (by decide +kernel) (by decide +kernel)
            (neg fun h hh => (terms8 h hh).2.2.1) (out fun h hh => (terms8 h hh).2.2.2) (t := t) (by omega)
    · exact correction16 heldJ dots zero join hu (t := t) (by omega)
    · obtain rfl : t = 0 := by omega
      simpa using correction32 heldJ dots zero join hu

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.inverse_of
