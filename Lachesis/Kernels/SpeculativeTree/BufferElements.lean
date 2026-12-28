import Kernels.SpeculativeTree.Buffer
import Proofs.Kit.StepFacts

/-! # Scalar and four-wide global instructions -/

namespace Lachesis.SpeculativeTree.History
open Front

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls)

-- The vector split of Router.Cluster.Load, specialized to four FP32 words.
private theorem split_four {e : Env Reg (Option Nat × Loc)} {p : Nat} {f : Nat → Option Nat × Loc}
    (hb : e.bytes (.sp .global) (4*4) (4*4) p = some ((List.range (4*4)).map f)) :
    e.elems (.sp .global) 4 4 p =
      some ((List.range 4).map fun i => (List.range 4).map fun j => f (i*4+j)) := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, hg, hb⟩ := hb
  have hj := (Front.mapM_getElem? hb).2
  simp only [Env.elems, hg, Option.bind_eq_bind, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj' => ?_
  rw [List.mem_range] at hi hj'
  have : i*4+j < 4*4 := by omega
  simpa [this,Nat.add_assoc] using hj (i*4+j)

include H

private theorem scalar (t : S.Thread) (a : Tensor) (i m : Nat)
    (hi : i < (calls (t.1.val/3)).length a) (hm : 0 < m) (hd : m ∣ a.width) :
    (S.prog.env t).elems (.sp .global) m 1 ((calls (t.1.val/3)).addr a i) =
      some [arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (a.width*i) m] ∧
    (calls (t.1.val/3)).addr a i < 2^64 := by
  have pos : 0 < a.width := by cases a <;> decide
  have bound : a.width*i + m ≤ (calls (t.1.val/3)).bytes a := by
    refine (Nat.add_le_add_left (Nat.le_of_dvd pos hd) _).trans ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have ptr := ((H.inputs t.1).buffers a).2.1
  have al := Nat.mod_eq_zero_of_dvd (dvd_add (hd.trans ptr) (dvd_mul_of_dvd_left hd i))
  obtain ⟨mem,lt⟩ := H.bytes a t (.inr rfl) hm al bound
  rw [Batch.addr,Env.elems_one,mem]
  exact ⟨rfl,lt⟩

theorem elements_word (t : S.Thread) (a : Tensor) (i : Nat) (hi : i < (calls (t.1.val/3)).length a) :
    (S.prog.env t).elems (.sp .global) a.width 1 ((calls (t.1.val/3)).addr a i) =
      some [arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (a.width*i) a.width] :=
  (H.scalar t a i a.width hi (by cases a <;> decide) dvd_rfl).1

theorem addr_lt64 (t : S.Thread) (a : Tensor) (i : Nat) (hi : i < (calls (t.1.val/3)).length a) :
    (calls (t.1.val/3)).addr a i < 2^64 :=
  (H.scalar t a i a.width hi (by cases a <;> decide) dvd_rfl).2

theorem elements_metadata_low (t : S.Thread) (i : Nat)
    (hi : i < (calls (t.1.val/3)).length .metadata) :
    (S.prog.env t).elems (.sp .global) 4 1 ((calls (t.1.val/3)).addr .metadata i) =
      some [arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t .metadata (8*i) 4] :=
  (H.scalar t .metadata i 4 hi (by decide) (by decide)).1

theorem elements_four (t : S.Thread) (a : Tensor) (i : Nat)
    (ha : a = .target ∨ a = .draft) (hi : i+4 ≤ (calls (t.1.val/3)).length a)
    (hal : 4 ∣ i) :
    (S.prog.env t).elems (.sp .global) 4 4 ((calls (t.1.val/3)).addr a i) =
      some ((List.range 4).map fun j =>
        arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a (4*(i+j)) 4) := by
  have width : a.width = 4 := by rcases ha with rfl|rfl <;> rfl
  have ptr : 16 ∣ (calls (t.1.val/3)).ptr a := by
    rcases ha with rfl|rfl
    · exact (H.inputs t.1).vectors.1
    · exact (H.inputs t.1).vectors.2
  have bound : 4*i + 4*4 ≤ (calls (t.1.val/3)).bytes a := by
    rw [Batch.bytes,width,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hi
  have al : ((calls (t.1.val/3)).ptr a + 4*i) % (4*4) = 0 := by omega
  obtain ⟨mem,_⟩ := H.bytes a t (.inr rfl) (by decide) al bound
  unfold arrayBytes at mem
  rw [Batch.addr,width,split_four mem]
  apply congrArg some
  apply List.map_congr_left
  intro j _
  unfold arrayBytes
  apply List.map_congr_left
  intro k _
  rw [show 4*i+(j*4+k) = 4*(i+j)+k by omega]

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.elements_four
#print axioms Lachesis.SpeculativeTree.History.elements_word
