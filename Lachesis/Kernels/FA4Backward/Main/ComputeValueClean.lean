import Kernels.FA4Backward.Main.ComputeValueChain
import Proofs.Kit.Matrix.Cells

/-! # The only input overlapping a product's outputs is C

In a key or value product, A starts in the packed half of the
preceding 128 columns. Its final cell lies before D. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {t : S.Thread} {x : Mma} {p : Product t}
  {j k i a b d : Nat} {l : Place} {acc : Bool}

theorem out_cell (h : l ∈ outFp t j x) :
    ∃ r c, x.d ≤ c ∧ l = (some t.1.val,.cell (block t+j) r c) := by
  obtain ⟨⟨r,c⟩,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,_,Nat.le_add_right _ _,rfl⟩

def Clean (p : Product t) : Prop :=
  ∀ j k l, l ∈ outFp t j p.x →
  ∀ fp op, (fp,op) ∈ p.inputs k → l ∈ fp → op = .acc

private theorem clean (p : Product t)
    (ra : ∀ j k l, l ∈ outFp t j p.x → l ∉ p.rows k)
    (rb : ∀ j k l, l ∈ outFp t j p.x → l ∉ p.cols k) :
    Clean p := by
  intro j k l mem fp op entry h
  simp only [inputs,List.mem_cons] at entry
  rcases entry with eq|eq|eq|eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (ra j k l mem h).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (rb j 0 l mem h).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (rb j 1 l mem h).elim
  split at eq
  · exact (Prod.mk.inj (List.mem_singleton.mp eq)).2
  simp at eq

private theorem apart {m : Nat} {f : Nat → Nat → Nat → Nat}
    (h : l ∈ outFp t j x) : l ∉ sharedFp t k m f := by
  obtain ⟨r,c,_,rfl⟩ := out_cell h
  intro mem
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
  simp [FA4Causal.sm_eq] at eq

theorem clean_dq : Clean (dq t a i acc) :=
  clean _ (fun _ _ _ h => apart h) (fun _ _ _ h => apart h)

theorem clean_score : Clean (score t a b d i) :=
  clean _ (fun _ _ _ h => apart h) (fun _ _ _ h => apart h)

theorem clean_kv (hi : i < 8) : Clean (kv t a b i acc) := by
  refine clean _ ?_ (fun _ _ _ h => apart h)
  intro j k l hit mem
  obtain ⟨r,c,lo,rfl⟩ := out_cell hit
  change a+128 ≤ c at lo
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
  have ce := (Prod.mk.inj e).2
  rw [ce] at hz
  obtain ⟨_,_,_,up⟩ := cell_rectangle.mp hz
  omega

end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.clean_kv
