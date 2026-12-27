import Kernels.AllReduce.TensorRead

/-! # Pairs of consecutive bytes as row inputs and outputs -/

namespace Lachesis.AllReduce
open Front Exec

theorem half_in_word (v i : ℕ) :
    bits (bits v (32*(i/2)) 32) (16*(i%2)) 16 = bits v (16*i) 16 := by
  unfold bits
  rw [bits_mod _ 32 _ 16 (by omega),Nat.div_div_eq_div_mul,← pow_add,
      show 32*(i/2)+16*(i%2)=16*i by omega]

theorem number_of_bytes {P : ℕ → ℕ → Prop} {q v i : ℕ}
    (h : ∀ d < 2, P (2*q+d) (bits v (8*(2*i+d)) 8)) :
    Number P q (bits v (16*i) 16) := by
  refine ⟨Nat.mod_lt _ (by decide),fun d hd => ?_⟩
  have eq : bits v (16*i) 16 / 256^d % 256 = bits v (8*(2*i+d)) 8 := by
    unfold bits
    rw [show 256 = (2:ℕ)^8 from rfl,← pow_mul,bits_mod _ 16 _ 8 (by omega),
      Nat.div_div_eq_div_mul,← pow_add,show 16*i+8*d=8*(2*i+d) by omega]
  rw [eq]
  exact h d hd

namespace History.Tensors
variable {S : Launches} {C : Calls} {H : History S C} (B : H.Tensors)
variable {j r t i q v n o : ℕ} {x : Arr} {e : H.E}

include B in
theorem read_number (h : H.TensorRead j r x o n e) (hv : H.X.rv e = .num v)
    (base : o = 2*q) (i : ℕ) (hi : i < n/2) :
    Number (Finds S C H.X j r x) (q+i) (bits v (16*i) 16) := by
  obtain ⟨u,hu,-,hf⟩ := B.read h
  obtain rfl : u=v := Val.num.inj (hu.symm.trans hv)
  apply number_of_bytes
  intro d hd
  rw [show 2*(q+i)+d = o+(2*i+d) by omega]
  exact hf _ (by omega)

theorem store_number (h : B.store j r x q e) (hv : H.X.wv e = .num (v%2^64))
    (i : ℕ) (hi : i < 4) :
    Number (Gives H.X (norm j r) (C.tensor j r x)) (4*q+i) (bits v (16*i) 16) := by
  have p := (B.facts h).2.1
  apply number_of_bytes
  intro d hd
  have hmem : H.X.In e (byte (C.tensor j r x) (2*(4*q+i)+d)) := p.mem rfl (by omega) (by omega)
  refine ⟨e,(B.output h hmem).2,2*i+d,_,?_,hv,?_⟩
  · rw [p.fp,show 2*(4*q+i)+d = 8*q+(2*i+d) by omega]
    exact globalBytes.get (by omega)
  · exact bits_mod _ _ _ _ (by omega)

/-- A pair of 64-bit stores from each of the 896 threads, for either result. -/
theorem leaves {U : ℕ → ℕ → ℕ} {a c : ℕ} {Y : ℕ → ℕ}
    (written : ∀ i < 896, ∀ d < 2, ∃ e, B.store j r x (2*(896*t+i)+d) e ∧
      H.X.wv e = .num (U i (if d=0 then a else c) % 2^64))
    (packed : ∀ i < 896, ∀ k < 8, Y (8*i+k) = bits (U i (if k < 4 then a else c)) (16*(k%4)) 16) :
    Leaves C H.X j r t x Y := by
  intro h hh
  have hi : h/8 < 896 := by omega
  have hk : h%8 < 8 := by omega
  obtain ⟨e,hs,hv⟩ := written _ hi (h%8/4) (by omega)
  have hs' := B.store_number hs hv (h%8%4) (by omega)
  have hpacked := packed _ hi _ hk
  rw [Nat.div_add_mod] at hpacked
  rw [hpacked,show 7168*t+h=4*(2*(896*t+h/8)+h%8/4)+h%8%4 by omega]
  simpa only [show h%8/4=0 ↔ h%8 < 4 by omega] using hs'

end History.Tensors

#print axioms History.Tensors.unique
#print axioms History.Tensors.once_of_exits
#print axioms History.Tensors.safe
#print axioms History.Tensors.leaves
#print axioms History.Tensors.read_number

end Lachesis.AllReduce
