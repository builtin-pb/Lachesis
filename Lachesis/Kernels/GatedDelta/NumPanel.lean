import Kernels.GatedDelta.NumSteps
import Kernels.GatedDelta.NumChunk
import Kernels.GatedDelta.NumTensor

/-! # A panel of numbers, kept element by element, is one number -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Slice (desc shCells)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {T s b : Nat}

/-- A slice of a slice. -/
theorem bits_bits {v x y b m : Nat} (h : y + b ≤ m) : bits (bits v x m) y b = bits v (x+y) b := by
  unfold bits; rw [bits_mod' _ _ _ _ h,Nat.div_div_eq_div_mul,← pow_add]
where
  bits_mod' (u m y b : Nat) (h : y + b ≤ m) : u % 2^m / 2^y % 2^b = u / 2^y % 2^b := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    by_cases hj : j < b
    · simp [hj,show j + y < m by omega]
    · simp [hj]

/-- The words behind one another are one number. -/
theorem words_bits {b : Nat} : ∀ {ws : List Nat}, (∀ w ∈ ws, w < 2^b) → ∀ {i w : Nat}, ws[i]? = some w → bits (ws.foldr (fun w acc => w + 2^b*acc) 0) (b*i) b = w
  | [], _, _, _, h => by simp at h
  | x :: ws, lt, i, w, h => by
    have hx := lt x (.head _)
    rw [List.foldr_cons]
    cases i with
    | zero => cases h; unfold bits; rw [Nat.mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [← words_bits (fun w hw => lt w (.tail _ hw)) (by simpa using h : ws[i]? = some w)]
      unfold bits
      rw [show b*(i+1) = b + b*i by ring,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx,Nat.zero_add]

namespace Scene

theorem Kept.empty : σ.Kept [] T 0 := ⟨by simp [span],by simp⟩

/-- Blocks of `s` bits behind one another. -/
theorem Kept.join {f : Nat → List Loc} {v : Nat → Nat} : ∀ {m : Nat}, (∀ i < m, σ.Kept (f i) T (v i)) → (∀ i < m, span H (f i) = s) → (∀ i < m, ∀ l ∈ f i, (H.X.space l).bits = b) →
    ∃ V, σ.Kept ((List.range m).flatMap f) T V ∧ span H ((List.range m).flatMap f) = s*m ∧ ∀ i < m, bits V (s*i) s = v i
  | 0, _, _, _ => ⟨0,Kept.empty,by simp [span],by simp⟩
  | m+1, K, hs, hb => by
    obtain ⟨V,K',e,h⟩ := Kept.join (m := m) (fun i hi => K i (by omega)) (fun i hi => hs i (by omega)) fun i hi => hb i (by omega)
    have ef : (List.range (m+1)).flatMap f = (List.range m).flatMap f ++ f m := by rw [List.range_succ,List.flatMap_append]; simp
    rw [ef]
    have lt := K'.1
    have lt' := (K m (by omega)).1
    rw [e] at lt; rw [hs m (by omega)] at lt'
    refine ⟨_,K'.append (K m (by omega)) (b := b) (fun l hl => by obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp hl; exact hb i (by have := List.mem_range.mp hi; omega) l hl) (hb m (by omega)),
      by rw [span_append,e,hs m (by omega)]; ring,fun i hi => ?_⟩
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | rfl
    · rw [← h i g,← Nat.mod_eq_of_lt lt]
      conv_rhs => rw [Nat.mod_eq_of_lt lt]
      rw [Nat.mod_eq_of_lt lt,← bits_mod (K := s*m) (v := V + _) (by have := Nat.mul_le_mul_left s g; rw [Nat.mul_succ] at this; exact this),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    · unfold bits; rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt lt,Nat.zero_add,Nat.mod_eq_of_lt lt']

/-- Rows of blocks. -/
theorem Kept.grid {f : Nat → Nat → List Loc} {v : Nat → Nat → Nat} {m n : Nat} (K : ∀ i < m, ∀ j < n, σ.Kept (f i j) T (v i j)) (hs : ∀ i < m, ∀ j < n, span H (f i j) = s)
    (hb : ∀ i < m, ∀ j < n, ∀ l ∈ f i j, (H.X.space l).bits = b) :
    ∃ V, σ.Kept ((List.range m).flatMap fun i => (List.range n).flatMap (f i)) T V ∧ ∀ i < m, ∀ j < n, bits V (s*(n*i+j)) s = v i j := by
  have row (i : Nat) (hi : i < m) := Kept.join (K i hi) (hs i hi) (hb i hi)
  choose! W h1 h2 h3 using row
  obtain ⟨V,K',-,h⟩ := Kept.join h1 h2 fun i hi l hl => by obtain ⟨j,hj,hl⟩ := List.mem_flatMap.mp hl; exact hb i hi j (List.mem_range.mp hj) l hl
  refine ⟨V,K',fun i hi j hj => ?_⟩
  rw [← h3 i hi j hj,← h i hi,bits_bits (by have := Nat.mul_le_mul_left s (show j+1 ≤ n from hj); rw [Nat.mul_succ] at this; exact this)]
  congr 1; ring

/-- One of the places. -/
theorem Kept.one {fp : List Loc} {v i : Nat} {l : Loc} (K : σ.Kept fp T v) (h : fp[i]? = some l) : σ.Kept [l] T (bits v ((H.X.space l).bits*i) (H.X.space l).bits) := by
  refine ⟨by unfold bits; simpa [span] using Nat.mod_lt _ (Nat.two_pow_pos _),fun j l' hj => ?_⟩
  cases j with
  | zero => cases hj; have := K.2 i l h; rwa [Nat.mul_zero,bits_bits (by omega),Nat.add_zero]
  | succ j => simp at hj

/-! ## The operands of a product -/

theorem cell_bits {r o : Nat} : ∀ l ∈ [Loc.cell c r o], (H.X.space l).bits = 32 := fun l hl => by obtain rfl := List.mem_singleton.mp hl; rw [H.graph.space]; rfl

set_option maxRecDepth 4096 in
/-- **A panel in shared memory**, its element `(r, y)` being `a r y`. -/
theorem shared {o : Nat} {tr : Bool} {a : Nat → Nat → Nat} (K : ∀ r < if tr then 128 else 64, ∀ y < 16, σ.Kept (bytes c 2 ((desc tr o).address tr 2 r y - 1024)) T (a r y)) (ge : ∀ r < if tr then 128 else 64, ∀ y < 16, 1024 ≤ (desc tr o).address tr 2 r y) :
    ∃ V, σ.Kept (shCells c o tr) T V ∧ ∀ r < if tr then 128 else 64, ∀ y < 16, bits V (16*(16*r+y)) 16 = a r y := by
  obtain ⟨V,h1,h2⟩ := Kept.grid (f := fun r y => bytes c 2 ((desc tr o).address tr 2 r y - 1024)) K (s := 16) (fun _ _ _ _ => bytes_span) (fun _ _ _ _ => bytes_bits)
  refine ⟨V,?_,h2⟩
  have e : shCells c o tr = (List.range (if tr then 128 else 64)).flatMap fun r => (List.range 16).flatMap fun y => bytes c 2 ((desc tr o).address tr 2 r y - 1024) := by
    unfold shCells
    refine List.flatMap_congr fun r hr => List.flatMap_congr fun y hy => List.map_congr_left fun i _ => ?_
    have := ge r (List.mem_range.mp hr) y (List.mem_range.mp hy)
    generalize (desc tr o).address tr 2 r y = A at this ⊢
    rw [show A + i - 1024 = A - 1024 + i by omega]
  rw [e]; exact h1

/-- **A panel in Tensor Memory**, two elements in a cell. -/
theorem tensor {o : Nat} {a : Nat → Nat → Nat} (K : ∀ r < 128, ∀ y < 8, σ.Kept [.cell c r (o+y)] T (State.two (a r (2*y)) (a r (2*y+1)))) (lt : ∀ r < 128, ∀ y < 16, a r y < 2^16) :
    ∃ V, σ.Kept (rectangle c o 128 8) T V ∧ ∀ r < 128, ∀ y < 16, bits V (16*(16*r+y)) 16 = a r y := by
  obtain ⟨V,h1,h2⟩ := Kept.grid (f := fun r y => [Loc.cell c r (o+y)]) K (s := 32) (fun _ _ _ _ => span_cell) (fun _ _ _ _ => cell_bits)
  refine ⟨V,?_,fun r hr y hy => ?_⟩
  · convert h1 using 1
    unfold rectangle
    exact List.flatMap_congr fun r _ => List.map_eq_flatMap
  · have := h2 r hr (y/2) (by omega)
    have h := congrArg (fun v => bits v (16*(y%2)) 16) this
    rw [bits_bits (by omega),show 32*(8*r+y/2) + 16*(y%2) = 16*(16*r+y) by omega] at h
    rw [h]
    have a0 := lt r hr (2*(y/2)) (by omega)
    have a1 := lt r hr (2*(y/2)+1) (by omega)
    unfold State.two bits
    rcases Nat.mod_two_eq_zero_or_one y with e | e
    · rw [e,show a r y = a r (2*(y/2)) by congr 1; omega]; omega
    · rw [e,show a r y = a r (2*(y/2)+1) by congr 1; omega]; omega

/-- What a product adds to. -/
theorem summand {y : Slice} {a : Nat → Nat → Nat} (K : ∀ r < y.shape.id.m, ∀ j < y.shape.id.n, σ.Kept [.cell c (y.op.dRow r) (y.dst+j)] T (a r j)) :
    ∃ V, σ.Kept (y.dCells c) T V ∧ ∀ r < y.shape.id.m, ∀ j < y.shape.id.n, bits V (32*(y.shape.id.n*r+j)) 32 = a r j := by
  obtain ⟨V,h1,h2⟩ := Kept.grid (f := fun r j => [Loc.cell c (y.op.dRow r) (y.dst+j)]) K (s := 32) (fun _ _ _ _ => span_cell) (fun _ _ _ _ => cell_bits)
  refine ⟨V,?_,h2⟩
  convert h1 using 1
  unfold Slice.dCells
  exact List.flatMap_congr fun r _ => List.map_eq_flatMap

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.shared
#print axioms Lachesis.GatedDelta.Scene.tensor
#print axioms Lachesis.GatedDelta.Scene.summand
