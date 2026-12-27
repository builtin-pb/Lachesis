import Kernels.AllReduce.NormPack

/-! # Arithmetic from the decoded register results in a row -/

namespace Lachesis.AllReduce
open Lachesis.Float
set_option maxRecDepth 4096

/-- Put the shuffle replies next to their additions, for either reduction. -/
theorem Replies.folded {V : ℕ → ℕ → ℕ} {a b c : ℕ} (hr : Replies V a b)
    (ha : ∀ l < 32, WarpAdds (V l) a b c) (i : ℕ) (hi : i < 32) :
    Folded ((List.range 32).map (fun l => V l a)) (V i c) := by
  refine folded_of_shuffles (b:=fun l => V l (b+2)) (c:=fun l => V l (b+5))
    (d:=fun l => V l (b+8)) (e:=fun l => V l (b+11)) (f:=fun l => V l c) ?_ ?_ ?_ ?_ ?_ i hi
  · intro l hl; rw [← hr.at16 l hl]; exact (ha l hl).add16
  · intro l hl; rw [← hr.at8 l hl]; exact (ha l hl).add8
  · intro l hl; rw [← hr.at4 l hl]; exact (ha l hl).add4
  · intro l hl; rw [← hr.at2 l hl]; exact (ha l hl).add2
  · intro l hl; rw [← hr.at1 l hl]; exact (ha l hl).add1

namespace NormData
variable {R : ℕ → ℕ}

private def y (R : ℕ → ℕ) (k : ℕ) := R (108 + 6*(k/2) + k%2)
private def w (R : ℕ → ℕ) (k : ℕ) := R (336 + 12*(k/2) + 5*(k%2))

private theorem two {vs : List ℕ} {j p v : ℕ}
    (h : SquarePair R j p v) (s : Squared vs (if j=0 then 0 else R p)) :
    Squared (vs ++ [R (108+6*j),R (109+6*j)]) (R v) := by
  have h₀ : Plus (if j=0 then 0 else R p) (R (141+6*j)) (R (142+6*j)) := by
    have e := h.add0
    split at e <;> split <;> first | contradiction | exact e | exact e.comm
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    (s.snoc h.wide0 h.mul0 h₀).snoc h.wide1 h.mul1 h.add1

private theorem squared (d : NormData R) : Squared ((List.range 8).map (y R)) (R 95) := by
  have s := two d.square0 Squared.nil
  have t := two d.square1 s
  have u := two d.square2 t
  exact two d.square3 u

private theorem width_eq (d : NormScale R) : R 320 = width := by
  have h := d.convert
  rw [d.size] at h
  exact beq_iff_eq.mp (show (R 320 == width) = true from h)

private theorem pair (d : NormData R) (j : ℕ) (hj : j < 4) :
    ResidualPair R j ∧ WeightPair R j ∧ ∃ p v, SquarePair R j p v := by
  interval_cases j
  · exact ⟨d.residual0,d.weight0,_,_,d.square0⟩
  · exact ⟨d.residual1,d.weight1,_,_,d.square1⟩
  · exact ⟨d.residual2,d.weight2,_,_,d.square2⟩
  · exact ⟨d.residual3,d.weight3,_,_,d.square3⟩

private theorem item (d : NormData R) (k : ℕ) (hk : k < 8) :
    PlusHalf (bits (R (96+k/2)) (16*(k%2)) 16) (bits (R (100+k/2)) (16*(k%2)) 16) (y R k) ∧
    Normed (R 278) (y R k) (bits (R (325+k/2)) (16*(k%2)) 16) (w R k) := by
  obtain ⟨r,a,p,v,s⟩ := d.pair (k/2) (by omega)
  have div := d.scale.div
  rw [width_eq d.scale] at div
  have add := d.scale.add
  rw [d.scale.eps] at add
  unfold y w
  rcases show k%2 = 0 ∨ k%2 = 1 by omega with h|h
  · simp only [h,Nat.mul_zero,Nat.add_zero]
    rw [← r.s0,← r.r0,← a.a0]
    have e := a.add0
    rw [d.scale.zero] at e
    exact ⟨r.y0,_,_,_,_,_,_,_,_,div,add,d.scale.rsqrt,a.wide0,e,s.wide0,a.prod0,a.scale0,a.out0⟩
  · rw [h,Nat.mul_one,Nat.mul_one,
      show 108+6*(k/2)+1 = 109+6*(k/2) by omega,
      show 336+12*(k/2)+5 = 341+12*(k/2) by omega,← r.s1,← r.r1,← a.a1]
    have e := a.add1
    rw [d.scale.zero] at e
    exact ⟨r.y1,_,_,_,_,_,_,_,_,div,add,d.scale.rsqrt,a.wide1,e,s.wide1,a.prod1,a.scale1,a.out1⟩

private theorem packed (d : NormData R) (k : ℕ) (hk : k < 8) :
    y R k = bits (R (if k < 4 then 139 else 136)) (16*(k%4)) 16 ∧
    w R k = bits (R (if k < 4 then 388 else 385)) (16*(k%4)) 16 := by
  have hy (i : ℕ) (hi : i < 8) := (d.item i hi).1.lt
  have hw (i : ℕ) (hi : i < 8) : w R i < 2^16 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn⟩ := (d.item i hi).2
    exact hn.lt
  obtain ⟨y0,y1,y2,y3⟩ := d.ylo.bits_eq (hy 0 (by decide)) (hy 1 (by decide)) (hy 2 (by decide)) (hy 3 (by decide))
  obtain ⟨y4,y5,y6,y7⟩ := d.yhi.bits_eq (hy 4 (by decide)) (hy 5 (by decide)) (hy 6 (by decide)) (hy 7 (by decide))
  obtain ⟨w0,w1,w2,w3⟩ := d.wlo.bits_eq (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (hw 3 (by decide))
  obtain ⟨w4,w5,w6,w7⟩ := d.whi.bits_eq (hw 4 (by decide)) (hw 5 (by decide)) (hw 6 (by decide)) (hw 7 (by decide))
  interval_cases k
  · exact ⟨y0,w0⟩
  · exact ⟨y1,w1⟩
  · exact ⟨y2,w2⟩
  · exact ⟨y3,w3⟩
  · exact ⟨y4,w4⟩
  · exact ⟨y5,w5⟩
  · exact ⟨y6,w6⟩
  · exact ⟨y7,w7⟩

end NormData

open NormData in
theorem norm_arithmetic {U : ℕ → ℕ → ℕ} {G : Inputs} {sum : ℕ → ℕ}
    (data : ∀ t < 896, NormData (U t))
    (first : ∀ q < 28, Replies (fun i => U (32*q+i)) 95 280)
    (second : ∀ q < 28, Replies (fun i => U (32*q+i)) 301 305)
    (shared : ∀ t < 896, U t 301 = if t%32 < 28 then U (32*(t%32)) 294 else 0)
    (sums : ∀ t < 896, ∀ k < 8, bits (U t (96+k/2)) (16*(k%2)) 16 = sum (8*t+k))
    (residual : ∀ t < 896, ∀ k < 8, bits (U t (100+k/2)) (16*(k%2)) 16 = G.residual (8*t+k))
    (gamma : ∀ t < 896, ∀ k < 8, bits (U t (325+k/2)) (16*(k%2)) 16 = G.gamma (8*t+k)) :
    ∃ y w : ℕ → ℕ,
      (∀ t < 896, ∀ k < 8, y (8*t+k) = bits (U t (if k < 4 then 139 else 136)) (16*(k%4)) 16 ∧
        w (8*t+k) = bits (U t (if k < 4 then 388 else 385)) (16*(k%4)) 16) ∧
      (∀ h < 7168, PlusHalf (sum h) (G.residual h) (y h)) ∧
      ∀ h < 7168, ∃ s, Power y s ∧ Normed s (y h) (G.gamma h) (w h) := by
  let Y := fun h => y (U (h/8)) (h%8)
  let W := fun h => w (U (h/8)) (h%8)
  have ey (t k : ℕ) (hk : k < 8) : Y (8*t+k) = y (U t) k := by
    unfold Y; rw [show (8*t+k)/8 = t by omega,show (8*t+k)%8 = k by omega]
  have power (t : ℕ) (ht : t < 896) : Power Y (U t 278) := by
    refine ⟨fun i => U i 95,fun i => U (32*i) 294,?_,?_,?_⟩
    · intro i hi
      have h : (List.range 8).map (fun k => Y (8*i+k)) = (List.range 8).map (y (U i)) :=
        List.map_congr_left fun k hk => ey _ _ (List.mem_range.mp hk)
      rw [h]; exact (data i hi).squared
    · intro i hi
      exact (first i hi).folded (fun l hl => (data _ (by omega)).first) 0 (by decide)
    · have h := (second (t/32) (by omega)).folded (fun l hl => (data _ (by omega)).second)
        (t%32) (by omega)
      have eh : (List.range 32).map (fun l => U (32*(t/32)+l) 301) =
          (List.range 32).map (fun l => if l < 28 then U (32*l) 294 else 0) := by
        refine List.map_congr_left fun l hl => ?_
        rw [List.mem_range] at hl
        rw [shared _ (by omega),show (32*(t/32)+l)%32 = l by omega]
      rw [eh,Nat.div_add_mod] at h
      exact h
  have item (h : ℕ) (hh : h < 7168) :
      PlusHalf (sum h) (G.residual h) (Y h) ∧ Normed (U (h/8) 278) (Y h) (G.gamma h) (W h) := by
    have ht : h/8 < 896 := by omega
    have hk : h%8 < 8 := by omega
    have e := (data (h/8) ht).item (h%8) hk
    rw [sums _ ht _ hk,residual _ ht _ hk,gamma _ ht _ hk,Nat.div_add_mod] at e
    exact e
  refine ⟨Y,W,?_,fun h hh => (item h hh).1,fun h hh => ⟨_,power (h/8) (by omega),(item h hh).2⟩⟩
  intro t ht k hk
  rw [ey _ _ hk]
  unfold W
  rw [show (8*t+k)/8 = t by omega,show (8*t+k)%8 = k by omega]
  exact (data t ht).packed k hk

#print axioms norm_arithmetic

end Lachesis.AllReduce
