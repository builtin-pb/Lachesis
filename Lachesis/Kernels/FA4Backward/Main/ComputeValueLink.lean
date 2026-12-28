import Kernels.FA4Backward.Main.ComputeTurn
import Kernels.FA4Backward.Main.WeightsD
import Kernels.FA4Backward.Post.Permute

/-! # From the four register valuations to the actual load answers

The two score registers count down. The statistics count up. The
exponentials crossing the intervening waits are the unrounded words
in the first two valuations, including the model's choice of EX2 bits.
The scale for the second group comes from the first group. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow
open Segment (word word_eq)
open FA4Causal (G Half)
open FA4Causal.V (cellOf halfOf)
open private below source from Kernels.FA4Backward.Post.Convert

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i g j : Nat}
  {x : Nat → Nat} {p : Prob} {y z s : State}

private theorem skipValues {l : List Nat} {f : Nat → Nat} {b : Regs} {r d : Nat}
    (hr : r < d) (hl : l.all (fun a => decide (d ≤ a)) = true) :
    (values l f ++ b).lookup r = b.lookup r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
    rw [values,List.map_cons,List.cons_append,Post.lookup_low (lt_of_lt_of_le hr hl.1)]
    exact ih hl.2

private theorem maskedPair (hg : g < 2) (hj : j < 32) :
    (r2079 D t i x).lookup (1341+48*g-j/2) = some (x (1341+48*g-j/2)) := by
  simp only [r2079,List.cons_append,List.nil_append]
  iterate 3 rw [Post.lookup_low (by omega)]
  exact hit (pair_in hg (by omega)) _ _

theorem Prob.Valid.first (h : p.Valid D t i x) (hj : j < 32) :
    ∃ neg arg, G .neg [Stats.raw false p.a j] neg ∧
      G .fma [bits (x (1341-j/2)) (32*(j%2)) 32,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] (word p.y (1733+8*(j/2)+j%2)) ∧
      Half (word p.y (1733+8*(j/2)+j%2)) (bits (word p.y (1855+j/2)) (16*(j%2)) 16) := by
  have sc : word p.y 1279 = 0x3e0293ee := word_eq h.1 rfl
  have log : word p.y (1694+j) = Stats.raw false p.a j := word_eq h.1 (source _ _ _ hj)
  have val : word p.y (1341-j/2) = x (1341-j/2) := by
    apply word_eq h.1
    rw [r2087,below _ _ _ _ (by omega)]
    exact maskedPair (g:=0) (by decide) hj
  obtain ⟨neg,arg,hn,hf,he,hh⟩ := h.2.1.probability0 sc j hj
  rw [log] at hn
  rw [val] at hf
  exact ⟨neg,arg,hn,hf,he,hh⟩

theorem Prob.Valid.second (h : p.Valid D t i x) (hj : j < 32) :
    ∃ neg arg, G .neg [Stats.raw false p.b j] neg ∧
      G .fma [bits (x (1389-j/2)) (32*(j%2)) 32,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] (word p.z (1909+8*(j/2)+j%2)) ∧
      Half (word p.z (1909+8*(j/2)+j%2)) (bits (word p.z (2031+j/2)) (16*(j%2)) 16) := by
  have sc : word p.z 1729 = word p.y 1729 := word_eq h.2.2.1 rfl
  have packed := sc.trans (h.2.1.scale (word_eq h.1 rfl))
  have log : word p.z (1871+j) = Stats.raw false p.b j := word_eq h.2.2.1 (source _ _ _ hj)
  have val : word p.z (1389-j/2) = x (1389-j/2) := by
    apply word_eq h.2.2.1
    rw [r2229,below _ _ _ _ (by omega),r2221,skipValues (d:=1729) (by omega) (by decide)]
    exact maskedPair (g:=1) (by decide) hj
  obtain ⟨neg,arg,hn,hf,he,hh⟩ := h.2.2.2.probability1 packed j hj
  rw [log] at hn
  rw [val] at hf
  exact ⟨neg,arg,hn,hf,he,hh⟩

private theorem saved (d : Nat) (hj : j < 32) : d+8*(j/2)+j%2 ∈ expCols d := by
  refine List.mem_flatMap.mpr ⟨j/2,List.mem_range.mpr (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem dpBits (d : Nat) (u : Told) (v : Pick) (hd : j/2 ≤ d) :
    bits (dPair d u v (d-j/2)) (32*(j%2)) 32 = Reduce.word u v j % 2^32 := by
  rw [dPair,show d-(d-j/2) = j/2 by omega]
  unfold bits cat
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with a|a
  · rw [a,show 2*(j/2) = j by omega]
    omega
  · rw [a,show 2*(j/2)+1 = j by omega]
    omega

theorem Low.Valid.derivative {r : Low} (h : r.Valid D t i y z) (hj : j < 32)
    (hp : word y (1733+8*(j/2)+j%2) < 2^32) :
    ∃ diff prod,
      G .sub [Reduce.word r.a.read r.a.choice j % 2^32,cellOf (Stats.raw true r.a.dot) j] diff ∧
      G .mul [word y (1733+8*(j/2)+j%2),diff] prod ∧
      Half prod (halfOf (words 2187 r.a.s) j) := by
  have keep : word r.a.s (1733+8*(j/2)+j%2) = word y (1733+8*(j/2)+j%2) := by
    apply word_eq h.2.1
    rw [r2420,below _ _ _ _ (by omega),r2412,skipValues (d:=2105) (by omega) (by decide)]
    simp only [r2392,List.cons_append,List.nil_append]
    iterate 5 rw [Post.lookup_low (by omega)]
    rw [r2358,List.append_assoc,skipValues (d:=1909) (by omega) (by decide)]
    exact hit (saved 1733 hj) _ _
  have dp : word r.a.s (2120-j/2) = dPair 2120 r.a.read r.a.choice (2120-j/2) := by
    apply word_eq h.2.1
    rw [r2420,below _ _ _ _ (by omega)]
    exact hit (l:=halfCols 2105) (List.mem_range'_1.mpr (by omega)) _ _
  have dot : word r.a.s (2121+j/2) = Stats.raw true r.a.dot (j/2) :=
    word_eq h.2.1 (source _ _ _ (by omega : j/2 < 16))
  obtain ⟨diff,prod,sub,mul,cv⟩ := h.2.2.derivative0 j hj (by rw [keep]; exact hp)
  rw [dp,dpBits _ _ _ (by omega),dot] at sub
  rw [keep] at mul
  exact ⟨diff,prod,sub,mul,cv⟩

theorem High.Valid.derivative {r : High} (h : r.Valid D t i z s) (hj : j < 32)
    (hp : word z (1909+8*(j/2)+j%2) < 2^32) :
    ∃ diff prod,
      G .sub [Reduce.word r.a.read r.a.choice j % 2^32,cellOf (Stats.raw true r.a.dot) j] diff ∧
      G .mul [word z (1909+8*(j/2)+j%2),diff] prod ∧
      Half prod (halfOf (words 2359 r.a.s) j) := by
  have keep : word r.a.s (1909+8*(j/2)+j%2) = word z (1909+8*(j/2)+j%2) := by
    apply word_eq h.1
    rw [r2572,below _ _ _ _ (by omega),r2564,skipValues (d:=2277) (by omega) (by decide)]
    simp only [r2544,List.cons_append,List.nil_append]
    iterate 5 rw [Post.lookup_low (by omega)]
    simp only [r2532,List.cons_append,List.nil_append]
    iterate 3 rw [Post.lookup_low (by omega)]
    rw [List.append_assoc,skipValues (d:=2187) (by omega) (by decide)]
    exact hit (saved 1909 hj) _ _
  have dp : word r.a.s (2292-j/2) = dPair 2292 r.a.read r.a.choice (2292-j/2) := by
    apply word_eq h.1
    rw [r2572,below _ _ _ _ (by omega)]
    exact hit (l:=halfCols 2277) (List.mem_range'_1.mpr (by omega)) _ _
  have dot : word r.a.s (2293+j/2) = Stats.raw true r.a.dot (j/2) :=
    word_eq h.1 (source _ _ _ (by omega : j/2 < 16))
  obtain ⟨diff,prod,sub,mul,cv⟩ := h.2.derivative1 j hj (by rw [keep]; exact hp)
  rw [dp,dpBits _ _ _ (by omega),dot] at sub
  rw [keep] at mul
  exact ⟨diff,prod,sub,mul,cv⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Prob.Valid.first
#print axioms Lachesis.Backward.Main.Compute.Prob.Valid.second
#print axioms Lachesis.Backward.Main.Compute.Low.Valid.derivative
#print axioms Lachesis.Backward.Main.Compute.High.Valid.derivative
