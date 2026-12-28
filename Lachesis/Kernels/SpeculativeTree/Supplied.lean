import Kernels.SpeculativeTree.FPRounds
import Kernels.SpeculativeTree.CoarseBound
import Kernels.SpeculativeTree.DrawResidual
import Kernels.SpeculativeTree.Sizes
import Kernels.SpeculativeTree.Walk

namespace Lachesis.SpeculativeTree
open Front MeasureTheory
open Lachesis.Float (f32 f32_zero)

namespace Supplied
set_option maxRecDepth 4096

private theorem add_step {a b n : Nat} {C : ℝ} (hc : 0 ≤ C) (hu : C ≤ 2^40)
    (hn : n ≤ 2^21)
    (ha : (f32.ex false a).fin ∧ 0 ≤ value a ∧ value a ≤ 2 * n * C)
    (hb : (f32.ex false b).fin ∧ 0 ≤ value b ∧ value b ≤ C) :
    let z := fp .add a b
    (f32.ex false z).fin ∧ 0 ≤ value z ∧ value z ≤ 2 * ((n+1:Nat):ℝ) * C := by
  have hp : (n:ℝ) ≤ 2^21 := by exact_mod_cast hn
  have hs : value a + value b ≤ 2^24 * C := by
    linarith [ha.2.2, hb.2.2, mul_le_mul_of_nonneg_right hp hc]
  obtain ⟨hf,hz,he⟩ := fp_add_rel ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
    (by linarith)
  refine ⟨hf,hz,?_⟩
  push_cast
  linarith [ha.2.2,hb.2.2,(abs_le.mp he).2]

variable {x : Batch} {k : KLaunch} {b K p : Nat} {δ : ℝ}
  (input : x.Inputs k) (hb : b < x.size) (sampled : Sampling x b K δ)
  (coins : ∀ i ≤ x.nodes, x.coin b i < 0x3f800000)

include input hb sampled coins

private theorem children_eq (hp : p < x.nodes) :
    tryChildren (x.tree b) x.single x.acc (supplied x b) p 0 ((x.tree b).children p) =
    tryChildren (x.tree b) x.single x.acc
      (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))) p 0 ((x.tree b).children p) := by
  have hlen : ((x.tree b).children p).length ≤ 2^21 := by
    obtain ⟨rank,h⟩ := (input.trees b hb).acyclic
    have hs : (((x.tree b).children p).map (x.tree b).token) ⊆ List.range x.vocab := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (h p hp i hi).2.2.2
    have ht := (sampled.distinct p hp).length_le_of_subset hs
    simpa using ht.trans (by simpa using input.chunks.2.2.2 :
      (List.range x.vocab).length ≤ 2^21)
  have hc : (f32.ex false (x.coin b p)).fin :=
    (unsigned_fin ((coins p hp.le).trans (by decide))).1
  have test (s : Nat) (hf : (f32.ex false s).fin) :
      (supplied x b).test p (fp .div s x.acc) =
        (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))).test p (fp .div s x.acc) := by
    rw [sampled.unit.2, div_one_word hf]
    simp only [supplied, ideal, dite_eq_left hp]
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact below_iff hc (by rw [Float.f32_ex_mod]; exact hf)
  have hh : ∀ i ∈ (x.tree b).children p, (x.tree b).token i < x.vocab := by
    obtain ⟨_,h⟩ := (input.trees b hb).acyclic
    exact fun i hi => (h p hp i hi).2.2.2
  generalize (x.tree b).children p = cs at hlen hh ⊢
  suffices ∀ a n : Nat, (f32.ex false a).fin ∧ 0 ≤ value a ∧ value a ≤ 2 * n * (2:ℝ) →
      n + cs.length ≤ 2^21 →
      tryChildren (x.tree b) x.single x.acc (supplied x b) p a cs =
      tryChildren (x.tree b) x.single x.acc
        (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))) p a cs by
    exact this 0 0 ⟨rfl, f32_zero.ge,by rw [show value 0 = 0 from f32_zero]; simp⟩ (by omega)
  clear hlen
  induction cs with
  | nil => intros; rfl
  | cons i cs ih =>
    intro a n ha hn
    have hv := hh i List.mem_cons_self
    have hq := sampled.probabilities p hp _ hv
    have hs := add_step (C := 2) (by norm_num) (by norm_num) (by omega) ha
      ⟨hq.1,hq.2,sampled.prob_le hp hv⟩
    rw [tryChildren,tryChildren]
    dsimp only
    rw [test _ hs.1, ih (fun j hj => hh j (List.mem_cons_of_mem _ hj)) _ _ hs
      (by rw [List.length_cons] at hn; omega)]

private theorem walk_eq (d : Nat) (hp : p < x.nodes) :
    walk (x.tree b) x.single x.acc (supplied x b) d p =
      walk (x.tree b) x.single x.acc (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))) d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [walk,walk,← children_eq input hb sampled coins hp]
    cases e : tryChildren (x.tree b) x.single x.acc (supplied x b) p 0 ((x.tree b).children p) with
    | mk zs c =>
      cases c with
      | none => rfl
      | some i =>
        have hemi := (tryChildren_accept (congrArg Prod.snd e)).1
        obtain ⟨_,h⟩ := (input.trees b hb).acyclic
        dsimp only
        rw [ih (h p hp i hemi).2.1]

omit hb in
private theorem draw_eq {w : Walk} (hw : w.stop < x.nodes) :
    draw (residual (x.tree b) w x.vocab) x.vocab (supplied x b) =
      draw (residual (x.tree b) w x.vocab) x.vocab
        (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))) := by
  let r := residual (x.tree b) w x.vocab
  obtain ⟨hu,pad,hrs,_⟩ := Draw.residual_bounds sampled hw
  have hR : (∑ i ∈ Finset.range x.vocab, value (r i)) ≤ 3/2 :=
    hrs.trans (by linarith [(abs_le.mp (sampled.normalized _ hw)).2,sampled.small])
  have hd := coarse hu pad hR input.chunks.2.2.1 input.width.2.2
  let total := ((List.range x.chunks).scanl (fun a c => fp .add a (chunkSum r c)) 0)[x.chunks]?.getD 0
  have ht : total < 0x7f800000 := (Draw.scan_at r (le_refl x.chunks)).trans_lt (hd.unsigned _ le_rfl)
  have he : (supplied x b).scale total =
      (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))).scale total :=
    mul_real (unsigned_ex ht) ((coins _ le_rfl).trans (by decide))
  unfold total r Batch.chunks at he
  unfold draw
  dsimp only
  rw [he]

end Supplied

/-- The continuous experiment gives exactly the word calculation at the
host's nonnegative FP32 coins in [0,1). No assumption on the generator. -/
theorem supplied_eq_ideal {x : Batch} {k : KLaunch} (input : x.Inputs k) {b K : Nat}
    (hb : b < x.size) {δ : ℝ} (sampled : Sampling x b K δ)
    (coins : ∀ i ≤ x.nodes, x.coin b i < 0x3f800000) :
    emitted x b (supplied x b) =
      emitted x b (ideal (fun i : Fin (x.nodes+1) => value (x.coin b i))) := by
  obtain ⟨_,h⟩ := (input.trees b hb).acyclic
  have hn := input.sizes.2.2.1
  unfold emitted
  dsimp only
  rw [← Supplied.walk_eq input hb sampled coins _ hn, Supplied.draw_eq input sampled coins
    (walk_stop h hn).1]

#print axioms supplied_eq_ideal

end Lachesis.SpeculativeTree
