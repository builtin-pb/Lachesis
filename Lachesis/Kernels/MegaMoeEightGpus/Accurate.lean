import Kernels.MegaMoeEightGpus.Results
import Kernels.MegaMoeEightGpus.NearInterval

/-!
# Accuracy of the eight-GPU layer

`accurate`: under `Work.Clear` each output lies in an interval computed from its row, weights and matrices (`enclosure`),
each expert's by replaying its first product (`Kernels/MegaMoeEightGpus/NearInterval.lean`), and then added in the row's order. The
exact layer is `Work.layer`.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Lachesis.MegaMoeEightGpus
open Front
open Lachesis.Float (f32 bf16 e4m3 e2m1)
open Work (value gate)
open Finset (range)
open MoE
open Lachesis.MegaMoeEightGpus.Near
noncomputable section

def Work.enclosure (W : Work) (h : ℕ) : Interval :=
  MoE.expert W h (groups Inner W.firstSum W.weight) 96

def enclosure (Ws : List Work) (h : ℕ) : Interval :=
  (Ws.foldl (fun (I : Interval) W => I.plus (W.enclosure h)) Interval.zero).narrow

variable {W : Work} {h : ℕ}

/-- `Work.bulk₂`, for which `Clear` leaves room, is at least the mass of each group,
whichever of the local choices is made. -/
private theorem group_room (ht : Small W.type) (hc : W.Clear) (hh : h < 7168) :
    MoE.Room W h (groups Inner W.firstSum W.weight) 96 := by
  let b := fun q => W.w₂Size h q * (|W.mid q| + W.offMid q + W.most q / 2 ^ 13 + 1 / 2 ^ 28)
  have split (n : ℕ) : (∑ c ∈ range n, ∑ i ∈ range 32, b (32 * c + i)) =
      ∑ q ∈ range (32 * n), b q := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
  refine ⟨fun c => ∑ i ∈ range 32, b (32 * c + i), by rw [split]; exact hc.room.2 h hh, ?_⟩
  intro c hc' z hz
  have get (j) (hj : j < 6144) : W.firstSum j = some ((W.firstSum j).getD 0) := by
    obtain ⟨v, hv, _⟩ := first_near ht hc hj
    rw [hv]; rfl
  simp only [groups, Set.mem_ofPred_eq] at hz
  obtain ⟨sc, terms⟩ := inner_near hz (μ := fun i => W.mid (32 * c + i))
    (o := fun i => W.offWide (32 * c + i)) (M := W.most (32 * c)) (fun i hi a ha => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some] at ha
      exact mid_near ht hc (by omega) (get _ (by unfold gate; omega)) (get _ (by unfold gate; omega)) ha)
    (fun i _ => offWide_nonneg _) (fun i hi => le_most hi)
  refine ⟨Finset.sum_le_sum fun i hi => ?_, sc, fun i hi => (terms i hi).1⟩
  have hi := Finset.mem_range.mp hi
  unfold b Work.w₂Size
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (size_nonneg _ _) (scale_pos _).le)
  unfold Work.offMid
  rw [most_eq hi]
  exact (terms i hi).2.2

/-- The expert returns a finite f32 in range for the reduction, and
its bf16 contribution is in its own interval. -/
private def Fits (h : ℕ) (W : Work) (v : ℕ) : Prop :=
  (f32.ex false v).fin = true ∧ |value f32 v| ≤ 2 ^ 100 ∧
  ∀ a, Narrow v a → (W.enclosure h).Contains (value bf16 a)

private theorem expert_fits (ht : Small W.type) (hc : W.Clear) (hh : h < 7168)
    {out : ℕ → Option ℕ} (hg : W.Gives out) : ∃ v, out h = some v ∧ Fits h W v := by
  obtain ⟨mid, hm, ho⟩ := hg
  have ok : ∀ j < 6144, (W.firstSum j).isSome := fun j hj => by
    obtain ⟨_, e, _⟩ := first_near ht hc hj
    rw [e]; rfl
  have mem : ∀ c < 96, mid c ∈ groups Inner W.firstSum W.weight c :=
    fun c hc' => in_groups (by omega) ok (hm c hc')
  obtain ⟨v, ev, hv⟩ := expert_contains W h _ ht (hc.second h hh) (group_room ht hc hh) mem
  exact ⟨v, by rw [ho, ite_eq_left ok]; exact ev, hv⟩

/-- Fold in the very order of the row, including repetitions of an expert. -/
private theorem sum_inside {vs : List ℕ} {s : ℕ} (ha : Added vs s) :
    ∀ {Ws : List Work}, List.Forall₂ (Fits h) Ws vs → Ws.length ≤ 7 →
    (Ws.foldl (fun (I : Interval) W => I.plus (W.enclosure h)) Interval.zero).Contains (value f32 s) ∧
    (f32.ex false s).fin = true ∧ |value f32 s| ≤ 4 ^ Ws.length * 2 ^ 102 := by
  induction ha with
  | nil =>
    intro Ws hw _
    cases hw
    rw [Near.zero_word.2]
    exact ⟨⟨le_rfl, le_rfl⟩, Near.zero_word.1, by simp⟩
  | @snoc vs v s a t _ hn hp ih =>
    intro Ws hw hl
    obtain ⟨Ws, W, rfl, hw, fv, bv, iv⟩ := snoc_of hw
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨isum, fs, bs⟩ := ih hw (by omega)
    obtain ⟨_, _, wa, ea⟩ := Near.narrow hn fv (bv.trans (by norm_num))
    have ba : |value bf16 a| ≤ 2 ^ 101 := by
      have := abs_sub_abs_le_abs_sub (value bf16 a) (value f32 v)
      norm_num at ea bv ⊢; linarith
    obtain ⟨wb, eb, -⟩ := Near.wide wa
    have ib : (W.enclosure h).Contains (value f32 (2 ^ 16 * a)) := by rw [eb]; exact iv a hn
    have upper : (4 : ℝ) ^ Ws.length ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
    have lower : (1 : ℝ) ≤ 4 ^ Ws.length := one_le_pow₀ (by norm_num)
    have tri := abs_add_le (value f32 s) (value bf16 a)
    obtain ⟨it, ft, bt⟩ := isum.plus ib fs (wb.fin o32) hp (by
      rw [eb]; norm_num at bs ba upper ⊢; linarith)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ]
    rw [eb] at bt
    refine ⟨it, ft, ?_⟩
    norm_num at bs ba ⊢; linarith

private theorem summed {Ws : List Work} (hl : Ws.length ≤ 7) (ht : ∀ W ∈ Ws, Small W.type)
    {outs : List (ℕ → Option ℕ)} (hg : List.Forall₂ Work.Gives Ws outs)
    (hc : ∀ W ∈ Ws, W.Clear) (hh : h < 7168) :
    ∃ vs, outs.mapM (· h) = some vs ∧ ∀ s y, Added vs s → Narrow s y →
      (bf16.ex false y).fin = true ∧ (enclosure Ws h).Contains (value bf16 y) := by
  have each : ∃ vs, outs.mapM (· h) = some vs ∧ List.Forall₂ (Fits h) Ws vs := by
    clear hl
    induction hg with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons g _ ih =>
      obtain ⟨v, ev, hv⟩ := expert_fits (ht _ (.head _)) (hc _ (.head _)) hh g
      obtain ⟨vs, es, hs⟩ := ih (fun W hw => ht W (.tail _ hw)) fun W hw => hc W (.tail _ hw)
      exact ⟨v :: vs, by rw [List.mapM_cons, ev, es]; rfl, .cons hv hs⟩
  obtain ⟨vs, es, hs⟩ := each
  refine ⟨vs, es, fun s y ha hn => ?_⟩
  obtain ⟨isum, fs, bs⟩ := sum_inside ha hs hl
  have small : |value f32 s| ≤ 2 ^ 127 := bs.trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hl)
      (by positivity)).trans (by norm_num))
  obtain ⟨_, _, wy, _⟩ := Near.narrow hn fs small
  exact ⟨wy.fin o16, isum.narrow fs small hn⟩

/-- **How far each output is from the exact layer**: under the same `Clear` as the bound in `results`, every call of every
complete run leaves it in an interval that the row, its weights and the matrices fix, so no further off than the interval's farther
end. -/
theorem accurate : ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ C S, Contract C S ds → S.Admits ds → ∀ runs, S.prog.Runs runs → S.prog.Complete runs →
    ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∀ i < n, ∀ h < 7168,
    let Ws := works S C j r i
    (∀ W ∈ Ws, W.Clear) →
    ∃ y, Leaves X (tensor j r .output) (2 * (7168 * i + h)) 2 y ∧ (bf16.ex false y).fin = true ∧
      (enclosure Ws h).Contains (value bf16 y) ∧
      |value bf16 y - Work.layer Ws h| ≤ (enclosure Ws h).error (Work.layer Ws h) := by
  intro ds hd C S hC hS runs hr hc E X hx hX j n hj r hr' i hi h hh Ws hclear
  obtain ⟨outs, hg, out⟩ := ((results ds hd C S hC hS runs hr hc E X hx hX).rows j n hj r hr' i hi).1
  have len : Ws.length ≤ 7 := by
    unfold Ws works
    rw [List.length_cons, List.length_map]
    have := List.length_filter_le (fun p => decide (C.expert j r i p < 384)) (List.range 6)
    rw [List.length_range] at this; omega
  have types : ∀ W ∈ Ws, Small W.type := by
    intro W hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw; exact .inr rfl
  obtain ⟨vs, es, hs⟩ := summed len types hg hclear hh
  obtain ⟨s, y, ha, hn, ends⟩ := out h hh vs es
  obtain ⟨fy, iy⟩ := hs s y ha hn
  exact ⟨y, ends, fy, iy, iy.error_le _⟩
end
end Lachesis.MegaMoeEightGpus
#print axioms Lachesis.MegaMoeEightGpus.accurate
