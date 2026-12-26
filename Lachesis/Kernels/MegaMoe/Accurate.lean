import Kernels.MegaMoe.Results
import Kernels.MegaMoeEightGpus.NearInterval

/-!
# Accuracy of the single-GPU layer

`accurate`: where `HasRoom` holds, each output lies in an interval computed from its row, its weight and the matrices (`enclosure`), and so within
a stated distance of the exact layer. To compute it, the row's first product is replayed bit for bit in the tensor cores'
arithmetic; what the approximate instructions leave open is ranged over (`Kernels/MegaMoeEightGpus/NearInterval.lean`).
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Lachesis.MegaMoe
open Front
open Lachesis.Float (f32 bf16 e4m3)
open MegaMoeEightGpus (Work)
open MegaMoeEightGpus.Work (value silu)
open MegaMoeEightGpus.Near
open Finset (range)
open MoE
noncomputable section

/-- The inputs to this row's two products, using the same units for
the numbers and scales as the eight-GPU layer. -/
def inputs (k : KLaunch) (d : KDecoded) (C : Call) (i : ℕ) : Work where
  type := e4m3
  row j := byte k d (inBuffer k 155611392 + 2048 * i + j)
  rowScale c := byte k d (inBuffer k 191000832 + 4 * (16 * i + c / 4) + c % 4)
  weight := number k d (inBuffer k 192244992 + 4 * i)
  first := entry k d C (Arr.first.addr k) 4096 (C.expert i)
  firstScale := entryScale k d (Arr.firstScale.addr k) 4096 (C.expert i)
  second := entry k d C (Arr.second.addr k) 2048 (C.expert i)
  secondScale := entryScale k d (Arr.secondScale.addr k) 2048 (C.expert i)

/-- The exact layer: the formula of `Layer.lean` over the reals, from the FP8 numbers and scales as they are given. This
activation has no clamp. -/
def exactLayer (W : Work) (h : ℕ) : ℝ :=
  let first := fun j => ∑ q ∈ range 2048, W.w₁ j q * W.x q
  ∑ q ∈ range 2048, W.w₂ h q *
    (W.w * silu (first (Work.gate q)) * first (Work.gate q + 8))

variable (k : KLaunch) (d : KDecoded) (C : Call) (i h : ℕ)

/-- Finite inputs and room in the first product and in every locally
possible second product. All tests are on the row, its weight and the matrices. -/
structure HasRoom : Prop where
  weight : (f32.ex false (inputs k d C i).weight).fin = true
  row : ∀ q < 2048, (e4m3.ex false ((inputs k d C i).row q)).fin = true ∧
    (inputs k d C i).rowScale (q / 32) < 255
  first : ∀ j < 4096, ∀ q < 2048, (e4m3.ex false ((inputs k d C i).first j q)).fin = true ∧
    (inputs k d C i).firstScale j (q / 32) < 255
  room : ∀ j < 4096, (∑ q ∈ range 2048, (inputs k d C i).w₁Size j q * (inputs k d C i).xSize q) ≤ 2 ^ 100
  second : ∀ q < 2048, (e4m3.ex false ((inputs k d C i).second h q)).fin = true ∧
    (inputs k d C i).secondScale h (q / 32) < 255
  hidden : Room (inputs k d C i) h
    (groups Inner (firstSum k d C (C.expert i) i) (inputs k d C i).weight) 64

def enclosure : Interval :=
  let W := inputs k d C i
  let R := groups Inner (firstSum k d C (C.expert i) i) W.weight
  if C.expert i < 16 then (Interval.zero.plus (expert W h R 64)).narrow else Interval.zero

variable {k d C i h}

/-- A widening here is exact. `widen_shift` supplies the result, and
finiteness rules out multiple answers. -/
private theorem widened {a b : ℕ} (h : Widen a b) {s : Bool} {c : ℕ} (wa : Word bf16 a s c)
    (ha : |value bf16 a| ≤ 2 ^ 127) : b = 2 ^ 16 * a := by
  have small : a < 2 ^ 16 := by
    have e : a = (if s then 2 ^ 15 else 0) + c := wa.2
    have := wa.1
    rw [max16.1] at this
    split at e <;> omega
  have h' := Num.widen_shift small
  obtain ⟨s', n, q, ex⟩ := numbered (wa.fin o16)
  unfold value at ha
  rw [ex] at ha
  obtain ⟨_, _, hr, _⟩ := rounded (.inl rfl) s' (by decide) ha
  simp [Widen, AluOp.gives, AluOp.unspec, AluOp.apply, AluOp.lanes, CvtSrc.ex, cvtFtz, ex, hr] at h h'
  rw [mul_comm]; exact h.trans h'.symm

private theorem rounded_inside {v y : ℕ} {I : Interval}
    (fv : (f32.ex false v).fin = true) (bv : |value f32 v| ≤ 2 ^ 100)
    (ok : ∀ b, MegaMoeEightGpus.Narrow v b → I.Contains (value bf16 b)) (hy : Rounded v y) :
    (bf16.ex false y).fin = true ∧ (Interval.zero.plus I).narrow.Contains (value bf16 y) := by
  obtain ⟨a, b, t, ha, hb, ht, hn⟩ := hy
  obtain ⟨_, _, wa, ea⟩ := narrow ha fv (bv.trans (by norm_num))
  have ba : |value bf16 a| ≤ 2 ^ 101 := by
    have := abs_sub_abs_le_abs_sub (value bf16 a) (value f32 v)
    norm_num at ea bv ⊢; linarith
  obtain rfl := widened hb wa (ba.trans (by norm_num))
  obtain ⟨wb, eb, -⟩ := MegaMoeEightGpus.Near.wide wa
  have ib : I.Contains (value f32 (2 ^ 16 * a)) := by rw [eb]; exact ok a ha
  have iz : Interval.zero.Contains (value f32 0) := by rw [MegaMoeEightGpus.Near.zero_word.2]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨it, ft, bt⟩ := iz.plus ib MegaMoeEightGpus.Near.zero_word.1 (wb.fin o32) ht
    (by rw [MegaMoeEightGpus.Near.zero_word.2, zero_add, eb]; exact ba.trans (by norm_num))
  rw [MegaMoeEightGpus.Near.zero_word.2, zero_add, eb] at bt
  have room : |value f32 t| ≤ 2 ^ 127 := by norm_num at ba ⊢; linarith
  obtain ⟨_, _, wy, _⟩ := narrow hn ft room
  exact ⟨wy.fin o16, it.narrow ft room hn⟩

/-- **How far each output is from the exact layer**: where `HasRoom` holds, every complete execution of every
launch that the contract admits leaves it in an interval that the row, its weight and the matrices fix, so no further off
than the interval's farther end. Padding needs nothing: it is zero, and so are its interval and its target. -/
theorem accurate : ∀ d, decodeKernelText text = .ok d → ∀ k C, Contract k C → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E),
    (k.prog d).Executes runs X → X.Admitted → ∀ i < rows k, ∀ h < 2048,
    (C.expert i < 16 → HasRoom k d C i h) →
    let target := if C.expert i < 16 then exactLayer (inputs k d C i) h else 0
    ∃ y, Ends k X (Arr.output.addr k + 2 * (2048 * i + h)) 2 y ∧ (bf16.ex false y).fin = true ∧
      (enclosure k d C i h).Contains (value bf16 y) ∧
      |value bf16 y - target| ≤ (enclosure k d C i h).error target := by
  intro d hd k C hC ha runs hr hc E X hx hX i hi h hh room target
  have row := (results d hd k C hC ha runs hr hc E X hx hX).1 i hi
  suffices ∃ y, Ends k X (Arr.output.addr k + 2 * (2048 * i + h)) 2 y ∧
      (bf16.ex false y).fin = true ∧ (enclosure k d C i h).Contains (value bf16 y) by
    obtain ⟨y, he, fy, hy⟩ := this
    exact ⟨y, he, fy, hy, hy.error_le target⟩
  unfold Row at row
  by_cases active : C.expert i < 16
  · rw [ite_eq_left active] at row
    obtain ⟨mid, hm, out⟩ := row
    have H := room active
    let W := inputs k d C i
    let first := firstSum k d C (C.expert i) i
    have ok : ∀ j < 4096, (first j).isSome := by
      intro j hj
      obtain ⟨v, ev, _⟩ := product_near (t := e4m3) (.inl rfl) (K := 64)
        (w := W.first j) (wS := W.firstScale j) (x := W.row) (xS := W.rowScale)
        (H.first j hj) H.row le_rfl (H.room j hj)
      exact Option.isSome_iff_exists.mpr ⟨v, ev⟩
    let R := groups Inner first W.weight
    have mem : ∀ c < 64, mid c ∈ R c := fun c hc => in_groups (by omega) ok (hm c hc)
    obtain ⟨v, ev, fv, bv, iv⟩ := expert_contains W h R (.inl rfl) H.second H.hidden mem
    obtain ⟨y, hy, ends⟩ := out h hh v ok ev
    obtain ⟨fy, iy⟩ := rounded_inside fv bv iv hy
    exact ⟨y, ends, fy, by unfold enclosure; rw [ite_eq_left active]; exact iy⟩
  · rw [ite_eq_right active] at row
    refine ⟨0, row h hh, rfl, ?_⟩
    have z : value bf16 0 = 0 := by
      unfold value
      rw [show bf16.ex false 0 = Float.Ex.num false 0 1 (-133) from rfl]
      simp [Float.Ex.toRat]
    unfold enclosure
    rw [ite_eq_right active, z]
    exact ⟨le_rfl, le_rfl⟩

end
end Lachesis.MegaMoe
#print axioms Lachesis.MoE.Interval.Contains.factor_two
#print axioms Lachesis.MegaMoe.accurate
