import Kernels.FA4SplitContext.CombineAccurate

/-! # Scalars and padded words of one request

Keys beyond the request are masked before normalization. The edited
V map stops at the request boundary and fills later rows with zero.
No bound on a neighboring request is needed. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value charge greatest greatest_le abs_le_charge)
open Lachesis.Float (bf16 f32)

noncomputable def score (c : Call) (k : KLaunch) (b i h j : Nat) :=
  value f32 (k.arg 12) * ∑ d ∈ range 192, number c k .q (c.q b+i) h d *
    number c k .k (c.k b+j) h d

noncomputable def column (c : Call) (k : KLaunch) (b h e j : Nat) :=
  if j < c.nk b then input c k .v (c.k b+j) h e else 0

def low (c : Call) (b s : Nat) := s*c.width b (c.count b)
def high (c : Call) (b s : Nat) := min (low c b s + c.width b (c.count b)) (c.n b)
def stop (c : Call) (b s : Nat) := min (c.nk b) (64*(low c b s + c.width b (c.count b)))

variable {c : Call} {p f a : Launched} {b i h e s j : Nat}

theorem interval (c : Call) (b s : Nat) :
    c.piece b (c.count b) s = Ico (64*low c b s) (stop c b s) := by
  have left (w : Nat) : s*(64*w) = 64*(s*w) := by ring
  have right (w : Nat) : (s+1)*(64*w) = 64*(s*w+w) := by ring
  simp only [Call.piece,stop,low,left,right]

theorem limits (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b) :
    let lo := low c b s
    let hi := high c b s
    lo < hi ∧ hi-lo ≤ c.width b (c.count b) ∧
      64*(hi-1) < stop c b s ∧ stop c b s ≤ 64*(hi-1)+64 ∧
      ∀ j < hi-lo, ∀ m < 64, 64*(hi-1-j)+m < stop c b s ↔ 64*(hi-1-j)+m < c.nk b := by
  have run : low c b s < high c b s := (H.block_bounds hb hs).2.2.2.2.2.1
  unfold high at run ⊢
  unfold Call.n at run ⊢
  unfold stop
  dsimp only
  refine ⟨run,by omega,by omega,by omega,?_⟩
  intro j hj m hm
  omega

theorem score_le (H : Host c p f a) (hj : j < c.nk b) :
    score c f.ℓ b i h j ≤ size c f.ℓ b i h := by
  unfold score size
  refine le_trans ?_ (greatest_le hj)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) (Float.f32_pos H.scale_pos).2.le
  apply sum_le_sum
  intro d _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul (abs_le_charge _) (abs_le_charge _) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_le_charge _))

theorem column_bound (m : Moderate c f.ℓ b i h) (he : e < 128) (j : Nat) :
    let M := max (1/2^104) (greatest (c.nk b) fun j => |number c f.ℓ .v (c.k b+j) h e|)
    (bf16.ex false (column c f.ℓ b h e j)).fin ∧ |value bf16 (column c f.ℓ b h e j)| ≤ M := by
  intro M
  rw [column]
  split
  · next hj =>
      exact ⟨(m .v (by simp) j hj e he).1,
        le_trans (greatest_le (f:=fun j => |number c f.ℓ .v (c.k b+j) h e|) hj) (le_max_right _ _)⟩
  refine ⟨rfl,?_⟩
  rw [FA4Causal.value_bf,abs_zero]
  exact le_trans (by positivity) (le_max_left _ _)

end Lachesis.FA4SplitContext.Partial
