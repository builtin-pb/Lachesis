import Kernels.FA4SplitContext.CombineAssemble
import Kernels.FA4SplitContext.CombineScalar
import Kernels.FA4SplitContext.Score

/-! # Interface to the forward arithmetic at the two published addresses -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value greatest greatest_le le_greatest)
open Lachesis.Float (f32)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b h e k : Nat}

def Accurate (H : History c S p f a) : Prop :=
  ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128,
    Moderate c f.ℓ b i h →
    let κ := size c f.ℓ b i h
    let Z := ∑ j ∈ range (c.nk b), weight c f.ℓ b i h j
    let P := fun j => weight c f.ℓ b i h j / Z
    let V := fun j => number c f.ℓ .v (c.k b+j) h e
    let M := max (1/2^104) (greatest (c.nk b) fun j => |V j|)
    let B : ℝ := c.width b (c.count b)
    κ ≤ 2^10 → ∀ s < c.count b, ∃ x o l,
      Once f.ℓ H.X (1,x) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 o ∧
      Once f.ℓ H.X (1,x) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 l ∧
      Error.Piece B κ M Z
        (∑ j ∈ c.piece b (c.count b) s, P j)
        (∑ j ∈ c.piece b (c.count b) s, P j * |V j|)
        (∑ j ∈ c.piece b (c.count b) s, P j * V j) l o

theorem Accurate.words (acc : Accurate H) (hb : b < c.batch) (hi : i < c.nq b)
    (hh : h < 16) (he : e < 128) (m : Moderate c f.ℓ b i h)
    (tk : token c t b = c.q b+i) (hd : head c t b = h) (lane : t.2.2.val%32 = e/4) :
    let κ := size c f.ℓ b i h
    let Z := ∑ j ∈ range (c.nk b), weight c f.ℓ b i h j
    let P := fun j => weight c f.ℓ b i h j / Z
    let V := fun j => number c f.ℓ .v (c.k b+j) h e
    let M := max (1/2^104) (greatest (c.nk b) fun j => |V j|)
    let B : ℝ := c.width b (c.count b)
    let R := expected H t b
    let D := blocks R c p t b
    κ ≤ 2^10 → Pieces c b R (fun s => channel (D.lo s) (D.hi s) e) P V B κ M Z := by
  intro κ Z P V M B R D hk s hs
  obtain ⟨x,o,l,vec,log,bound⟩ := acc b hb i hi h hh e he m hk s hs
  have eq : R.log s = l := by
    change expectedLog H t b s = l
    rw [expectedLog,tk,hd,word_eq log]
  have fit : l < 2^32 := by rw [←word_eq log]; exact word_lt H _
  have addr : c.base .part + 4*c.vector (c.q b+i) h (4*(e/4)) s + 4*(e%4) =
      c.base .part + 4*c.vector (c.q b+i) h e s := by unfold Call.vector; omega
  have out : channel (D.lo s) (D.hi s) e = o := by
    change channel (halves (expectedVector H t b s) 0 % 2^64)
      (halves (expectedVector H t b s) 2 % 2^64) e = o
    rw [channel_words (u:=expectedVector H t b s) (fun _ => word_lt H _),
      expectedVector,tk,hd,lane,addr,word_eq vec]
  dsimp only
  rw [out,Replies.padded,if_pos hs,eq,Nat.mod_eq_of_lt fit]
  exact bound

theorem size_nonneg (H : Host c p f a) (hb : b < c.batch) :
    0 ≤ size c f.ℓ b i h := by
  unfold size
  apply le_trans _ (greatest_le (H.nk_bounds hb).1)
  exact mul_nonneg (Float.f32_pos H.scale_pos).2.le (le_trans (by positivity) (le_max_left _ _))

theorem vector_bound (m : Moderate c f.ℓ b i h) (he : e < 128) :
    max (1/2^104) (greatest (c.nk b) fun j => |number c f.ℓ .v (c.k b+j) h e|) ≤ 2^15 := by
  refine max_le (by norm_num) (le_greatest (by positivity) fun j hj => ?_)
  exact (m .v (by simp) j hj e he).2

end Lachesis.FA4SplitContext.Combine
