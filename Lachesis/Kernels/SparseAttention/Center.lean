import Kernels.SparseAttention.Anchor

/-! # Following the common centre across tiles -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 MaxInput)
open _root_.Real (exp log)
noncomputable section

set_option maxRecDepth 4096
local notation "v[" x "]" => value f32 x

def Row.before (w : Row) (t b h : Nat) :=
  if t = 0 then 0xf149f2ca else (w.lane (t-1) b h).center

theorem sentinel :
    -(2:ℝ)^101 ≤ v[0xf149f2ca] ∧ v[0xf149f2ca] ≤ -(2:ℝ)^98 := by
  norm_num [value,Float.Ex.toRat,
    show f32.ex false 0xf149f2ca = .num true 13234890 1 76 from rfl]

namespace Estimate
variable {k : KLaunch} {d : KDecoded} {r g h t b i : Nat} {w : Row} {α T : ℝ}

theorem Anchor.later {c : Nat} (a : Anchor k d r h t α T c) : Anchor k d r h (t+1) α T c := by
  obtain ⟨u,j,hj,i,hi,hz⟩ := a
  exact ⟨u,j,by omega,i,hi,hz⟩

/-- What the lane remembers after n tiles. Before the first selected
position the maximum and centre have distinct initial words. -/
def State (k : KLaunch) (d : KDecoded) (r h n : Nat) (α T : ℝ) (top c : Nat) : Prop :=
  (top = negInf ∧ c = 0xf149f2ca ∧
    ∀ t < n, ∀ j < 64, selected k r (64*t+j) = false) ∨
  ((f32.ex false top).fin = true ∧ Anchor k d r h n α T c)

theorem State.bound {x c : Nat} (a : State k d r h t α T x c) (hu : T ≤ 1024) :
    |v[c]| ≤ 2^101 := by
  rcases a with ⟨-,rfl,-⟩|⟨-,u,-⟩
  · exact abs_le.mpr ⟨sentinel.1,sentinel.2.trans (by norm_num)⟩
  · linarith only [u,hu]

variable (H : Estimate k d r g h w α T)
include H

theorem old_input (ht : t < tiles k r) (hb : b < 2) :
    w.before t b h < 2^32 ∧ (f32.ex false (w.before t b h)).fin = true := by
  unfold Row.before
  split
  · exact ⟨by decide,rfl⟩
  · exact H.row.center H.run (by omega) hb H.head

theorem advance (ht : t < tiles k r) (hb : b < 2) :
    let x := w.lane t b h
    let o := w.before t b h
    v[o] ≤ v[x.center] ∧ (x.center = o ∨ x.center = x.both) := by
  intro x o
  have a := (H.run.1 t ht b hb h H.head).2.2.2.2.2.1
  split at a
  · have ho := H.old_input ht hb
    have m := a.1.maximum (H.row.both_input H.run ht hb H.head) ⟨ho.1,.inl ho.2⟩
    exact ⟨(m.2.2.2 ho.2).2,m.2.1.symm⟩
  · exact ⟨le_of_eq (congrArg (value f32) a.1.symm),.inl a.1⟩

theorem nearby (ht : t < tiles k r) (hb : b < 2)
    (hf : (f32.ex false (w.lane t b h).both).fin = true)
    (ho : |v[w.before t b h]| ≤ 2^101) :
    v[(w.lane t b h).both] ≤ v[(w.lane t b h).center] + 6.1 := by
  have a := H.run.1 t ht b hb h H.head
  have v := a.2.2.2.2.2.1
  split at v
  next =>
    have hx := H.row.both_input H.run ht hb H.head
    have f := H.old_input ht hb
    have g := ((v.1.maximum hx ⟨f.1,.inl f.2⟩).2.2.1 hf).2
    exact g.trans (le_add_of_nonneg_right (by norm_num))
  next hm =>
    rw [v.1]
    refine within hf (H.old_input ht hb).2 ?_ a.2.2.2.2.1 ?_
    · apply (abs_sub _ _).trans
      have u := (H.both_anchor ht hb hf).1
      change |v[(w.lane t b h).both]| + |v[w.before t b h]| ≤ _
      linarith only [u,ho,H.size.2.1]
    · exact fun hcmp => hm (List.any_eq_true.mpr ⟨h,List.mem_range.mpr H.head,hcmp⟩)

theorem included (ht : t < tiles k r) (hb : b < 2) (hi : i < 32)
    (hs : selected k r (64*t+(32*b+i)) = true) :
    (f32.ex false (w.lane t b h).both).fin = true ∧
    v[scale2 k]*v[(w.lane t b h).score i] ≤ v[(w.lane t b h).both] + 0.0001 := by
  obtain ⟨f,u⟩ := (H.peak ht hb).2 i hi hs
  have a := H.run.1 t ht b hb h H.head
  obtain ⟨fb,le⟩ := (a.2.2.1.maximum (H.row.peak H.run ht hb H.head)
    (H.row.peak H.run ht (by omega) H.head)).2.2.1 f
  exact ⟨fb,u.trans (add_le_add_left le _)⟩

end Estimate
end
end Lachesis.SparseAttention
