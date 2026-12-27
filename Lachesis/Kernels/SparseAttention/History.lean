import Kernels.SparseAttention.Center

/-! # The first selected key displaces both sentinels -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 MaxInput)
open Finset (range)
noncomputable section

local notation "v[" x "]" => value f32 x

namespace Estimate

variable {k : KLaunch} {d : KDecoded} {r g h t b : Nat} {w : Row} {α T : ℝ}
variable (H : Estimate k d r g h w α T)
include H

theorem history (ht : t < tiles k r) (hb : b < 2) :
    State k d r (32*g+h) (t+1) α T (w.lane t b h).top (w.lane t b h).center := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let y := if t = 0 then negInf else (w.lane (t-1) b h).top
    have prior : State k d r (32*g+h) t α T y (w.before t b h) := by
      dsimp only [y,Row.before]
      split
      next ht => exact .inl ⟨rfl,rfl,by omega⟩
      next he =>
        have p := ih (t-1) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at p
    have my : MaxInput y := by
      have hw : y < 2^32 := by
        unfold y; split
        · decide
        · exact (H.run.1 (t-1) (by omega) b hb h H.head).2.2.2.1.width
      exact ⟨hw,prior.elim (fun p => .inr p.1) (fun p => .inl p.1)⟩
    have m := H.row.both_input H.run ht hb H.head
    have top := (H.run.1 t ht b hb h H.head).2.2.2.1.maximum my m
    have adv := (H.advance ht hb).2
    rcases m.2 with f|z
    · refine .inr ⟨(top.2.2.2 f).1,?_⟩
      have anc := H.both_anchor ht hb f
      rcases adv with e|e
      · have near := H.nearby ht hb f (prior.bound H.size.2.1)
        rw [e] at near ⊢
        rcases prior with p|p
        · rw [p.2.1] at near
          linarith only [near, (abs_le.mp anc.1).1, sentinel.2, H.size.2.1]
        exact p.2.later
      · rw [e]; exact anc
    · have c : (w.lane t b h).center = w.before t b h := by
        rcases adv with e|e
        · exact e
        have f := (H.row.center H.run ht hb H.head).2
        rw [e,z] at f; contradiction
      rw [c]
      rcases prior with ⟨yp,oc,none⟩|⟨f,prev⟩
      · refine .inl ⟨top.2.1.elim (fun e => e.trans yp) (fun e => e.trans z),oc,?_⟩
        intro q hq j hj
        by_cases e : q < t
        · exact none q e j hj
        have eq : q = t := by omega
        subst q
        apply Bool.eq_false_iff.mpr
        intro hs
        have a := H.included ht (b := j/32) (by omega) (i := j%32) (by omega)
          (by rwa [show 32*(j/32)+j%32 = j by omega])
        have agree : (w.lane t (j/32) h).both = (w.lane t b h).both := by
          have same := H.row.both_eq H.run ht H.head
          rcases (by omega : j/32 = 0 ∨ j/32 = 1) with zz|zz <;>
            rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl <;> rw [zz] <;>
            first | exact same | exact same.symm
        have := a.1
        rw [agree,z] at this; contradiction
      · exact .inr ⟨(top.2.2.1 f).1,prev.later⟩

theorem before_history (ht : t < tiles k r) (hb : b < 2) :
    State k d r (32*g+h) t α T (if t = 0 then negInf else (w.lane (t-1) b h).top)
      (w.before t b h) := by
  cases t with
  | zero => exact .inl ⟨rfl,rfl,by omega⟩
  | succ q => exact H.history (by omega : q < tiles k r) hb

theorem anchored (ht : t < tiles k r) (hb : b < 2)
    (hp : running (keyWeight k d r (32*g+h) α) (t+1) ≠ 0) :
    (f32.ex false (w.lane t b h).top).fin = true ∧
    Anchor k d r (32*g+h) (t+1) α T (w.lane t b h).center := by
  refine (H.history ht hb).resolve_left ?_
  rintro ⟨-,-,none⟩
  apply hp
  exact Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun j hj => by
    simp only [keyWeight,none q (Finset.mem_range.mp hq) j (Finset.mem_range.mp hj),
      Bool.false_eq_true,↓reduceIte]

end Estimate
end
end Lachesis.SparseAttention
