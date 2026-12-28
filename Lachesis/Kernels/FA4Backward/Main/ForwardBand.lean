import Kernels.FA4Backward.Main.ForwardInner

/-! # Synchronized prefixes

Restrict a cut to any collection of warps and a per-lane upper bound.
At the bound, lanes of a warp must agree on the number of meetings,
and participating warps of a CTA on the number of inner syncs. There
is no constraint on the number of intervening private actions. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i n : Nat}
  {P : S.Thread → Prop} {f : S.Thread → Nat}

structure Band (D : Setup S) (P : S.Thread → Prop) (f : S.Thread → Nat) : Prop where
  bound : ∀ ⦃t⦄, Active D t → P t → ∀ i < f t, inside D t i
  lanes : ∀ ⦃t u⦄, Active D t → P t → Active D u → SameWarp t u →
    P u ∧ slot D t (f t) = slot D u (f u)
  joint : ∀ ⦃t u b⦄, Active D t → P t → Active D u → block u = block t →
    Seat t b → Seat u b → 1 ≤ b.val ∧ b.val ≤ 4 →
    P u ∧ (marks D t (f t)).length = (marks D u (f u)).length

theorem Band.cut (g : Band D P f) : Cut D (fun t i => P t ∧ i < f t) where
  localize {_ _} h m := g.bound h m.1 _ m.2
  same {t i a p} h m ha hp u hu sw j y x _ _ eq k lt := by
    obtain ⟨role,top⟩ := g.lanes h m.1 hu sw
    refine ⟨role,?_⟩
    by_contra! bad
    have le := slot_mono (D:=D) (t:=u) (le_trans bad lt.le)
    rw [eq,← top] at le
    exact (slot_lt ha hp m.2).not_ge le
  group {t i b} h m st small tag u hu hc su j tg eq := by
    obtain ⟨role,top⟩ := g.joint h m.1 hu hc st su small
    obtain ⟨j',tg',e,sync⟩ := matching st su hc small tag
    obtain rfl := tg.unique tg' (eq.trans e.symm)
    refine ⟨role,?_⟩
    by_contra! bad
    have le := marks_mono (D:=D) (t:=u) bad
    rw [sync,← top] at le
    exact (Marks.lt tag small m.2).not_ge le

theorem Band.advance (g : Band D P f) (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (clear : ∀ ⦃t⦄, Active D t → P t → ∀ i < f t, PollAt D t i →
      ¬Stopped σ D t (pos t) i)
    (h : Active D t) (who : P t) : Passed σ D pos t (f t) :=
  g.cut.passed before emb (fun ⦃_ _⦄ hu m => clear hu m.1 _ m.2) h (fun _ lt => ⟨who,lt⟩)

theorem Passed.less (v : Passed σ D pos t n) (le : i ≤ n) : Passed σ D pos t i :=
  fun j lt => v j (lt.trans_le le)

theorem isolated {b : BarId} (st : Seat t b) (small : 1 ≤ b.val ∧ b.val ≤ 4)
    (hw : 12 ≤ warp t) : False := by
  rcases four_or_eight st small with ⟨_,lt⟩|⟨⟨_,lt⟩,_⟩ <;> omega

theorem together_roles {b : BarId} (st : Seat t b) (su : Seat u b)
    (small : 1 ≤ b.val ∧ b.val ≤ 4) :
    (warp t < 4 ∧ warp u < 4) ∨
      ((4 ≤ warp t ∧ warp t < 12) ∧ 4 ≤ warp u ∧ warp u < 12) := by
  rcases four_or_eight st small with ⟨rfl,lt⟩|⟨hw,other⟩
  · exact .inl ⟨lt,by have high : tid u < 128 := su.high; unfold warp; omega⟩
  rcases four_or_eight su small with ⟨rfl,_⟩|⟨hu,_⟩
  · have hi : tid t < 128 := st.high
    unfold warp at hw
    omega
  exact .inr ⟨hw,hu⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Band.advance
