import Kernels.MegaMoe.EpiO8

/-! # Whose number a load or a copy of the epilogue reads -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
variable {c o : Nat} {e e' x : W.E} {t t' : Thread k} {i i' p p' kd kd' r r' : Nat} {a a' : Int}

/-- What is read before the farewell is not from after it. -/
def OldFirst (W : World k d C) : Prop := ∀ {x e : W.E} {c o : Nat}, W.H.rf x (sm c o) e → Old W e → o < 65536 → ¬W.H.IsInit x → Old W x

/-- **The earlier of two uses comes first**, one of them a store. -/
theorem prec (U : Epi.Use W c o e t i p kd r a) (U' : Epi.Use W c o e' t' i' p' kd' r' a') (hw : puts kd = true ∨ puts kd' = true) (h : tk W t i < tk W t' i' ∨ tk W t i = tk W t' i' ∧ a < a') : W.H.Cause e e' := by
  have h' : tk W t i < tk W t' i' ∨ tk W t i = tk W t' i' ∧ (wp t' - 8) / 4 = (wp t - 8) / 4 ∧ a < a' := h.imp id fun ⟨h1, h2⟩ => ⟨h1, (U.one_kind U' h1).2.symm, h2⟩
  by_cases k1 : kd < 7
  · by_cases k2 : kd' < 7
    · obtain ⟨_, _, g1, g2, g3⟩ := U.ordinary k1
      obtain ⟨_, _, g1', g2', g3'⟩ := U'.ordinary k2
      exact W.ha.base_cause (later_in g1 g1' (U.cta.trans U'.cta.symm) U'.warp U.warp (by rw [U.pc]; exact U.seg) (by rw [U'.pc]; exact U'.seg) (by rw [U.pc]; exact U.facts.2.2.2.2.1) (by rw [U.pc]; exact U.facts.2.2.2.2.2.1) g2 g2' h') g3 g3'
    · obtain rfl := U'.kind7 k2
      exact U.into_copy U' (hw.resolve_right (by decide)) h'
  · obtain rfl := U.kind7 k1
    exact U'.out_of_copy U (hw.resolve_left (by decide)) (h'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩)

theorem from_old (late : OldFirst W) (U : Epi.Use W c o e t i p kd r a) (hrf : W.H.rf x (sm c o) e) (hi : ¬W.H.IsInit x) : (∀ t i, W.Of x t i → cnt (W.st t) 5430 i = 0) ∨ 37888 ≤ o := by
  by_cases ho : o < 65536
  · left
    obtain ⟨t', i', h1, h2⟩ := late hrf ⟨t, i, U.of, U.old.1⟩ ho hi
    intro t2 i2 h3
    obtain ⟨rfl, rfl⟩ := of_one h1 h3; exact h2
  · right; omega

/-- **What a read of the epilogue's own bytes gets was stored in the same task, one barrier before.** -/
theorem source (TN : Totals W N) (late : OldFirst W) (U : Epi.Use W c o e t i p kd r a) (hr : puts kd = false) (hrf : W.H.rf x (sm c o) e) :
    ∃ (u : Thread k) (j p' kd' r' : Nat), Epi.Use W c o x u j p' kd' r' (a - 1) ∧ puts kd' = true ∧ tk W u j = tk W t i := by
  obtain ⟨hwx, -, hlx, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨y, u, j, p', kd', r', V, h1, h2⟩ := U.fed TN hr
  have hwy := V.writes.2 h1
  have hye : W.H.Cause y e := prec V U (.inl h1) (.inr ⟨h2, by omega⟩)
  have ney : y ≠ e := by rintro rfl; have := U.writes.1 hwy; rw [hr] at this; cases this
  have hi : ¬W.H.IsInit x := fun hi => W.ha.no_read_init hrf hi hwy V.on (of_not_init V.of) ney hye
  have ho : Ours o := by
    have := U.kind
    by_cases k7 : kd < 7
    · have := (U.tells k7).2.2; unfold Ours; split at this <;> omega
    · obtain rfl := U.kind7 k7
      have := (U.cp rfl).1; have := U.warp; unfold Ours; have h2 : r < 2 := U.kind.2; omega
  obtain ⟨u', j', q, kx, rx, ax, X⟩ := use_of TN hlx hi (.inr hwx) ho (from_old late U hrf hi)
  have hx := X.writes.1 hwx
  by_cases hxy : x = y
  · subst hxy; exact ⟨u, j, p', kd', r', V, h1, h2⟩
  have hco := W.ha.co_of_cause_rf hrf hwy V.on (Ne.symm hxy) ney hye
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  have par : tk W u' j' = tk W u j → ax % 2 = (a - 1) % 2 := fun ht => by
    have e1 := X.facts.2.2.2.1
    have e2 := V.facts.2.2.2.1
    obtain ⟨_, t1⟩ := (X.tells (pk _ X.kind.1 hx)).1 hx
    obtain ⟨_, t2⟩ := (V.tells (pk _ V.kind.1 h1)).1 h1
    rw [(X.one_kind V ht).1, t2] at t1
    have hk : kd' = kx := (Prod.mk.inj t1).1
    rw [e1, ← hk, e2]
  have key : ¬(tk W u j < tk W u' j' ∨ tk W u j = tk W u' j' ∧ a - 1 < ax) ∧ ¬(tk W u' j' < tk W u j ∨ tk W u' j' = tk W u j ∧ ax < a - 1) := by
    constructor
    · intro h
      -- then it is after the read
      have : W.H.Cause e x := by
        refine prec U X (.inr hx) ?_
        rcases h with h | ⟨h, h3⟩
        · exact .inl (by omega)
        · have := par h.symm
          exact .inr ⟨by omega, by omega⟩
      exact W.ha.not_cause_rf hrf this
    · intro h
      have := prec X V (.inl hx) h
      exact W.ha.cohCause y x (.inr (.inl hco)) this
  have ht : tk W u' j' = tk W u j := by omega
  have := par ht
  exact ⟨u', j', q, kx, rx, by rw [show a - 1 = ax by omega]; exact X, hx, by omega⟩
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.source
