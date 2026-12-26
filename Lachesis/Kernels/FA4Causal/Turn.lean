import Kernels.FA4Causal.Data
import Proofs.Kit.ByLocation
import Proofs.Kit.Matrix.Data

/-! # A byte written and read in turns -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Byte `p` of block `c`'s shared array is written in even turns and read in odd ones: each access has its turn, one turn is done with before the next that is not of its kind, and what is read in a turn was written in the one before. -/
structure Turns (H : Exec (ids (Thread k) Nat Nat Loc) E) (c p : Nat) (T : Nat → E → Prop) : Prop where
  cls : ∀ {e}, ¬H.IsInit e → H.IsMemOp e → H.In e (sm c p) → ∃ κ, T κ e
  isin : ∀ {κ e}, T κ e → H.In e (sm c p)
  ni : ∀ {κ e}, T κ e → ¬H.IsInit e
  data : ∀ {κ e}, T κ e → H.Data e ∧ H.originCta e = c
  even : ∀ {κ e}, T κ e → (H.Writes e → κ % 2 = 0) ∧ (H.Reads e → κ % 2 = 1)
  num : ∀ {κ e}, T κ e → H.Writes e → ∃ n, H.wv e = .num n
  next : ∀ {κ κ' a b}, T κ a → T κ' b → κ < κ' → κ % 2 = 0 ∨ κ' % 2 = 0 → H.Cause a b
  same : ∀ {κ a b}, T κ a → T κ b → κ % 2 = 0 → a = b ∨ H.SameUnit a b
  src : ∀ {κ e}, T κ e → κ % 2 = 1 → ∃ a κ', κ = κ' + 1 ∧ T κ' a ∧ H.Writes a

theorem Turns.protect {c p : Nat} {T : Nat → E → Prop} {done : Prop} (S : Turns H c p T) (ha : H.Admitted) (hh : H.home = Loc.home) (hv : ∀ w, H.IsInit w → H.In w (sm c p) → (H.wv w).obj = false) : H.Protected (sm c p) done := by
  refine .of_data (T := fun e => ∃ κ, T κ e) ha (fun hi hm hl => S.cls hi hm hl) (fun _ _ hi hl => hv _ hi hl) (fun ⟨_, h⟩ => (S.data h).1) (fun ⟨_, h⟩ _ => by rw [(S.data h).2, hh, sm_eq]; rfl) (fun ⟨_, h⟩ hw => S.num h hw) ?_ ?_
  · rintro e x ⟨κ, he⟩ ⟨κ', hx⟩ - - hw hne hu
    have h0 := (S.even he).1 hw
    rcases Nat.lt_trichotomy κ κ' with h | rfl | h
    · exact .inl (S.next he hx h (.inl h0))
    · rcases S.same he hx h0 with h | h
      · exact (hne h).elim
      · obtain ⟨o, ho, -⟩ := (Option.any_eq_true _ _).1 (hu h)
        have := (S.even hx).2 (reads_of_operand ho); omega
    · exact .inr (S.next hx he h (.inr h0))
  · rintro e ⟨κ, he⟩ - hr
    have h1 := (S.even he).2 hr
    obtain ⟨a, κ', rfl, ha', hw⟩ := S.src he h1
    exact ⟨a, ⟨κ', ha'⟩, hw, S.isin ha', fun h => by subst h; have := (S.even ha').2 hr; omega, S.next ha' he (by omega) (.inl (by omega))⟩

/-- **A read takes what was written in the turn before.** -/
theorem Turns.reads {c p : Nat} {T : Nat → E → Prop} (S : Turns H c p T) (ha : H.Admitted) {κ : Nat} {e w : E} (he : T (κ + 1) e) (hr : κ % 2 = 0) (hrf : H.rf w (sm c p) e) : T κ w := by
  obtain ⟨hw, hre, hl, -⟩ := ha.wf.rf_wf _ _ _ hrf
  obtain ⟨a, κ', h0, ha', haw⟩ := S.src he (by omega)
  obtain rfl : κ' = κ := by omega
  have hne : a ≠ e := fun h => by subst h; have := (S.even ha').2 hre; omega
  have hc := S.next ha' he (by omega) (.inl hr)
  by_cases hi : H.IsInit w
  · exact (ha.no_read_init hrf hi haw (S.isin ha') (S.ni ha') hne hc).elim
  obtain ⟨κ2, hw2⟩ := S.cls hi (.inr hw) hl
  have h2 := (S.even hw2).1 hw
  rcases Nat.lt_trichotomy κ2 κ' with h | rfl | h
  · have hcc := S.next hw2 ha' h (.inl h2)
    by_cases hwa : w = a
    · subst hwa; exact ha'
    · exact (ha.no_read_overwritten hrf haw (S.isin ha') (Ne.symm hwa) hne hc (ha.co_of_cause hw haw ⟨_, hl, S.isin ha'⟩ hwa hcc)).elim
  · exact hw2
  · rcases Nat.lt_or_ge κ2 (κ' + 1) with h3 | h3
    · omega
    · rcases Nat.eq_or_lt_of_le h3 with h4 | h4
      · omega
      · exact (ha.not_cause_rf hrf (S.next he hw2 h4 (.inr h2))).elim
end Lachesis.FA4Causal
