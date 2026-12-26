import Kernels.MegaMoeEightGpus.Keep

/-! # Only the barriers' own lines touch the barriers' words

A line that is no barrier's does what it does also where the barriers' words are elsewhere (`cut`). So its accesses, but at its meeting's word, are at no meeting's word, no named barrier and no round of a pair's barrier. -/

namespace Lachesis.MegaMoeEightGpus.Odd
open Front Warp

/-- No meeting's word, and no barrier's. -/
def NM (l : Loc) : Prop := match l.2 with | .meet .. | .bar .. | .cround .. => False | _ => True

variable {k : Job} {C : Calls} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}

/-- A barrier's line. -/
def own : Instr Reg → Bool | .bar .. | .cluArrive _ | .cluWait => true | _ => false

/-- Another environment, in which the barriers' words are elsewhere. -/
abbrev cut (ev : Env Reg Loc) (q : Loc) : Env Reg Loc := { ev with bar := fun _ => q, round := fun _ => q }

theorem close_cut {ev : Env Reg Loc} {q : Loc} : ∀ {b : LoopBody Reg} {ws : List Reg}, closeBody (cut ev q) s ws b = closeBody ev s ws b
  | [], _ => rfl
  | (o, d, srcs) :: b, ws => by simp only [closeBody, close_cut (b := b)]; rfl

theorem step_cut {ev : Env Reg Loc} {q : Loc} (ho : own i = false) {told : Told} {pick : Pick} : i.step (cut ev q) s told pick = i.step ev s told pick := by
  cases i
  case bar | cluArrive | cluWait => cases ho
  case spin | casSpin => simp only [Instr.step, Cond.loop, close_cut]; rfl
  all_goals rfl

/-- A window's place is a variable's byte, a cell or an allocation's byte. -/
theorem locate_kind (h : Setup k C) {w : Win} {al n : Nat} {l : Loc} (hl : (env k t).locate w al n = some l) : l.1 = some k.κ.val ∧ ((∃ v c b, l.2 = .byte v c b) ∨ (∃ c a b, l.2 = .cell c a b) ∨ ∃ i b, l.2 = .heap i b) := by
  rw [env_at] at hl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
  clear hl
  refine ⟨rfl, ?_⟩
  have V : ∀ {c u sp al n l}, (k.g.d.vars k.ℓ.dyn).locate c u sp al n = some l → ∃ v c b, l = .byte v c b := fun {c u sp al n l} h => by
    unfold Vars.locate at h
    obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
    split at hx
    · cases hx; exact ⟨_, _, _, rfl⟩
    · cases hx
  have ha : ∀ {al n l}, k.ℓ.allocLoc al n = some l → ∃ i b, l = .heap i b := fun {al n l} h => by
    unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
      simp only at hx
      split at hx <;> cases hx; exact ⟨_, _, rfl⟩
    · cases h
  have hi : ∀ {l}, (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 w al n = some l → (∃ v c b, l = .byte v c b) ∨ ∃ c a b, l = .cell c a b := fun {l} h => by
    unfold Vars.locateIn at h
    split at h
    · simp only at h
      split at h
      · exact .inl (V h)
      · split at h <;> exact .inl (V h)
    · split at h
      · exact .inl (V h)
      · cases h
    · split at h
      · cases h; exact .inr ⟨_, _, _, rfl⟩
      · cases h
    · exact .inl (V h)
    · split at h
      · exact .inl (V h)
      · cases h
  have two : ∀ {l}, ((∃ v c b, l = Front.Loc.byte v c b) ∨ ∃ c a b, l = .cell c a b) → (∃ v c b, l = .byte v c b) ∨ (∃ c a b, l = .cell c a b) ∨ ∃ i b, l = .heap i b := fun h => h.imp id .inl
  have hl : k.ℓ.locate k.g.d t.1 t.2 w al n = some p := hp
  clear hp
  unfold KLaunch.locate at hl
  simp only at hl
  split at hl
  · split at hl
    · rename_i h2; cases hl; exact two (hi h2)
    · exact .inr (.inr (ha hl))
  · split at hl
    · rename_i h2; cases hl; exact two (hi h2)
    · exact .inr (.inr (ha hl))
  · exact two (hi hl)

theorem locate_nm (h : Setup k C) {w : Win} {al n : Nat} {l : Loc} (hl : (env k t).locate w al n = some l) : NM l := by
  unfold NM
  obtain ⟨-, ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩⟩ := locate_kind h hl <;> rw [e] <;> trivial

theorem within (h : Setup k C) (t : Thread k) : Within (Paired.unmet (cut (env k t) (k.own (.alloc t.1 2))) (k.own (.alloc t.1 2))) NM where
  locate hl := locate_nm h hl
  multi f hf _ _ _ e := by obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf e; trivial
  bar _ := trivial
  round _ := trivial
  meet _ _ := trivial
  alloc l h := by
    have h : (env k t).alloc = _ := h
    rw [env_alloc] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split <;> trivial
  wg l h := by have h : (env k t).wg = _ := h; rw [env_wg] at h; cases h; trivial
  hand p h := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    trivial
  peer p h l l' hl := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    dsimp only at hl
    split at hl
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hl
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
      all_goals (obtain ⟨_, -, rfl⟩ := hq; trivial)
    · cases hl

theorem cut_valid {ev : Env Reg Loc} {q : Loc} (hv : Valid ev s r z) (ho : ∀ g i, ev.code[s.pc]? = some (g, i) → own i = false) : Valid (cut ev q) s r z := by
  unfold Valid at hv ⊢
  split at hv
  · rename_i g i hc
    obtain ⟨told, pick, hv⟩ := hv
    rw [show (cut ev q).code[s.pc]? = some (g, i) from hc]
    refine ⟨told, pick, ?_⟩
    have hg : g.eval (cut ev q) s = g.eval ev s := rfl
    unfold step at hv ⊢
    rw [hg, step_cut (ho g i hc)]
    exact hv
  · cases hv

/-- **Where the accesses lie of a line that is no barrier's.** -/
theorem foot (h : Setup k C) (hv : Valid (env k t) s r z) (ho : ∀ g i, (env k t).code[s.pc]? = some (g, i) → own i = false) : ∃ μ, Paired.Fp' NM (env k t) μ s r :=
  Paired.foot (ev := cut (env k t) (k.own (.alloc t.1 2))) (within h t) (cut_valid hv ho)
end Lachesis.MegaMoeEightGpus.Odd
