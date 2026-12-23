import Proofs.Snapshot.Fp4Gemm.ValidUnits
import Proofs.Snapshot.Fp4Gemm.LedgerProjects

/-! # Every record is made of the kinds of access

`kinds_of`: the record of any place is made of the accesses `Act` and `Work` list. A call that pays an mbarrier is `Gives.kinds`'; the
others are taken line by line. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Nat} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- A call that accesses nothing. -/
macro "by_none" run:ident : tactic => `(tactic| (
  obtain ⟨e,_⟩ := by first
    | exact Shape.fence $run | exact Shape.groupCommit $run | exact Shape.asyncWait $run | exact Shape.exit $run | exact Shape.policy $run
    | exact Shape.prefetchMap $run | exact (Shape.createPolicy $run).choose_spec.2
  subst e; by_stage; done))

section
variable (h : Host ℓ) (good : z.fault = false)
include h good

set_option maxHeartbeats 1000000 in
theorem prologue_kinds {i : Nat} (run : Took Eₜ s (prologue ℓ (rank t) t.2.val (pair t) i p) r z) : Kinds t p r := by
  revert run
  unfold prologue
  split <;> intro run <;> first
    | with_reducible first
      | exact outer_load (by decide) param_soft run
      | exact outer_load (by decide) global_soft run
      | exact share_kind good run
      | exact vote_kind good run
      | exact fresh_kind h (by decide) (by decide) run
      | exact cround_kind good run
      | exact cwait_kind good run
    | by_none run

variable (no : p ∉ payLines ++ fills) (first : p ∈ [455,464,637] → rank t = 0)
include no first

theorem loader_kinds {i k : Nat} {x : Nat → Nat} (run : Took Eₜ s (loader ℓ (rank t) (pair t) i k x p) r z) : Kinds t p r := by
  revert no first run
  unfold loader
  split <;> intro no first run <;> first
    | exact (no (by decide)).elim
    | with_reducible first
      | exact share_kind good run
      | exact vote_kind good run
      | exact wait_kind h (by unfold empty'; omega) (by unfold empty'; omega) (by unfold empty'; omega) run
    | by_none run

attribute [local irreducible] wait multiply full' place in
theorem multiplier_kinds {i k : Nat} (run : Took Eₜ s (multiplier ℓ (rank t) (pair t) i k p) r z) : Kinds t p r := by
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  revert no first run
  unfold multiplier
  split <;> intro no first run <;> first
    | exact (no (by decide)).elim
    | with_reducible first
      | exact share_kind good run
      | exact vote_kind good run
      | exact wait_kind h (by decide) (by decide) (fun _ => first (by decide)) run
      | exact wait_kind h (by decide) (by decide) (absurd · (by decide)) run
      | exact wait_kind h (by unfold full'; omega) (by unfold full'; omega) (fun _ => first (by decide)) run
      | exact multiply_kind h (by decide) (five _) (by decide) (by decide) (by decide) run
      | exact bar_kind good (.inl ⟨rfl,rfl⟩) run
      | exact word_kind h (by decide) run
    | by_none run

theorem epilogue_kinds {i k : Nat} {x : Nat → Nat} (warp : p ∈ [643,872,881] → t.2.val < 32)
    (ans : ∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks → a.op.answers)
    (run : Took Eₜ s (epilogue ℓ (rank t) t.2.val (pair t) i k x p) r z) : Kinds t p r := by
  have four : k % 4 < 4 := Nat.mod_lt _ (by decide)
  revert no first run
  unfold epilogue
  split <;> intro no first run <;> first
    | exact (no (by decide)).elim
    | with_reducible first
      | exact share_kind good run
      | exact vote_kind good run
      | exact alloc_kind h rfl (warp (by decide)) good ans run
      | exact quit_kind h rfl (warp (by decide)) good run
      | exact free_kind h rfl (warp (by decide)) good run
      | exact wait_kind h (by decide) (by decide) (fun _ => first (by decide)) run
      | exact wait_kind h (by decide) (by decide) (absurd · (by decide)) run
      | exact mapa_kind run
      | exact keep_kind h four (by decide) (by decide) run
      | exact bar_kind good (.inl ⟨rfl,rfl⟩) run
      | exact bar_kind good (.inr ⟨rfl,rfl⟩) run
      | exact tcwait_kind good run
      | exact tcload_kind (by decide) good run
      | exact store_kind h (by decide) four run
      | exact word_kind h (by decide) run
    | by_none run
end

/-! ## Events -/

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins}

/-- **The record of a place is made of the accesses its call makes.** -/
theorem kinds_of (total : Total (ℓ.prog program) runs v.name) {q : Spot} {m : Nat} (D : Did T t q m r) : Kinds t q.pc r := by
  have h := T.host
  by_cases line : q.pc ∈ payLines
  · exact (gives h D.made line).kinds h line D.took
  by_cases fill : q.pc ∈ fills
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp fill
    have run := D.took
    rw [(made_work (List.mem_append_left _ fill) D.made).2.2.2,fill_call hj] at run
    exact factor_kind h ((by decide : ∀ q ∈ fills, q ∉ [379,643,645]) _ fill) (List.getElem?_eq_some_iff.mp hj).1 run
  have no : q.pc ∉ payLines ++ fills := fun m => (List.mem_append.mp m).elim line fill
  have first (line : q.pc ∈ [455,464,637]) : rank t = 0 := by
    have made := D.made
    simp only [List.mem_cons,List.not_mem_nil,or_false] at line
    rcases line with line | line | line <;> (
      locate made line with w
      first | exact w.2.2 | (obtain ⟨_,_,_,_,r⟩ := w; exact r) | (obtain ⟨_,_,_,_,_,_,r⟩ := w; exact r))
  have warp (line : q.pc ∈ [643,872,881]) : t.2.val < 32 := by
    have made := D.made
    have zero : kind t = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at line
      rcases line with line | line | line <;> (locate made line with w; exact w.2)
    unfold kind at zero; split_ifs at zero <;> omega
  have ans : ∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks → a.op.answers := by
    intro k j a hx blocks
    obtain ⟨e,_,ev⟩ := D.own ⟨total,matched T⟩ hx
    have := v.admitted.waitsSatisfied e ⟨.thread,a.op.mapR Empty.elim⟩ (by rw [Exec.acc?,ev]; rfl)
    revert blocks this
    cases a.op with
    | read _ u _ => cases u <;> exact fun b f => f b
    | rmw _ _ u _ => rcases u with _ | u <;> [exact fun b f => f b; (cases u <;> exact fun b f => f b)]
    | _ => exact fun b f => f b
  have run := D.took
  unfold callAt call at run
  split_ifs at run
  · exact prologue_kinds h D.clean run
  · exact loader_kinds h D.clean no first run
  · exact multiplier_kinds h D.clean no first run
  · exact epilogue_kinds h D.clean no first warp ans run

end Lachesis.Fp4.Valid
