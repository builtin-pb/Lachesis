import Kernels.GemmFp4.Grant

/-! # Stages that write the handoff byte and the shared address

The even block can have an extra wait after its store. It has no
effect on either write's index. -/
namespace Lachesis.GemmFp4
open Front Flow
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {l : Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem at_stage {env : Env Reg Loc} {x : Nat} {fp : List Loc} {p : Pair Loc} {pass : Bool}
    (space : env.bytes (.sp .shared) 4 4 x = some fp)
    (pair : env.pair = some p)
    (hand : l = p.hand → pass = true) (word : l ∈ fp → pass = false)
    (meet : ∀ m n, l ≠ env.meet m n)
    (pool : ∀ a, env.alloc = some a → l ≠ a)
    (cells : ∀ {ss : List (Side Loc)}, env.sides = some ss → ∀ {c : Side Loc}, c ∈ ss →
      ∀ {a b d : Nat} {ls : List Loc}, ((env.span a b d).bind fun row => row.mapM c.tm) = some ls → l ∉ ls)
    (took : Took env s (.alloc (.imm x) (.imm 512)) r z) :
    r.unit = [] ∧ ∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      b.op.writes → l ∈ b.fp →
      r.fails = false ∧ env.leads ∧ k = (if pass then if env.side = 1 then 4 else 5 else if env.side = 1 then 3 else 6) ∧
      r.own[k]? = some [.acc b] := by
  obtain ⟨told,pick,step⟩ := took
  simp only [Instr.step,TState.val,show nUnits 512 = some 16 by rfl,space,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff] at step
  obtain ⟨la,ha,ss,hs,step⟩ := step
  obtain ⟨ls,rest,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  swap
  · refine ⟨rfl,?_⟩
    rintro (_|_|k) (_|j) b eq <;> simp [meetEv] at eq
  refine ⟨rfl,?_⟩
  have not_pool := pool la ha
  by_cases lead : env.leads = true
  swap
  · rw [ite_eq_right lead] at rest
    cases rest
    intro k j b eq
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at eq
    all_goals subst b; simp [meet,Op.writes]
  rw [ite_eq_left lead] at rest
  by_cases odd : (env.side == 1) = true
  · simp only [odd,ite_true,Option.pure_def,Option.some.injEq] at rest
    subst ls
    intro k j b eq
    rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv,pair] at eq
    all_goals subst b; simp [StepOut.fails,meetEv,Op.writes,meet,lead,pair,beq_iff_eq.mp odd,syncEvs]
    all_goals intro hl; first | rw [hand hl] | rw [word hl]
  simp only [ite_eq_right odd,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
  obtain ⟨_,_,cs,hcs,rfl⟩ := rest
  have out : l ∉ cs.flatten := by
    intro mem
    obtain ⟨row,hrow,here⟩ := List.mem_flatten.mp mem
    obtain ⟨c,hc,go⟩ := mapM_mem hcs _ hrow
    exact cells hs hc go here
  have side : env.side ≠ 1 := fun e => odd (beq_iff_eq.mpr e)
  intro k j b eq
  by_cases late : pick.num 1 = 0
  all_goals
    rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,pair,late] at eq
    all_goals subst b; simp [StepOut.fails,meetEv,Op.writes,meet,not_pool,out,lead,pair,side,late,syncEvs]
    all_goals intro hl; first | rw [hand hl] | rw [word hl]

theorem puts_at (h : Contract ℓ text.program) {pass : Bool} {u : Nat}
    (target : pass = true ∧ l = .hand u ∨ pass = false ∧ ∃ j < 4, l = octet u (hand+j))
    (took : Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z) :
    r.unit = [] ∧ ∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      b.op.writes → l ∈ b.fp →
      Grant t r ∧ k = (if pass then if rank t = 1 then 4 else 5 else if rank t = 1 then 3 else 6) ∧
      r.own[k]? = some [.acc b] := by
  have pa : (Eₜ).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  have space := h.stretch (t := t) (o := hand) (m := 4) (k := 4) .own (by decide) (by decide) (by decide) (by decide)
  have HH : l = (pairOf ℓ.clusters t.1).hand → pass = true := by
    rcases target with ⟨p,_⟩|⟨_,j,_,rfl⟩
    · exact fun _ => p
    nofun
  have WW : l ∈ bytes t.1 hand 4 → pass = false := by
    rcases target with ⟨_,rfl⟩|⟨p,_⟩
    · simp [bytes,Dynamic.bytes]
    exact fun _ => p
  have MM : ∀ m n, l ≠ (Eₜ).meet m n := by
    rcases target with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> intro m n <;> nofun
  have AA : ∀ a, (Eₜ).alloc = some a → l ≠ a := by
    intro a eq
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc (d := text.program) (c := t.1) (t := t.2) eq
    rcases target with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> nofun
  have CC : ∀ c i k, l ≠ .cell c i k := by
    rcases target with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> intro c i k <;> nofun
  have which := at_stage space pa HH WW MM AA (by intro ss hs c hc a b d ls go mem; unfold Env.span at go; exact span_low CC rfl hs hc go l mem rfl) took
  refine ⟨which.1,fun k j b ev wr mem => ?_⟩
  obtain ⟨ok,lead,eq,stage⟩ := which.2 _ _ _ ev wr mem
  refine ⟨⟨lead,ok,s,z,took⟩,?_,stage⟩
  simpa only [Env.side,pa,Option.isSome_some,ite_true,h.rank_window,Option.getD_some,
    Nat.mod_eq_of_lt (rank_lt t)] using eq

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.puts_at
