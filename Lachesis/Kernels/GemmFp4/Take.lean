import Kernels.GemmFp4.Leave

/-! # All stages of the allocation, including both optional waits -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

def GrantRecord (t : Thread ℓ) (env : Env Reg Loc) (s : State) (r : StepOut Loc) : Prop :=
    r.unit = [] ∧ ((r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread,
      (r.own[k]?).bind (·[j]?) = some (.acc b)) →
    ∃ (told : Told) (key b : Nat) (cs : List Loc) (late : Bool),
      (t.2.val = 0 → rank t = 0 → ∃ ss lists, env.sides = some ss ∧
        ss.mapM (fun c => (env.span (unitCols * b) tmemLanes (unitCols * 16)).bind fun row => row.mapM c.tm) = some lists ∧
        cs = lists.flatten) ∧
      (∀ l ∈ cs, ∃ u i j, l = Loc.cell u i j) ∧
      (t.2.val = 0 → rank t = 0 → (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits b 16) ∧
      r.own = syncEvs env s full key false told ++
        ((if t.2.val = 0 then
           (if rank t = 1 then
             [[.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (told.own 7)⟩],
              [.acc ⟨bytes t.1 hand 4,.write .weak (unitCols*b)⟩],
              [.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) 0⟩]]
            else
             [[.acc ⟨[.alloc (2 * pair t) 2],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) (told.own 2)⟩],
              [.acc ⟨cs,.rmw .weak (.alloc b 16) none (told.own 4)⟩],
              [.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (told.own 7)⟩],
              [.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (b+1)⟩],
              [.acc ⟨bytes t.1 hand 4,.write .weak (unitCols*b)⟩]] ++
              if late then [[.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
                (.wait (.cmp .eq 8 false 0 false)) (told.own 8)⟩]] else []) ++
           [[.acc ⟨[(env).meet full s.meets],.rmw .weak .rendezvousArrive none (told.own 5)⟩]]
          else []) ++ [[.acc ⟨[(env).meet full s.meets],.read .weak (.wait (.reached 33)) (told.own 6)⟩]]))

private theorem record_at {env : Env Reg Loc} {a : Nat} {p : Pair Loc}
    (pa : env.pair = some p) (handEq : p.hand = .hand (2 * pair t))
    (space : env.bytes (.sp .shared) 4 4 a = some (bytes t.1 hand 4))
    (alloc : env.alloc = some (.alloc (2 * pair t) 2))
    (leadEq : env.leads = decide (t.2.val = 0)) (sideEq : env.side = rank t)
    (peersEq : env.peers full = 32)
    (cells : ∀ {ss : List (Side Loc)}, env.sides = some ss → ∀ {c : Side Loc}, c ∈ ss →
      ∀ {a b d : Nat} {ls : List Loc}, ((env.span a b d).bind fun row => row.mapM c.tm) = some ls →
        ∀ l ∈ ls, ∃ u i j, l = Loc.cell u i j)
    (v : Took env s (.alloc (.imm a) (.imm 512)) r z) :
    GrantRecord t env s r := by
  obtain ⟨told,pick,step⟩ := v
  simp only [Instr.step,TState.val,show nUnits 512 = some 16 by rfl,alloc,space,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff] at step
  obtain ⟨ss,hs,step⟩ := step
  obtain ⟨ls,rest,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  swap
  · refine ⟨rfl,?_⟩
    rintro (bad | ⟨(_|_|k),(_|_|j),b,hit⟩) <;> first | cases bad | simp [meetEv] at hit
  refine ⟨rfl,fun _ => ?_⟩
  rw [leadEq,sideEq] at rest
  rw [peersEq]
  by_cases lead : t.2.val = 0
  swap
  · simp only [decide_eq_true_eq,ite_eq_right lead,Option.some.injEq] at rest
    subst ls
    refine ⟨told,Nat.pair 512 a,0,[],false,fun e => (lead e).elim,by simp,fun e => (lead e).elim,?_⟩
    rw [ite_eq_right lead]
    rfl
  simp only [decide_eq_true_eq,ite_eq_left lead,beq_iff_eq] at rest
  simp only [ite_eq_left lead]
  by_cases odd : rank t = 1
  · simp only [ite_eq_left odd,Option.pure_def,Option.some.injEq] at rest
    subst ls
    refine ⟨told,Nat.pair 512 a,(told.own 7).loaded 1 0 - 1,[],false,by omega,by simp,by omega,?_⟩
    simp only [ite_eq_left odd,pa,Option.toList, List.map_cons,List.map_nil,handEq]
    rfl
  simp only [ite_eq_right odd,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
  obtain ⟨_,guard_,cs,hcs,rfl⟩ := rest
  refine ⟨told,Nat.pair 512 a,pick.num 0,cs.flatten,decide (pick.num 1 ≠ 0),fun _ _ => ⟨_,_,hs,hcs,rfl⟩,?_,?_,?_⟩
  · intro u mem
    obtain ⟨row,hrow,here⟩ := List.mem_flatten.mp mem
    obtain ⟨c,hc,hr⟩ := mapM_mem hcs row hrow
    exact cells hs hc hr u here
  · intro _ _ room
    simp [guard] at guard_
    exact guard_ room
  simp only [ite_eq_right odd,pa,Option.toList, List.map_cons,List.map_nil,handEq,decide_eq_true_eq]
  by_cases eq : pick.num 1 = 0
  · rw [ite_eq_left eq,ite_eq_right (not_not.mpr eq)]
    rfl
  rw [ite_eq_right eq,ite_eq_left eq]
  rfl


/-- All lanes wait for 33 arrivals. The leader contributes the extra arrival
after the handoff. The odd block stores the address before clearing the byte. -/
theorem take_record (h : Contract ℓ text.program) (zero : kind t = 0)
    (v : Took Eₜ s (callAt t grantAt (data s)) r z) :
    GrantRecord t Eₜ s r := by
  have pa : (Eₜ).pair = some (pairOf ℓ.clusters t.1) := ite_eq_left (e := none) grouped
  have space := h.stretch (t := t) (o := hand) (m := 4) (k := 4) .own (by decide) (by decide) (by decide) (by decide)
  refine record_at pa (by simp [pairOf,h.even]) space (h.pool t) (h.leads t zero) (h.side t)
    (peers (by rw [h.threads]) _) ?_ v
  intro ss hs c hc a b d ls hr u mem
  unfold Env.span at hr
  exact span_low (P := fun l => ∃ c i j, l = .cell c i j) (fun _ _ _ => ⟨_,_,_,rfl⟩) rfl hs hc hr u mem

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.take_record
