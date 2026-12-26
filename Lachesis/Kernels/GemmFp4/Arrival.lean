import Kernels.GemmFp4.Frontier
import Proofs.Kit.Warp.Answer

/-! # The first arrival of a line that meets

All the kernel's meeting lines use the full warp. Whenever one
returns successfully or stops at a wait, the arrival has happened.
The issue of an asynchronous unit can precede the arrival. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {c : Slot} {r : StepOut Loc} {s z : State}
  {i : Instr Reg} {env : Env Reg Loc}

/-- A meeting can fail before arriving. It cannot block before arriving. -/
private def Approach (r : StepOut Loc) (l : Loc) : Prop :=
  (r.fails = true ∧ ∀ (k j : Nat) a, (r.own[k]?).bind (·[j]?) ≠ some (.acc a)) ∨
  ∃ u ≤ 1, ∃ sm x, (r.own[u]?).bind (·[1]?) = some (.acc ⟨[l],.rmw sm .rendezvousArrive none x⟩) ∧
    ∀ (k j : Nat) (a : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks → u < k

private theorem ordinary {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {ys : List (List (Ev Loc))}
    {so : Option State} (h : meetStep env s i x ord told pick ys so ok = some (r,z)) :
    Approach r (env.meet (i.maskAt env s) s.meets) := by
  obtain ⟨_,rfl,_⟩ := meetStep_read h
  cases MeetOk s told.ins && ok
  · exact .inl ⟨rfl,by rintro (_|_|k) (_|j) a <;> simp [meetEv,StepOut.fail]⟩
  cases so
  all_goals
    refine .inr ⟨0,by decide,_,_,rfl,?_⟩
    rintro (_|k) j a hit
    · rcases j with _|_|j <;> simp [syncEvs,meetEv,StepOut.fail] at hit
      subst a; nofun
    exact fun _ => Nat.zero_lt_succ _

private theorem async {x : Nat} {told : Told} {pick : Pick} {op : AsyncOp} {u : List (Access Loc Nat .unit)}
    {s0 : State} (h : tcIssue env s i x told pick op u s0 = some (r,z)) :
    Approach r (env.meet (i.maskAt env s) s.meets) := by
  rcases tcIssue_cases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · refine .inr ⟨1,le_rfl,_,_,rfl,?_⟩
    rintro (_|_|k) j a hit
    · cases j <;> simp at hit
    · rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
      subst a; nofun
    exact fun _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  exact .inl ⟨by simp [StepOut.fails],by rintro (_|_|_|k) (_|j) a <;> simp [meetEv]⟩

private theorem manage {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev Loc)))}
    {after : List (List (Ev Loc))} (h : tcStep env s i x told pick rest after = some (r,z)) :
    Approach r (env.meet (i.maskAt env s) s.meets) := by
  unfold tcStep at h
  by_cases lead : env.leads = true
  · simp only [lead,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact ordinary h
  simp only [lead,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some] at h
  exact ordinary h

private theorem approach_step (yes : i.mask.isSome) (no : ∀ u v, i ≠ .cpFenceProxy u v)
    (run : Took env s i r z) : Approach r (env.meet (i.maskAt env s) s.meets) := by
  obtain ⟨told,pick,run⟩ := run
  cases i <;> try contradiction
  case cpFenceProxy => exact (no _ _ rfl).elim
  case' bar f => cases f
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    try cases_type* Exists And
  all_goals first | exact ordinary ‹_› | exact async ‹_› | exact manage ‹_›

local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem first_arrival (at_ : c.At Eₜ s) (v : Valid Eₜ s r z) (meets : c.meets)
    (ok : r.fails = false ∨ ∃ (k j : Nat) (a : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc a)) :
    ∃ u ≤ 1, ∃ sm x, (r.own[u]?).bind (·[1]?) =
        some (.acc ⟨[(Eₜ).meet full s.meets],.rmw sm .rendezvousArrive none x⟩) ∧
      ∀ (k j : Nat) (a : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks → u < k := by
  have code : (text.program.body.all fun gi =>
      !(gi.2 matches .cpFenceProxy ..) && (gi.2.mask.isNone || gi.2.mask == some (.imm full))) = true := by by_reduction
  have step := (next_meets (.inl v)).1
  rw [slot_meets at_ v,meets] at step
  split at step
  swap; · simp at step
  next met =>
    obtain ⟨l,o,ins,m⟩ := met
    obtain ⟨g,i,hc,hf⟩ := stepFacts v
    obtain ⟨mask,active,_⟩ := hf.meet _ _ _ m
    have test := List.all_eq_true.mp code _ (List.mem_of_getElem? hc)
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at test
    have all := test.2.resolve_left (by cases e : i.mask <;> simp [e] at mask ⊢)
    rw [Valid,hc] at v
    have took := ((post_of_step v).resolve_right fun h => by rw [active] at h; cases h.1).2
    have no : ∀ a b, i ≠ .cpFenceProxy a b := by
      rintro a b rfl
      cases test.1
    have found := approach_step mask no took
    rw [maskAt_full all] at found
    apply found.resolve_left
    rintro ⟨bad,missing⟩
    rcases ok with good|⟨k,j,a,hit⟩
    · simp [bad] at good
    exact missing k j a hit

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.first_arrival
