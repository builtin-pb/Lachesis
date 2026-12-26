import Kernels.MegaMoeEightGpus.HaltW

/-! # At which lines a thread may halt -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

/-- The lines that wait for other than a warp's lanes. -/
def waitK : Instr Nat → Bool
  | .waitLoop .. | .spin .. | .bar .. | .cluWait | .alloc .. | .dealloc .. => true
  | _ => false
/-- The lines that have no meeting. -/
def soloK : Instr Nat → Bool
  | .ld .. | .st .. | .alu .. | .approx .. | .unpack .. | .bra .. | .fence .. | .atom .. | .red .. | .stAsync .. | .mbInit .. | .arrive .. | .waitLoop .. | .spin .. | .mapa .. | .groupCommit .. | .asyncWait .. | .mma .. | .tcCp .. | .commit .. | .prefetchMap .. | .policy .. | .exit => true
  | _ => false

/-- Any other line waits at its warp's meeting only. -/
theorem no_wait {e : Env Nat Loc} {s s' : State} {r : Rec} {told : Told} {pick : Pick} {i : Instr Nat} (hk : meetForm i || soloK i || (match i with | .cpBulk .. | .trap => true | _ => false)) (hw : waitK i = false) (h : i.step e s told pick = some (r, s')) {st : List (Ev Loc)} (hst : st ∈ r.own) (ha : Ev.acc a ∈ st) (hb : a.op.blocks = true) :
    i.mask.isSome ∧ ∃ sm v, a = ⟨[e.meet (i.maskAt e s) s.meets], .read sm (.wait (.reached (e.peers (i.maskAt e s)))) v⟩ := by
  have two : ∀ {x : Nat} {ord : Bool} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} {r' : Rec} {z' : State}, meetStep e s i x ord told pick rest so ok = some (r', z') → st ∈ r'.own → (∀ st ∈ rest, ∀ a, Ev.acc a ∈ st → a.op.blocks = false) → i.mask.isSome ∧ ∃ sm v, a = ⟨[e.meet (i.maskAt e s) s.meets], .read sm (.wait (.reached (e.peers (i.maskAt e s)))) v⟩ := fun {x ord rest so ok r' z'} h hst hr => by
    unfold meetStep at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨m0, h1, n0, h2, _, -, h7, -⟩ := h
    have hm : i.maskAt e s = n0 % 2 ^ 32 := by simp only [Instr.maskAt, h1, Option.bind_some, h2, Option.getD_some]
    refine ⟨by rw [h1]; rfl, ?_⟩
    rw [hm]
    generalize n0 % 2 ^ 32 = m at h7
    have key : st ∈ syncEvs e s m x ord told ∨ st ∈ rest ∨ st = [meetEv e s m x told.ins] ∨ st = [.fail] := by
      split at h7 <;> split at h7 <;> rw [← h7] at hst <;> simp only [StepOut.fail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst <;> tauto
    rcases key with hs | h | h | h
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Ev.acc.injEq] at ha
        subst ha; cases hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at ha
        exact ⟨_, _, ha⟩
    · rw [hr _ h _ ha] at hb; cases hb
    · subst h; simp [meetEv] at ha
    · subst h; simp at ha
  cases i with
  | cpBulk dw sw dst src sz mb cm g =>
    exfalso
    obtain ⟨⟨rest, h1, h2⟩, -⟩ := cpBulk_own h
    rw [h1] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, h⟩ := List.mem_map.1 ha; cases h
    · rw [h2 st hst] at ha; simp at ha
  | tcLd sh pk ds t o h0 =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, ⟨r1, z⟩, h, h2, -⟩ := h
    rw [← h2] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · simp at ha
    · exact two h hst (by simp)
  | barWarp m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h; exact two h hst (by simp)
  | shfl md d p a b c mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    exact two h hst (by simp)
  | vote md d a neg mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact two h hst (by simp)
  | redux o e0 d a mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact two h hst (by simp)
  | elect d p mk =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 2 obtain ⟨_, -, h⟩ := h
    exact two h hst (by simp)
  | cluArrive o =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact two h hst (by simp [Op.blocks])
  | tcWait b => exact two h hst (by simp)
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact two h hst (by simp [Op.blocks])
  | stmatrix n tr a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    iterate 3 obtain ⟨_, -, h⟩ := h
    split at h
    · refine two h hst fun st hs a ha => ?_
      rw [List.mem_singleton] at hs; subst hs
      obtain ⟨_, -, h⟩ := List.mem_map.1 ha; cases h; rfl
    · exact two h hst (by simp)
  | trap => cases h
  | _ =>
    exfalso
    first | (cases hw; done) | (cases hk; done) | skip
    all_goals simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars
    all_goals
      try simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      try (rcases hst with hst | hst)
      all_goals
        try subst hst
        first
        | (simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at ha; done)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at ha; subst ha; cases hb)
        | (obtain ⟨_, _, ha⟩ := List.mem_map.1 ha; injection ha with ha; subst ha; cases hb)
        | (obtain ⟨_, _, ha⟩ := List.mem_map.1 ha; cases ha; done)
        | (cases ha; done)

theorem wait_lines : ((List.range len).all fun p => (meetForm (line p).2 || soloK (line p).2 || (match (line p).2 with | .cpBulk .. | .trap => true | _ => false)) && (!waitK (line p).2 || (line p).1.isNone)) = true := by decide +kernel

namespace World
/-- **Who halts, and not at its warp's meeting, is at a line that waits**; and its record is the line's. -/
theorem Halts.wait (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) : waitK (line (W.pc t i)).2 = true ∧ (line (W.pc t i)).1 = none ∧ ∃ rc : Rec, (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ ∃ m : Nat, (rc.own[j]?).bind (·[m]?) = some (Ev.acc a) := by
  obtain ⟨m, hm⟩ := h.at_
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  have N := W.nx hr
  have hm' := (own_of hr).1 hm
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · exfalso
      rw [(N.fails rfl h1).1] at hm'
      rcases j with _ | j
      · rcases m with _ | m <;> simp at hm'
      · simp at hm'
  have h1 := List.all_eq_true.1 wait_lines _ (List.mem_range.2 N.lt)
  rw [Bool.and_eq_true] at h1
  have hw : waitK (line (W.pc t i)).2 = true := by
    by_contra hw
    refine hno ?_
    obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
    rw [show line (W.pc t i) = _ from hl] at hw
    rw [hl] at h1
    unfold Valid at hv
    rw [N.fetch, hl] at hv
    obtain ⟨st, h2, h3⟩ := Option.bind_eq_some_iff.1 hm'
    rcases post_of_step hv with ⟨-, told, pick, hst⟩ | ⟨-, h4, -⟩
    · obtain ⟨hk, sm, v, h4⟩ := no_wait h1.1 (by simpa using hw) hst (List.mem_of_getElem? h2) (List.mem_of_getElem? h3) h.blocks
      rw [N.whole hl hk, W.set.peers, meet_word] at h4
      exact ⟨sm, v, h4⟩
    · rw [h4] at h2; simp at h2
  refine ⟨hw, ?_, _, hr, hv, m, hm'⟩
  have h2 := h1.2
  rw [show line (W.st t i).pc = line (W.pc t i) from rfl, hw] at h2
  simpa using h2
end World
end Lachesis.MegaMoeEightGpus
