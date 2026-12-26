import Kernels.Sampler.Lockstep.Order

/-! # What a collective's record holds -/
namespace Lachesis.Lockstep
open Front Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}

/-- A record's meeting: at word `l`, offering `o` and reading `ins`. -/
def Meets (r : StepOut Loc) (l : Loc) (o : Offer) (ins : Offers) : Prop := ∃ st ∈ r.own, Ev.meet l o ins ∈ st

/-- A rendezvous holds its one meeting, first; where its checks pass, or it does not fail, it waits for the warp and leaves the
instruction's own state. -/
theorem met_holds {env : Env Reg Loc} {x : Nat} {ok : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev Loc))} {s' : Option (TState Reg)}
    (h : meetStep env s i x false told pick rest s' ok = some (r, z)) (mask : i.maskAt env s = full)
    (quiet : ∀ st ∈ rest, Ev.fail ∉ st ∧ ∀ l o ins, Ev.meet l o ins ∉ st) :
    (∀ l o ins, Meets r l o ins → l = env.meet full s.meets ∧ o = ⟨s.pc, x⟩ ∧ ins = told.ins) ∧
      (r.own[0]?).bind (·[0]?) = some (.meet (env.meet full s.meets) ⟨s.pc, x⟩ told.ins) ∧
      (MeetOk s told.ins = true ∧ ok = true ∨ r.fails = false →
        (∃ w, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[env.meet full s.meets], .read .weak (.wait (.reached (env.peers full))) w⟩)) ∧
          ∀ s1, s' = some s1 → r.fails = false) := by
  obtain ⟨-, eq, -⟩ := meetStep_read h
  rw [mask] at eq
  subst r
  cases chk : (MeetOk s told.ins && ok)
  · refine ⟨fun l o ins hm => by simpa [Meets, StepOut.fail, meetEv] using hm, rfl, fun good => ?_⟩
    rcases good with ⟨h1, h2⟩ | nf
    · simp [h1, h2] at chk
    · cases nf
  · have uniq : ∀ st ∈ syncEvs env s full x false told ++ rest,
        Ev.fail ∉ st ∧ ∀ l o ins, Ev.meet l o ins ∈ st → l = env.meet full s.meets ∧ o = ⟨s.pc, x⟩ ∧ ins = told.ins := by
      intro st hs
      rcases List.mem_append.mp hs with hs | hs
      · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp [meetEv]
      · exact ⟨(quiet st hs).1, fun l o ins hm => ((quiet st hs).2 l o ins hm).elim⟩
    cases s' with
    | none =>
      refine ⟨fun l o ins ⟨st, hs, hm⟩ => ?_, rfl, fun _ => ⟨⟨_, rfl⟩, by simp⟩⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact (uniq st hs).2 l o ins hm
      · cases List.mem_singleton.mp hs; cases List.mem_singleton.mp hm
    | some s1 =>
      refine ⟨fun l o ins ⟨st, hs, hm⟩ => (uniq st hs).2 l o ins hm, rfl, fun _ => ⟨⟨_, rfl⟩, fun _ _ => ?_⟩⟩
      rw [← Bool.not_eq_true, StepOut.fails_iff]
      exact fun ⟨st, hs, hf⟩ => (uniq st hs).1 hf

/-- **An unguarded collective's step** offers what the machine says it does. If the lanes it meets are at its line, naming
its barrier if it is one, it waits for the whole warp; if they are all there it goes on. -/
theorem meeting (plain : Plain d) (h : Valid (ℓ.env d c t) s r z) (hc : d.body[s.pc]? = some (none, i)) (hm : i.mask.isSome)
    (mask : i.maskAt (ℓ.env d c t) s = full) :
    ∃ x ins, offer (ℓ.env d c t) s = some ⟨s.pc, x⟩ ∧ (BarAt d s.pc → x = 0) ∧
      (∀ l o ins', Meets r l o ins' → l = (ℓ.env d c t).meet full s.meets ∧ o = ⟨s.pc, x⟩ ∧ ins' = ins) ∧
      (r.own[0]?).bind (·[0]?) = some (.meet ((ℓ.env d c t).meet full s.meets) ⟨s.pc, x⟩ ins) ∧
      ((∀ q o, ins q = some o → o.site = s.pc ∧ (BarAt d s.pc → o.arg = 0)) ∨ r.fails = false →
        (∃ w, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[(ℓ.env d c t).meet full s.meets],
          .read .weak (.wait (.reached ((ℓ.env d c t).peers full))) w⟩)) ∧ ((∀ q, (ins q).isSome) → r.fails = false)) := by
  have ok := plain.at_ hc
  have hc' : (ℓ.env d c t).code[s.pc]? = some (none, i) := hc
  obtain ⟨told, pick, h⟩ := valid_line hc' h
  have all {p : Offer → Bool} {ins : Offers} (h : ∀ q o, ins q = some o → p o = true) : ins.all p = true := by
    simp only [Offers.all, List.all_eq_true, List.mem_finRange, forall_const]
    intro q; cases hq : ins q <;> simp [h q _, hq]
  have sites {ins : Offers} (good : ∀ q o, ins q = some o → o.site = s.pc ∧ (BarAt d s.pc → o.arg = 0)) : MeetOk s ins = true :=
    all fun q o hq => by simp [(good q o hq).1]
  cases i <;> simp only [lineOk, Bool.false_eq_true] at ok <;> simp only [Instr.mask, Option.isSome_none, Bool.false_eq_true] at hm
  case bar b n f =>
    split at ok <;> simp_all only [Instr.bar.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _›
    have hid : s.barId (ℓ.env d c t) (.imm 0) = some 0 := by simp [TState.barId, TState.val]
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _, -, _, h3, h⟩ := h
    cases hid.symm.trans h1; cases h2; cases h3
    obtain ⟨h1, h2, h3⟩ := met_holds h mask (by simp [barEvs, BarForm.sync_waits])
    refine ⟨0, _, by simp [offer, hc', hid], fun _ => rfl, h1, h2, fun good => ?_⟩
    obtain ⟨wait, clean⟩ := h3 (good.imp_left fun good => ⟨sites good, all fun q o hq => by simp [(good q o hq).2 hc]⟩)
    exact ⟨wait, fun _ => clean _ rfl⟩
  case shfl md dst p a b c' m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, -, y', -, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := met_holds h mask (by simp)
    refine ⟨x % 2 ^ 32, _, by simp [offer, hc', hx], fun hb => by unfold BarAt at hb; rw [hc] at hb; simp at hb, h1, h2, fun good => ?_⟩
    obtain ⟨wait, clean⟩ := h3 (good.imp_left fun good => ⟨sites good, rfl⟩)
    refine ⟨wait, fun full => ?_⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (full ⟨(shflSrc md (ℓ.env d c t).lane y y').1 % 32, Nat.mod_lt _ (by decide)⟩)
    have := clean _ (congrArg (Option.map _) ho)
    exact this
  case redux o e dst a m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := met_holds h mask (by simp)
    refine ⟨x % 2 ^ 32, _, by simp [offer, hc', hx], fun hb => by unfold BarAt at hb; rw [hc] at hb; simp at hb, h1, h2, fun good => ?_⟩
    obtain ⟨wait, clean⟩ := h3 (good.imp_left fun good => ⟨sites good, rfl⟩)
    exact ⟨wait, fun _ => clean _ rfl⟩

/-- Only a collective meets, at the word of its thread's count, which the step advances. -/
theorem Meets.counted (h : Valid (ℓ.env d c t) s r z) {l o ins} (hm : Meets r l o ins) :
    (∃ μ, l = (ℓ.env d c t).meet μ s.meets) ∧ (∃ g i, d.body[s.pc]? = some (g, i) ∧ i.mask.isSome) ∧
      z.meets = s.meets + 1 := by
  obtain ⟨g, i, hc, f⟩ := Warp.stepFacts h
  obtain ⟨st, hs, hm⟩ := hm
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨m, g1, hl, -, -⟩ := f.meet l o ins ⟨k, j, by simp [hk, hj]⟩
  exact ⟨⟨_, hl⟩, ⟨g, i, hc, m⟩, by simpa [g1, m] using f.meets⟩

/-- A plain kernel's record holds one blocking event at a stage, alone in it, and it is a wait at a
collective's word. -/
theorem waits {V : Vars} {env : Env Reg Loc} {c m pc : Nat} {r : StepOut Loc} (h : Shape V env c m pc r) {k j : Nat}
    {a : Access Loc Empty .thread} (ha : (r.own[k]?).bind (·[j]?) = some (.acc a)) (hb : a.op.blocks = true) :
    r.own[k]? = some [.acc a] ∧ j = 0 ∧ ∃ μ, (∃ o ins, Meets r (env.meet μ m) o ins) ∧ (∃ u, (r.own[0]?).bind (·[1]?) =
        some (.acc ⟨[env.meet μ m], .rmw .weak .rendezvousArrive none u⟩)) ∧
      (k = 1 ∧ (∃ w, a = ⟨[env.meet μ m], .read .weak (.wait (.reached (env.peers μ))) w⟩) ∨
        k = 3 ∧ ∃ ins u0 w0 u w, r = barRec env m pc ins u0 w0 u w ∧
          a = ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
  cases h with
  | quiet => simp at ha
  | exit | failed => rcases k with _ | k <;> rcases j with _ | j <;> simp at ha
  | data hd =>
    rcases k with _ | k <;> simp at ha
    cases hd _ (List.mem_of_getElem? ha) <;> cases hb
  | bad => rcases k with _ | _ | k <;> rcases j with _ | j <;> simp at ha
  | meet μ x ins u w | short μ x ins u w =>
    rcases k with _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [StepOut.fail, meetRec] at ha
    · subst ha; cases hb
    · subst ha; exact ⟨rfl, rfl, μ, ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩, ⟨_, rfl⟩, .inl ⟨rfl, _, rfl⟩⟩
  | bar ins u0 w0 u w =>
    rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [barRec] at ha <;> subst ha <;> cases hb
    · exact ⟨rfl, rfl, full, ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩, ⟨_, rfl⟩, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, rfl, full, ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩, ⟨_, rfl⟩, .inr ⟨rfl, _, _, _, _, _, rfl, rfl⟩⟩

end Lachesis.Lockstep
