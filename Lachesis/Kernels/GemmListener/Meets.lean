import Kernels.GemmListener.MeetsTmem

/-! # The rules for meetings

In the opening (`v = 0`) a meeting must be as it should be, or the list ends. Behind it a thread goes on whatever it heard.
-/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry} {v j i mm : Nat}

/-! ## One rule for all -/

theorem syncEvs_eq (h : Setup k d) {s : State} (hs : At s pc m cl q b) (x : Nat) (ord : Bool) (told : Told) : syncEvs (env k d t) s full x ord told = met t.1 (wp t) s.meets pc x ord told := by
  simp only [syncEvs, meetEv, hs.pc, h.peers t, met]; rfl

/-- What a meeting's step does: its checks fail, or it makes its record. -/
theorem meet_split (h : Setup k d) {s z : State} {r : Rec} {i : Instr Reg} {mk : Src Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (hs : At s pc m cl q b)
    (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295) (hr : meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z)) :
    (r = ⟨[[.meet (.meet t.1 (wp t) full s.meets) ⟨pc, x⟩ told.ins], [.fail]], []⟩ ∧ z = { s.past (env k d t) i pick with meets := s.meets + 1 } ∧ (MeetOk s told.ins && ok) = false) ∨
      ∃ rest', r = ⟨met t.1 (wp t) s.meets pc x ord told ++ rest', []⟩ ∧ ∀ s'', s' = some s'' → rest' = rest ∧ z = { s''.adv with meets := s.meets + 1 } := by
  simp only [meetStep, hk, hs.opd h hv, show 4294967295 % 2 ^ 32 = full from rfl, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, -, rfl, rfl⟩ := hr
  cases hn : MeetOk s told.ins && ok with
  | false => exact .inl ⟨by simp [StepOut.fail, meetEv, hs.pc]; rfl, rfl, rfl⟩
  | true =>
    cases s' with
    | some s' => exact .inr ⟨rest, by simp [syncEvs_eq h hs], fun s'' e => by cases e; exact ⟨rfl, rfl⟩⟩
    | none => exact .inr ⟨rest ++ [[.fail]], by simp [syncEvs_eq h hs, StepOut.fail], nofun⟩

theorem arg_bad {ins : Offers} {x : Nat} (h : ArgOk x ins = false) : ∃ j o, ins j = some o ∧ o.arg ≠ x := let ⟨j, o, h1, h2⟩ := not_all h; ⟨j, o, h1, by simpa using h2⟩

/-- The model does not compare what the lanes offer. -/
def Act.lax : Act → Bool | .clu _ | .shfl | .elect => true | _ => false

/-- **One rule for all meetings**, where the step is a meeting's with the action's offer. `did` says what follows if all is well (in the opening, if all lanes came and offered what they should), `bad` if a check fails; behind a failure at a barrier of the block (`over`) the thread is at its end. -/
theorem Go.meet (h : Setup k d) {i : Instr Reg} {x : Act} {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, i)) (hs : x.isMeet = true) (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295) (hn : ∀ a, x ≠ .tcld a)
    (can : ∀ s, At s pc m cl q b → ∃ (told : Told) (pick : Pick) (u : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i u ord told pick rest s' ok)
    (step : ∀ s told pick r z, At s pc m cl q b → Instr.step (env k d t) s told pick i = some (r, z) → ∃ (u : Nat) (ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State),
      meetStep (env k d t) s i u x.ord told pick rest s' ok = some (r, z) ∧ (∀ o, offer (wp t) x = some o → o = u) ∧ (∀ o, x.given k t.1 q = some o → u = o) ∧
      (ok = false → x.lax = false ∧ ∃ j o, told.ins j = some o ∧ o.arg ≠ u) ∧
      ((v = 0 → Right (wp t) pc x told.ins) → ∃ s'', s' = some s'' ∧ (Stop k d t a s.meets q z (⟨v, j, pc, m, x, false⟩ :: F) ⟨met t.1 (wp t) s.meets pc u x.ord told ++ rest, []⟩ ∨
        ∃ q' cl' b', Did k d t.1 (wp t) (ln t) pc s.meets x q ⟨met t.1 (wp t) s.meets pc u x.ord told ++ rest, []⟩ (s.meets + 1) q' ∧ Plain rest ∧
          At { s''.adv with meets := s.meets + 1 } (pc + 1) (m + 1) cl' q' b' ∧ Go k d t a n (pc + 1) (m + 1) cl' q' b' F)))
    (bad : ∀ s pick, At s pc m cl q b → (v = 0 → x.lax = false) →
      (∃ f b', (∀ i n, x ≠ .barSync i n) ∧ At { s.past (env k d t) i pick with meets := s.meets + 1 } (pc + 1) (m + 1) cl { q with fl := f } b' ∧ Go k d t a n (pc + 1) (m + 1) cl { q with fl := f } b' F) ∨
        ∃ i' n', x = .barSync i' n' ∧ i.holds = true ∧ i.dsts = [] ∧ 0 < n) :
    Go k d t a (n + 1) pc m cl q b (⟨v, j, pc, m, x, false⟩ :: F) := by
  refine .step h hp hc (fun s ha => ?_) fun s r z ha ⟨told, pick, hr⟩ => ?_
  · obtain ⟨told, pick, u, ord, ok, rest, s', e⟩ := can s ha
    have : ∃ r, meetStep (env k d t) s i u ord told pick rest s' ok = some r := by
      simp only [meetStep, hk, ha.opd h hv, Option.bind_eq_bind, Option.bind_some, guard, show 4294967295 % 2 ^ 32 = full from rfl, (by decide : ∀ l : Fin 32, full.testBit l = true) (env k d t).lane, ↓reduceIte, Option.pure_def]
      exact ⟨_, rfl⟩
    obtain ⟨⟨r, z⟩, hr⟩ := this
    exact ⟨told, pick, r, z, e.trans hr⟩
  obtain ⟨u, ok, rest, s', hr, ho, hgv, hok, good⟩ := step s told pick r z ha hr
  have ho' : ∀ v, offer (wp t) x = some v → u = v := fun v e => (ho v e).symm
  have wrong (hb : (MeetOk s told.ins && ok) = false) : ∃ (j : Fin 32) (o : Offer), told.ins j = some o ∧ (o.site ≠ pc ∨ x ≠ .elect ∧ x ≠ .shfl ∧ x ≠ .clu true ∧ x ≠ .clu false ∧ o.arg ≠ u) := by
    rcases Bool.and_eq_false_iff.1 hb with hb | hb
    · obtain ⟨j, o, h1, h2⟩ := not_all hb
      exact ⟨j, o, h1, .inl (by rw [← ha.pc]; simpa using h2)⟩
    · obtain ⟨hl, j, o, h1, h2⟩ := hok hb
      exact ⟨j, o, h1, .inr ⟨(by rintro rfl; cases hl), (by rintro rfl; cases hl), (by rintro rfl; cases hl), (by rintro rfl; cases hl), h2⟩⟩
  by_cases hw : v = 0 ∧ ¬Right (wp t) pc x told.ins
  · obtain ⟨rfl, hw⟩ := hw
    rcases meet_split h ha hk hv hr with ⟨rfl, -, hb⟩ | ⟨rest', rfl, -⟩
    · exact .inr (.bad rfl hs ha.mt ho' hgv (wrong hb) hw)
    · exact .inr (.meet rfl hs ha.mt ho' hgv hw)
  have hw : v = 0 → Right (wp t) pc x told.ins := fun e => not_not.1 fun h => hw ⟨e, h⟩
  have heeds {own : List (List (Ev Loc))} (e : ∀ st ∈ own, ∀ l o ins, Ev.meet l o ins ∈ st → ins = told.ins) : v = 0 → x.isMeet = true → Heeds ⟨own, []⟩ (Right (wp t) pc x) :=
    fun e0 _ st hy l o ins hm => by rw [e st hy l o ins hm]; exact hw e0
  rcases meet_split h ha hk hv hr with ⟨rfl, rfl, hb⟩ | ⟨rest', rfl, hz⟩
  · have hl : v = 0 → x.lax = false := fun e => by
      rcases Bool.and_eq_false_iff.1 hb with hb | hb
      · obtain ⟨j, o, h1, h2⟩ := not_all hb
        have h2 : o.site ≠ pc := by rw [← ha.pc]; simpa using h2
        obtain ⟨o', h3, h4, _⟩ := hw e j; exact (h2 (by cases h1.symm.trans h3; exact h4)).elim
      · exact (hok hb).1
    have hd (f : Bool) := Did.bad (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (m := s.meets) (q := q) (q' := { q with fl := f }) hs (wrong hb) hgv rfl hn
    rcases bad s pick ha hl with ⟨f, b', hx, hz, cont⟩ | ⟨i', n', hx, hi, hd0, h0⟩
    · exact .inl ⟨some ⟨v, j, pc, m, x, false⟩, _, _, _, _, _, F, .did ha.mt nofun (hd f) (heeds (by simp)) (by rintro _ _ rfl; cases hs) (fun i n e => (hx i n e).elim), hz, cont⟩
    · refine .inl ⟨some ⟨v, j, pc, m, x, false⟩, _, 1952, m + 1, cl, b, [], .over ha.mt nofun (hd q.fl) hx (by simp [StepOut.fails]), ⟨?_, by simp [ha.mt]; omega, ?_, ha.clu⟩, fun z hz => ?_⟩
      · simp [TState.past, hi, h.length t]
      · intro y u hy; simp only [TState.past, hd0, List.not_mem_nil, ↓reduceIte]; exact ha.kn hy
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
        exact .inl ⟨rfl, by simp [Exited, hz.pc, h.length t]⟩
  · obtain ⟨s'', hs'', hg⟩ := good hw
    obtain ⟨rfl, rfl⟩ := hz s'' hs''
    rcases hg with hg | ⟨q', cl', b', hd, hf, hz, cont⟩
    · exact .inr hg
    · refine .inl ⟨some ⟨v, j, pc, m, x, false⟩, _, _, _, _, _, F, .did ha.mt nofun hd (heeds ?_) (by rintro _ _ rfl; cases hs) (fun _ _ _ => ?_), hz, cont⟩
      · intro st hst l o ins hm
        rcases List.mem_append.1 hst with hst | hst
        · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl
          · simp at hm; exact hm.2.2
          · simp at hm
        · rcases hf st hst _ hm with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      · refine Bool.eq_false_iff.2 fun hg => ?_
        obtain ⟨st, hst, hm⟩ := StepOut.fails_iff.1 hg
        rcases List.mem_append.1 hst with hst | hst
        · simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl <;> simp at hm
        · rcases hf st hst _ hm with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

theorem At.met (hs : At s pc m cl q b) : At { s.adv with meets := s.meets + 1 } (pc + 1) (m + 1) cl q b := ⟨congrArg (· + 1) hs.pc, by simp [hs.mt]; omega, hs.kn, hs.clu⟩

/-- A meeting that tells the thread nothing. -/
theorem Go.noDst (h : Setup k d) {i : Instr Reg} {x : Act} {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, i)) (hs : x.isMeet = true) (hl : x.lax = false) (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295)
    (hn : (∀ a, x ≠ .tcld a) ∧ ∀ i n, x ≠ .barSync i n) (hi : i.dsts = [] ∧ i.holds = false)
    (step : ∀ s, At s pc m cl q b → (∃ (told : Told) (pick : Pick) (u : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i u ord told pick rest s' ok) ∧
      ∀ told pick r z, Instr.step (env k d t) s told pick i = some (r, z) → ∃ (u : Nat) (ok : Bool) (rest : List (List (Ev Loc))), meetStep (env k d t) s i u x.ord told pick rest (some s) ok = some (r, z) ∧
        (∀ o, x.given k t.1 q = some o → u = o) ∧ (ok = false → ∃ j o, told.ins j = some o ∧ o.arg ≠ u) ∧ Plain rest ∧
        Did k d t.1 (wp t) (ln t) pc s.meets x q ⟨GemmListener.met t.1 (wp t) s.meets pc u x.ord told ++ rest, []⟩ (s.meets + 1) q)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, pc, m, x, false⟩ :: F) := by
  refine .meet h hp hc hs hk hv hn.1 (fun s ha => (step s ha).1) (fun s told pick r z ha hr => ?_) fun s pick ha _ => .inl ⟨q.fl, b, hn.2, ⟨?_, by simp [ha.mt]; omega, ?_, ha.clu⟩, cont⟩
  · obtain ⟨u, ok, rest, hr, hgv, hok, hf, hd⟩ := (step s ha).2 told pick r z hr
    exact ⟨u, ok, rest, _, hr, fun o e => (by cases x <;> first | (cases e; done) | (cases hl; done)), hgv, fun e => ⟨hl, hok e⟩, fun _ => ⟨s, rfl, .inr ⟨q, cl, b, hd, hf, ha.met, cont⟩⟩⟩
  · simp [TState.past, hi.2, ha.pc]
  · intro y u hy; simp only [TState.past, hi.1, List.not_mem_nil, ↓reduceIte]; exact ha.kn hy

/-- An election: it names the warp's lane if the checks pass; else the lane goes by whatever number `u` its register holds. -/
theorem Go.vote (h : Setup k d) {x y : Nat} {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .elect x y mk)) (hv : opd (win t) b mk = some 4294967295)
    (cont : Go k d t a n (pc + 1) (m + 1) cl { q with fl := decide (ln t = el t) } ((y, if ln t = el t then 1 else 0) :: (x, el t) :: b) F)
    (bad : v ≠ 0 → ∀ u z, Go k d t a n (pc + 1) (m + 1) cl { q with fl := u != 0 } ((y, u) :: (x, z) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, pc, m, .elect, false⟩ :: F) := by
  have key {s : State} (hs : At s pc m cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.elect x y mk) = meetStep (env k d t) s (.elect x y mk) 0 false told pick [] (some ((s.set x (el t)).set y (if ln t = el t then 1 else 0))) := by
    have e : ((⟨el t, chosen_lt _ _⟩ : Fin 32) = (env k d t).lane) = (ln t = el t) := by rw [Fin.ext_iff]; exact propext eq_comm
    simp only [Instr.step, hs.opd h hv, show 4294967295 % 2 ^ 32 = full from rfl, h.elected t, Option.bind_eq_bind, Option.bind_some, e]
  refine .meet h hp hc rfl rfl hv nofun (fun s hs => ⟨.all, .all, 0, false, true, _, _, key hs _ _⟩) (fun s told pick r z hs hr => ?_) fun s pick hs hv => .inl ⟨pick.num ([x, y].idxOf y) != 0, _, nofun, ⟨by simp [TState.past, Instr.holds, hs.pc], by simp [hs.mt]; omega, ?_, hs.clu⟩, bad (fun e => nomatch hv e) (pick.num ([x, y].idxOf y)) (pick.num ([x, y].idxOf x))⟩
  · rw [key hs] at hr
    exact ⟨_, _, _, _, hr, nofun, fun _ e => Option.some.inj e, nofun, fun _ => ⟨_, rfl, .inr ⟨{ q with fl := decide (ln t = el t) }, cl, _, by rw [List.append_nil]; exact .elect, nofun, let z := ((hs.set x (el t)).set y (if ln t = el t then 1 else 0)).met; ⟨z.pc, z.mt, z.kn, z.clu⟩, cont⟩⟩⟩
  · intro r u hr
    simp only [TState.past, Instr.dsts, List.mem_cons, List.not_mem_nil, or_false]
    rw [List.lookup_cons, List.lookup_cons] at hr
    by_cases e : r = y
    · subst e; simpa using hr
    · by_cases e' : r = x
      · subst e'; rw [beq_eq_false_iff_ne.2 e] at hr; simpa using hr
      · rw [beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 e'] at hr; rw [ite_eq_right (by simp [e, e'])]; exact hs.kn hr

/-! ## The opening -/

/-- Lane 0 tells the warp's number. -/
theorem Go.shfl (h : Setup k d) {x y : Nat} {u z e mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .shfl .idx x y u z e mk)) (hi : i = pc) (hm : mm = m) (hv : opd (win t) b mk = some 4294967295) (ha : opd (win t) b u = some (wp t)) (hb : opd (win t) b z = some 0) (he : opd (win t) b e = some 31)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q ((y, 1) :: (x, wp t) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨0, j, i, mm, .shfl, false⟩ :: F) := by
  subst hi hm
  have hw : wp t % 2 ^ 32 = wp t := Nat.mod_eq_of_lt (by have := h.tid t; change t.2.val / 32 < _; omega)
  have hsrc : shflSrc .idx (env k d t).lane 0 31 = (0, true) := by simp [shflSrc]
  refine .meet h hp hc rfl rfl hv nofun (fun s hs => ⟨.all, .all, wp t, false, true, _, _, by simp only [Instr.step, hs.opd h ha, hs.opd h hb, hs.opd h he, hsrc, Option.bind_eq_bind, Option.bind_some, hw]; rfl⟩) (fun s told pick r z hs hr => ?_) fun s pick hs hv => nomatch hv rfl
  simp only [Instr.step, hs.opd h ha, hs.opd h hb, hs.opd h he, hsrc, Option.bind_eq_bind, Option.bind_some, hw, ↓reduceIte] at hr
  refine ⟨_, _, _, _, hr, fun o e => (Option.some.inj e).symm, nofun, nofun, fun ho => ?_⟩
  obtain ⟨o, h1, -, h2⟩ := ho rfl 0
  have h2 : o.arg = wp t := h2 _ rfl
  rw [show (⟨0 % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = 0 from rfl, h1, Option.map_some, h2]
  exact ⟨_, rfl, .inr ⟨q, cl, _, by rw [List.append_nil]; exact .shfl, nofun, ((hs.set x (wp t)).set y 1).met, cont⟩⟩
theorem Go.elect0 (h : Setup k d) {x y : Nat} {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .elect x y mk)) (hi : i = pc) (hm : mm = m) (hv : opd (win t) b mk = some 4294967295)
    (cont : Go k d t a n (pc + 1) (m + 1) cl { q with fl := decide (ln t = el t) } ((y, if ln t = el t then 1 else 0) :: (x, el t) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨0, j, i, mm, .elect, false⟩ :: F) := by
  subst hi hm
  exact .vote h hp hc hv cont fun h => (h rfl).elim
theorem Go.cluArr (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .cluArrive .relaxed)) (hi : i = pc) (hm : mm = m)
    (cont : Go k d t a n (pc + 1) (m + 1) 1 q b F) : Go k d t a (n + 1) pc m 0 q b (⟨0, j, i, mm, .clu true, false⟩ :: F) := by
  subst hi hm
  have g (s : State) (hs : At s i mm 0 q b) : (guard (s.clu % 2 = 0) : Option Unit) = some () := by rw [hs.clu]; rfl
  refine .meet h hp hc rfl (mk := .imm full) rfl rfl nofun (fun s hs => ⟨.all, .all, 0, false, true, _, _, by simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some]; rfl⟩) (fun s told pick r z hs hr => ?_) fun s pick hs hv => nomatch hv rfl
  simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some, hs.clu, show (env k d t).round (0 / 2) = .cround (bl k t.1 0) 0 from congrArg (Loc.cround · 0) (h.clu_eq t.1)] at hr
  exact ⟨_, _, _, _, hr, nofun, nofun, nofun, fun _ => ⟨_, rfl, .inr ⟨q, 1, b, .arr, by simp [Plain], ⟨congrArg (· + 1) hs.pc, by simp [hs.mt]; omega, hs.kn, rfl⟩, cont⟩⟩⟩
theorem Go.cluWait (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .cluWait)) (hi : i = pc) (hm : mm = m)
    (cont : Go k d t a n (pc + 1) (m + 1) 2 q b F) : Go k d t a (n + 1) pc m 1 q b (⟨0, j, i, mm, .clu false, false⟩ :: F) := by
  subst hi hm
  have g (s : State) (hs : At s i mm 1 q b) : (guard (s.clu % 2 = 1) : Option Unit) = some () := by rw [hs.clu]; rfl
  refine .meet h hp hc rfl (mk := .imm full) rfl rfl nofun (fun s hs => ⟨.all, .all, 0, false, true, _, _, by simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some]; rfl⟩) (fun s told pick r z hs hr => ?_) fun s pick hs hv => nomatch hv rfl
  simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some, hs.clu, h.cluSize t, show (env k d t).round (1 / 2) = .cround (bl k t.1 0) 0 from congrArg (Loc.cround · 0) (h.clu_eq t.1)] at hr
  exact ⟨_, _, _, _, hr, nofun, nofun, nofun, fun _ => ⟨_, rfl, .inr ⟨q, 2, b, .come, by simp [Plain], ⟨congrArg (· + 1) hs.pc, by simp [hs.mt]; omega, hs.kn, rfl⟩, cont⟩⟩⟩

/-! ## Anywhere -/

/-- The lane goes by the number `u` in its register, which is any where the election failed. -/
theorem Go.elect (h : Setup k d) {x y : Nat} {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .elect x y mk)) (hi : i = pc) (hm : mm = m) (hv : opd (win t) b mk = some 4294967295)
    (cont : ∀ u z, Go k d t a n (pc + 1) (m + 1) cl { q with fl := u != 0 } ((y, u) :: (x, z) :: b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .elect, false⟩ :: F) := by
  subst hi hm
  refine .vote h hp hc hv ?_ fun _ => cont
  have := cont (if ln t = el t then 1 else 0) (el t)
  rwa [show ((if ln t = el t then 1 else 0) != 0) = decide (ln t = el t) by split <;> simp [*]] at this
theorem Go.wbar (h : Setup k d) {mk : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .barWarp mk)) (hi : i = pc) (hm : mm = m) (hv : opd (win t) b mk = some 4294967295)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .wbar, false⟩ :: F) := by
  subst hi hm
  have key {s : State} (hs : At s i mm cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.barWarp mk) = meetStep (env k d t) s (.barWarp mk) 0 true told pick [] (some s) := by
    simp only [Instr.step, hs.opd h hv, Option.bind_eq_bind, Option.bind_some, show (guard (4294967295 % 2 ^ 32 = full) : Option Unit) = some () from rfl]
  refine .noDst h hp hc rfl rfl rfl hv ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s hs => ⟨⟨.all, .all, 0, true, true, _, _, key hs _ _⟩, fun told pick r z hr => ⟨0, true, [], key hs told pick ▸ hr, fun _ e => Option.some.inj e, nofun, nofun, ?_⟩⟩) cont
  rw [List.append_nil]; exact .wbar
/-- What a line at a barrier of the block does. -/
theorem bar_step (h : Setup k d) {s : State} {c : Nat} {x y : Src Reg} {id : Fin 16} {f : BarForm Reg} (hs : At s pc m cl q b) (ha : opd (win t) b x = some id.val) (hb : opd (win t) b y = some c) (hr : 0 < c ∧ c ≤ 256 ∧ c % 32 = 0) (hf : f = .arrive ∨ f = .sync) (told : Told) (pick : Pick) :
    Instr.step (env k d t) s told pick (.bar x y f) = meetStep (env k d t) s (.bar x y f) id false told pick (barEvs (.bar t.1 id) (c, none) 0 c 1 (f != .arrive) (told.own 2) (told.own 3)) (some s) (ArgOk id told.ins) := by
  have h1 : s.barId (env k d t) x = some id := by
    have e : id.val % 2 ^ 32 = id.val := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId, hs.opd h ha, Option.bind_eq_bind, Option.bind_some, e, id.isLt, ↓reduceDIte]
  have h0 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by omega)
  have h2 : (env k d t).barCount c (f != .arrive) = some c := by
    rw [Env.barCount, ite_eq_right (by omega), ite_eq_left hr.2.2]
  have h3 : Lachesis.weight (env k d t) = 1 := by unfold Lachesis.weight; rw [h.peers t]; split <;> rfl
  rcases hf with rfl | rfl <;> (simp only [Instr.step, h1, hs.opd h hb, h0, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)

theorem Go.barArr (h : Setup k d) {c c' : Nat} {x y : Src Reg} {id : Fin 16} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .bar x y .arrive)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b x = some id.val) (hb : opd (win t) b y = some c) (hc' : c' = c) (hr : 0 < c ∧ c ≤ 256 ∧ c % 32 = 0)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .barArr id c', false⟩ :: F) := by
  subst hi hm hc'
  exact .noDst h hp hc rfl rfl (mk := .imm full) rfl rfl ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s hs => ⟨⟨.all, .all, _, _, _, _, _, bar_step h hs ha hb hr (.inl rfl) _ _⟩, fun told pick r z hr' => by
    rw [bar_step h hs ha hb hr (.inl rfl)] at hr'; exact ⟨_, _, _, hr', fun _ e => Option.some.inj e, arg_bad, by simp [Plain, barEvs], .barArr⟩⟩) cont
theorem Go.barSync (h : Setup k d) {c c' : Nat} {x y : Src Reg} {id : Fin 16} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .bar x y .sync)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b x = some id.val) (hb : opd (win t) b y = some c) (hc' : c' = c) (hr : 0 < c ∧ c ≤ 256 ∧ c % 32 = 0)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 2) pc m cl q b (⟨v, j, i, mm, .barSync id c', false⟩ :: F) := by
  subst hi hm hc'
  refine .meet h hp hc rfl (mk := .imm full) rfl rfl nofun (fun s hs => ⟨.all, .all, _, _, _, _, _, bar_step h hs ha hb hr (.inr rfl) _ _⟩) (fun s told pick r z hs hr' => ?_) fun _ _ _ _ => .inr ⟨_, _, rfl, rfl, rfl, Nat.succ_pos _⟩
  rw [bar_step h hs ha hb hr (.inr rfl)] at hr'
  exact ⟨_, _, _, _, hr', nofun, fun _ e => Option.some.inj e, fun e => ⟨rfl, arg_bad e⟩, fun _ => ⟨s, rfl, .inr ⟨q, cl, b, .barSync, by simp [Plain, barEvs], hs.met, cont.mono (Nat.le_succ _)⟩⟩⟩
theorem Go.tcwait (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .tcWait false)) (hi : i = pc) (hm : mm = m) (hV : 0 < v)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .tcwait, false⟩ :: F) := by
  subst hi hm
  exact .noDst h hp hc rfl rfl (mk := .imm full) rfl rfl ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s _ => ⟨⟨.all, .all, 0, false, true, _, _, rfl⟩, fun told pick r z hr => ⟨0, true, _, hr, fun _ e => Option.some.inj e, nofun, by simp [Plain], .tcwait⟩⟩) cont
theorem Go.relinquish (h : Setup k d) (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .relinquish)) (hi : i = pc) (hm : mm = m) (hV : 0 < v)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .relinquish, false⟩ :: F) := by
  subst hi hm
  refine .noDst h hp hc rfl rfl (mk := .imm full) rfl rfl ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s _ => ⟨⟨.all, .all, _, _, _, _, _, relinquish_step h _ _⟩, fun told pick r z hr => ?_⟩) cont
  rw [relinquish_step h] at hr
  exact ⟨_, _, _, hr, fun _ e => Option.some.inj e, arg_bad, by split <;> split <;> simp [Plain], .relinquish⟩
theorem Go.alloc (h : Setup k d) {x y : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .alloc x y)) (hi : i = pc) (hm : mm = m) (ha : opd (win t) b x = some (adr (rk k t.1) ptrAt)) (hb : opd (win t) b y = some 512)
    (cont : Go k d t a n (pc + 1) (m + 1) cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨0, j, i, mm, .alloc, false⟩ :: F) := by
  subst hi hm
  refine .noDst h hp hc rfl rfl (mk := .imm full) rfl rfl ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s hs => ?_) cont
  have key := alloc_step h (q := q) (pc := i) (hs.opd h ha) (hs.opd h hb)
  refine ⟨?_, fun told pick r z hr => ?_⟩
  · rcases key .all (.all 0) with ⟨e, -⟩ | ⟨rest, e, -⟩
    · exact (e ⟨rfl, nofun⟩).elim
    · exact ⟨_, _, _, _, _, _, _, e⟩
  · rcases key told pick with ⟨-, e⟩ | ⟨rest, e, hf, hd⟩
    · rw [e] at hr; cases hr
    · rw [e] at hr; exact ⟨_, _, _, hr, fun _ e => Option.some.inj e, arg_bad, hf, hd⟩
theorem Go.dealloc (h : Setup k d) {x y : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .dealloc x y)) (hi : i = pc) (hm : mm = m) (hV : 0 < v) (ha : opd (win t) b x = some q.ptr) (hb : opd (win t) b y = some 512)
    (cont : ∀ q', Go k d t a n (pc + 1) (m + 1) cl q' b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .dealloc, false⟩ :: F) := by
  subst hi hm
  have key (s : State) (hs : At s i mm cl q b) := dealloc_step h (hs.opd h ha) (hs.opd h hb)
  by_cases h0 : q.ptr = 0
  · rw [h0] at key
    refine .noDst h hp hc rfl rfl (mk := .imm full) rfl rfl ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (fun s hs => ?_) (cont q)
    have key (told : Told) (pick : Pick) := (key s hs told pick).resolve_left fun e => by rw [span_all] at e; cases e.2.1
    refine ⟨let ⟨_, _, e⟩ := key .all .all; ⟨_, _, _, _, _, _, _, e⟩, fun told pick r z hr => ?_⟩
    obtain ⟨mine, h1, e⟩ := key told pick
    rw [e] at hr
    refine ⟨_, _, _, hr, fun _ e => h0 ▸ Option.some.inj e, arg_bad, by split <;> split <;> simp [Plain], ?_⟩
    by_cases hl : ln t = 0
    · rw [← Option.some.inj (span_all.symm.trans (h1 hl))]; exact .dealloc h0
    · have := Did.dealloc (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (p := i) (m := s.meets) (told := told) (v := told.own 2) (u := told.own 3) (x := told.own 4) (blk := pick.num 0 != 0) h0
      simp only [hl, ↓reduceIte] at this ⊢; exact this
  · have go (s : State) {r : Rec} {m' : Nat} {q' : St} (hs : At s i mm cl q b) (hl : Loose k t.1 (wp t) s.meets r) (hm' : m' = s.meets + 1 ∧ q'.slip = q.slip ∨ m' = s.meets ∧ q'.slip = q.slip + 1) (hq : q' = { q with slip := q'.slip }) :
        Step k d t a s.meets q (⟨v, j, i, mm, .dealloc, false⟩ :: F) r (some ⟨v, j, i, mm, .dealloc, false⟩) m' q' F :=
      .did hs.mt nofun (.loose h0 (.inl rfl) hl (.inr ⟨rfl, hm'⟩) (hq.trans (by rw [hq]))) (fun e => absurd e (Nat.ne_of_gt hV)) nofun nofun
    refine .frail h hp hc (.inl h0) ?_ rfl (fun s r z hs ⟨told, pick, hr⟩ => .inl ?_) fun s hs vs => ?_
    · intro x hx
      simp only [Instr.srcs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [⟨_, ha⟩, ⟨_, hb⟩]
    · rcases key s hs told pick with ⟨-, -, e⟩ | ⟨mine, h1, e⟩
      · rw [e] at hr; cases hr
      rw [e] at hr
      rcases meet_split h hs (mk := .imm full) rfl rfl hr with ⟨rfl, rfl, -⟩ | ⟨rest', rfl, hz⟩
      · refine ⟨_, q, i + 1, mm + 1, cl, b, F, go s hs ⟨by simp, by simp⟩ (.inl ⟨rfl, rfl⟩) rfl, ⟨by simp [TState.past, Instr.holds, hs.pc], by simp [hs.mt]; omega, ?_, hs.clu⟩, cont q⟩
        intro y u hy; simp only [TState.past, Instr.dsts, List.not_mem_nil, ↓reduceIte]; exact hs.kn hy
      · obtain ⟨rfl, rfl⟩ := hz s rfl
        refine ⟨_, q, i + 1, mm + 1, cl, b, F, go s hs ⟨?_, by simp⟩ (.inl ⟨rfl, rfl⟩) rfl, hs.met, cont q⟩
        by_cases hl : ln t = 0
        · have hc : ∀ l ∈ mine, l = .meet t.1 (wp t) full s.meets ∨ (∃ p q, l = .cell t.1 p q) ∨ l = pool k t.1 := fun l h2 => .inr (.inl (span_cell (h1 hl) l h2))
          cases pick.num 0 != 0 <;> simpa [met, hl] using hc
        · cases pick.num 0 != 0 <;> simp [met, hl]
    · exact ⟨_, { q with slip := q.slip + 1 }, mm + 1, F, go s hs ⟨by simp [StepOut.fail], by simp [StepOut.fail]⟩ (.inr ⟨rfl, rfl⟩) rfl, by rw [hs.mt]; rfl, cont _⟩

end Lachesis.GemmListener
