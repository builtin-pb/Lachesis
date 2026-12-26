import Kernels.TopK.Right
import Kernels.TopK.Sym
import Proofs.Kit.Finish

/-! # The worlds of a launch's runs and of its stalls -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}

theorem line_tame (h : Setup k d) (t : Thread k) {pc : Nat} {g : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[pc]? = some (g, i)) : tame (g, i) = true ∧ kind (g, i) = true :=
  have hm : (g, i) ∈ d.body := List.mem_of_getElem? hc
  ⟨List.all_eq_true.1 h.dec.tame _ hm, List.all_eq_true.1 h.dec.kinds _ hm⟩

theorem noCancel (h : Setup k d) : ∀ t, ((k.prog d).env t).NoCancel := fun t g a mb cm hm => by
  have := List.all_eq_true.1 h.dec.kinds _ hm
  cases g <;> simp [kind] at this

/-- A line that fails says nothing of the parameter. -/
theorem fail_ok (h : Setup k d) {t : Thread k} {s z : TState Reg} {r : Rec} (hf : Fails (env k d t) s r z) : Ok k d t s r := by
  intro g sem w ds a hc _ j v ⟨fp, sem', hj⟩
  have ht := (line_tame h t hc).1
  simp only [tame, Bool.and_eq_true] at ht
  obtain ⟨hg, ha⟩ := ht
  have hg : g = none := by simpa using hg
  subst hg
  cases a with
  | imm n =>
    obtain ⟨rfl, -⟩ := hf.of_set hc (by simp [Guard.srcs, Instr.srcs, TState.val])
    rcases j with _ | j <;> simp at hj
  | _ => simp at ha

theorem issuesP {e : Env Reg Loc} {Ok : TState Reg → Rec → Prop} : ∀ {rs : List Rec} {s z : TState Reg}, Lachesis.Issues e s rs z → (∀ (i : Nat) r s0 s1, rs[i]? = some r → Lachesis.Next e s0 r s1 → Ok s0 r) → IssuesP e Ok s rs z
  | [], _, _, h, _ => h
  | r :: rs, s, z, ⟨y, hn, h⟩, hok => ⟨y, hn, hok 0 r s y rfl hn, issuesP h fun i r s0 s1 hi => hok (i + 1) r s0 s1 (by simpa using hi)⟩

/-- **Program lines go on in the text up to an exit.** -/
theorem exit_step (h : Setup k d) {t : Thread k} {s z : TState Reg} {r : Rec} (hv : Valid (env k d t) s r z) (hf : r.fails = false) (hx : Exited (env k d t) z) : r = ⟨[[.exit]], []⟩ := by
  obtain ⟨g, i, hc, hF⟩ := Warp.stepFacts hv
  have hlen : (env k d t).code.length = 16466 := h.dec.length
  have hpc : s.pc < 16466 := by have := (List.getElem?_eq_some_iff.1 hc).1; omega
  have hz : 16466 ≤ z.pc := by
    by_contra hn
    have : z.pc < (env k d t).code.length := by omega
    rw [Exited, List.getElem?_eq_getElem this] at hx; cases hx
  obtain ⟨ht, hk⟩ := line_tame h t hc
  have hex : i = .exit → r = ⟨[[.exit]], []⟩ := by
    rintro rfl
    have hg : g = none := by cases g with
      | none => rfl
      | some => simp [kind] at hk
    subst hg
    unfold Valid at hv
    rw [hc] at hv
    obtain ⟨c, hs'⟩ := hv
    simp [step, Instr.step, Guard.eval] at hs'
    exact hs'.1.symm
  by_cases hie : i = .exit
  · exact hex hie
  exfalso
  have hlast : s.pc ≠ 16465 := fun he => by
    have : (env k d t).code[16465]? = some (none, .exit) := h.dec.last
    rw [he] at hc; rw [this] at hc; cases hc; exact hie rfl
  have hpcs := hF.pc hf
  unfold Warp.nextPc at hpcs
  split at hpcs
  · have hb := Nat.le_of_ble_eq_true (show Nat.blt _ 16466 = true by cases g <;> simpa [tame] using ht)
    cases hpcs; omega
  · cases g <;> simp [kind] at hk
  · exact hie rfl
  · cases hpcs
  · have := Option.some.inj hpcs; omega
  · cases hpcs

/-- A step of a meeting that fails leaves the thread at the next line or at its end. -/
theorem meet_past {e : Env Reg Loc} {s z : TState Reg} {i : Instr Reg} {x : Nat} {told : Lachesis.Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option (TState Reg)} {ok : Bool} {r : Rec} (hr : ∀ st ∈ rest, Ev.fail ∉ st)
    (h : meetStep e s i x false told pick rest s' ok = some (r, z)) (hf : r.fails = true) : z.pc = s.pc + 1 ∨ z.pc = e.code.length := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  have hp : (s.past e i pick).pc = s.pc + 1 ∨ (s.past e i pick).pc = e.code.length := by simp only [TState.past]; split <;> simp
  cases hb : (MeetOk s told.ins && ok) with
  | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Prod.mk.injEq] at h; rw [← h.2]; exact hp
  | true =>
    cases s' with
    | none => simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Prod.mk.injEq] at h; rw [← h.2]; exact hp
    | some y =>
      simp only [hb, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at h
      obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (h.1 ▸ hf)
      simp only [syncEvs, meetEv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with (rfl | rfl) | h1
      · simp at h2
      · simp at h2
      · exact (hr st h1 h2).elim

/-- A line of the text that fails leaves the thread at the next line or at its end. -/
theorem fail_past (h : Setup k d) {t : Thread k} {s z : TState Reg} {r : Rec} (hv : Valid (env k d t) s r z) (hf : r.fails = true) : z.pc = s.pc + 1 ∨ z.pc = (env k d t).code.length := by
  obtain ⟨g, i, hc, -⟩ := Warp.stepFacts hv
  obtain ⟨-, hk⟩ := line_tame h t hc
  by_cases hq : i.quiet = true
  · rw [hv.quiet hc hq] at hf; cases hf
  unfold kind at hk; split at hk <;> first
    | (cases hk; done)
    | (rename_i heq; cases heq; exact absurd rfl hq)
    | (rename_i heq; cases heq)
  · rcases barSync_step hc rfl hv with ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, -, -, rfl⟩
    · simp [barRec, StepOut.fails] at hf
    · exact .inr rfl
  all_goals
    obtain ⟨told, pick, hs⟩ := Flow.took hc rfl hv
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, _, hs⟩ := hs; exact meet_past (by simp) hs hf
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, _, hs⟩ := hs; exact meet_past (by simp) hs hf
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, _, _, _, _, _, hs⟩ := hs; exact meet_past (by simp) hs hf
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, _, hs⟩ := hs; exact meet_past (by simp) hs hf
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, _, hs⟩ := hs; exact meet_past (by simp) hs hf
  · obtain ⟨_, _, _, _, _, -, -, -, rfl, -⟩ := step_cpBulk hs
    simp [tileRec, StepOut.fails] at hf

/-- **What a thread issues is a path of its tree**, the parameter read as the launch gives it. -/
theorem path_of (h : Setup k d) {t : Thread k} {rs : List Rec} {z : TState Reg} (hI : IssuesP (env k d t) (Ok k d t) (env k d t).start rs z) {l : Nat} {T : Tree} (hs : Sim (env k d t) (Ok k d t) l Qb (env k d t).start T) (hl : rs.length < l) :
    ∃ T' m' c', Path (env k d t) Qb T 0 0 rs T' m' c' ∧ ((∀ r y, ¬Valid (env k d t) z r y) → Rest (env k d t) m' c' T') :=
  hs.follow (fail_ok h) hI hl

/-- The three accesses of a copy, in an execution of the runs. -/
theorem copy_events (he : (k.prog d).Executes runs G) {t : Thread k} {i : Nat} {ls ld lm : Fp} {k' : Nat} {v w : Val} (hr : (runs t)[i]? = some (tileRec ls ld lm [] k' v w)) :
    ∃ j rd cp sg, G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧
      G.ev sg = .unit j (.signal lm (.mb 0 (-k')) w) ∧ (∀ e x, G.ev e = .own t (t, i) 0 x → e = j) ∧ ∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp ∨ e = sg := by
  obtain ⟨name, hinj, hcov, hn, -⟩ := id he
  have hox : ownAt runs t i 0 0 = some (.issue .bulkMb) := by simp [ownAt, hr, tileRec]
  obtain ⟨j, hj⟩ := he.own_event hox
  have hnj : name j = .own t i 0 0 := by
    obtain ⟨n, q, h1, h2, h3⟩ := Prog.own_name hn hj
    obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    rcases q with _ | q
    · exact h2
    · simp [ownAt, hr, tileRec] at h3
  have hu (q : Nat) (b0 : Access Loc Nat .unit) (hb : ((tileRec ls ld lm [] k' v w : Rec).unit[0]?).bind (·[q]?) = some b0) : ∃ e b, name e = .unit t i 0 q ∧ G.ev e = .unit j b ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i 0)⟩ := by
    obtain ⟨e, he⟩ := hcov (.unit t i 0 q) (by
      simp only [Prog.evAt, hr, Option.bind_some]; rw [hb]; rfl)
    obtain ⟨i', b, h1, h2, h3⟩ := Prog.unit_ev hn he hr hb
    obtain rfl : i' = j := hinj (h2.trans hnj.symm)
    exact ⟨e, b, he, h1, h3⟩
  obtain ⟨rd, b0, n0, e0, h0⟩ := hu 0 ⟨ls, .read .weak (.feed .src) v⟩ (by simp [tileRec])
  obtain ⟨cp, b1, n1, e1, h1⟩ := hu 1 ⟨ld, .copy 0⟩ (by simp [tileRec])
  obtain ⟨sg, b2, n2, e2, h2⟩ := hu 2 (.signal lm (.mb 0 (-k')) w) (by simp [tileRec])
  have g0 : b0 = ⟨ls, .read .weak (.feed .src) v⟩ := by
    obtain ⟨fp, o⟩ := b0
    obtain ⟨rfl, h0⟩ := Access.mk.inj h0
    cases o <;> simp [Op.mapR] at h0; obtain ⟨rfl, rfl, rfl⟩ := h0; rfl
  have g1 : b1 = ⟨ld, .copy rd⟩ := by
    obtain ⟨fp, o⟩ := b1
    obtain ⟨rfl, h1⟩ := Access.mk.inj h1
    cases o <;> simp [Op.mapR] at h1; rw [hinj (h1.trans n0.symm)]
  have g2 : b2 = .signal lm (.mb 0 (-k')) w := by
    obtain ⟨fp, o⟩ := b2
    obtain ⟨rfl, h2⟩ := Access.mk.inj h2
    cases o <;> simp [Op.mapR, Access.signal] at h2; obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; rfl
  subst g0; subst g1; subst g2
  refine ⟨j, rd, cp, sg, hj, e0, e1, e2, fun e x he' => ?_, fun e b he' => ?_⟩
  · obtain ⟨n, q, h1, h2, h3⟩ := Prog.own_name hn he'
    obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    rcases q with _ | q
    · exact hinj (h2.trans hnj.symm)
    · simp [ownAt, hr, tileRec] at h3
  · obtain ⟨t', n', u, q, r', b', h1, h2, h3, h4, -⟩ := Prog.unit_name hn he'
    rw [hnj] at h4
    obtain ⟨rfl, rfl, -, rfl⟩ := Name.own.inj h4
    rw [hr] at h2; cases h2
    rcases q with _ | _ | _ | q
    · exact .inl (hinj (h1.trans n0.symm))
    · exact .inr (.inl (hinj (h1.trans n1.symm)))
    · exact .inr (.inr (hinj (h1.trans n2.symm)))
    · simp [tileRec] at h3

/-- **The world of an admitted execution of what the threads issue**; where the run is complete, also with each thread counted past its end. -/
theorem world_full (h : Setup k d) {T0 : Thread k → Tree} {l : Nat} (hs : ∀ t, Sim (env k d t) (Ok k d t) l Qb (env k d t).start (T0 t)) (hI : (k.prog d).Issued runs) (he : (k.prog d).Executes runs G) (ha : G.Admitted) (hl : ∀ t, (runs t).length < l)
    {n : Thread k → Nat} (hn : (∀ t, n t = (runs t).length) ∨ (∀ t, n t = (runs t).length + 1) ∧ (k.prog d).Complete runs ∧ ¬G.Failed) : World k d T0 runs G n := by
  have hlater : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t) := hI.1
  have hle : ∀ t, (runs t).length ≤ n t := fun t => by rcases hn with hn | ⟨hn, -⟩ <;> have := hn t <;> omega
  have none {t : Thread k} {r : Rec} (hr : (runs t)[n t]? = some r) : False := by
    have := (List.getElem?_eq_some_iff.1 hr).1; have := hle t; omega
  have hok : ∀ (t : Thread k) (i : Nat) r s0 s1, (runs t)[i]? = some r → Valid (env k d t) s0 r s1 → Ok k d t s0 r := fun t i r s0 s1 hi hv =>
    Warp.param_step h.dec.paired h.admits h.names h.noParam hlater he.upTo ha hi hv fun _ _ _ _ _ _ _ _ _ _ hm => he.own_event hm
  refine ⟨h, hlater, hI.2.1, he.upTo, ha, fun l => ?_, fun t => ?_, fun _ hx => he.own_event hx, fun he' => ?_, fun hr => (none hr).elim, fun hr => (none hr).elim, Warp.covered he, ?_, fun hi hr => copy_events he hr⟩
  · obtain ⟨name, -, hcov, hnm, -⟩ := id he
    obtain ⟨e, h1⟩ := hcov (.init l) (by simp [Prog.evAt])
    have h2 := hnm e
    rw [h1] at h2
    cases h3 : G.ev e with
    | init l' v => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2; exact ⟨e, v, by rw [h3, h2.1]⟩
    | own => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2
    | unit => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2
  · obtain ⟨z, hz⟩ : ∃ z, Lachesis.Issues (env k d t) (env k d t).start (runs t) z ∧ (Stall runs n → ∀ r y, ¬Valid (env k d t) z r y) := by
      rcases hn with hn | ⟨-, hc, -⟩
      · obtain ⟨z, hz⟩ := hI.1 t
        exact ⟨z, hz, fun ⟨u, hu⟩ => (hu (hn u)).elim⟩
      · obtain ⟨z, hz, hx⟩ := hc.run (hc.not_cancels (noCancel h)) t
        exact ⟨z, hz.issues, fun _ => hx.no_valid⟩
    obtain ⟨T', m', c', hp, hx⟩ := path_of h (issuesP hz.1 fun i r s0 s1 hi hn => hn.elim (hok t i r s0 s1 hi) (fail_ok h)) (hs t) (hl t)
    exact ⟨T', m', c', hp, fun hst _ => hx (hz.2 hst)⟩
  · obtain ⟨i', j, r, h0, hr, -⟩ := he.upTo.own_at he'
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    exact (List.getElem?_eq_some_iff.1 hr).1.le.trans (hle _)
  · rintro ⟨u, hu⟩ t i r - hr
    exact he.quiet (hn.resolve_left fun hn => hu (hn u)).2.2 t r (List.mem_of_getElem? hr)

/-- An access that waits is a read, of a record that issues nothing. -/
theorem Desc.waits (h : Setup k d) {t : Thread k} {m c : Nat} {r : Rec} (hd : Desc (env k d t) m c r) {k' j : Nat} {fp : Fp} {o : Op Empty .thread} (hx : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) (ho : o.blocks = true) :
    r.unit = [] ∧ fp ≠ [] ∧ ∃ s q v, o = .read s (.wait q) v := by
  rcases hd with hq | hd | hf | hb
  · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at hx
    · rw [h1] at hx
      rcases k' with _ | k'
      · have h2 := hq _ (List.mem_of_getElem? (by simpa using hx))
        cases o with
        | read s u v =>
          cases s <;> cases u <;> simp only [QuietEv] at h2
          cases ho
        | _ => exact h2.elim
      · simp at hx
  · cases hd with
    | ld | st =>
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨⟨f, v⟩, h1, h2⟩ := hx; cases h2; cases ho
      · simp at hx
    | atom hby | mbInit hby | expect hby => rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx; obtain ⟨rfl, rfl⟩ := hx; cases ho
    | poll hby => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, bytes_ne hby, _, _, _, rfl⟩
    | coll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, by simp, _, _, _, rfl⟩
    | bar => rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, by simp, _, _, _, rfl⟩
    | arr => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, by simp, _, _, _, rfl⟩
    | await => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, by simp, _, _, _, rfl⟩
    | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx
    | pick | mapa => simp at hx
    | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
  · subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
  · cases hb with
    | off | arg => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hx
    | lone => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> first | (cases ho; done) | exact ⟨rfl, by simp, _, _, _, rfl⟩

/-- The events past the first values are finitely many. -/
theorem finite_events {runs : Thread k → List Rec} {F : Type} {H : Exec (ids (Thread k) Nat Nat Loc) F} (hx : (k.prog d).ExecutesUpTo runs H) : {e : F | ¬H.IsInit e}.Finite := by
  obtain ⟨name, hinj, -, hn, -⟩ := id hx
  have h1 := hx.finite_own (Q := fun e => ∃ t r k' x, H.ev e = .own t r k' x) fun _ h => h
  have h2 : {e : F | ∃ i b, H.ev e = .unit i b}.Finite := by
    have hS : (⋃ t : Thread k, ⋃ i : Fin (runs t).length, ⋃ u : Fin ((runs t)[i].unit.length), ⋃ j : Fin ((runs t)[i].unit[u].length), ({Name.unit t i u j} : Set (Name (Thread k) Loc))).Finite :=
      Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
    refine (hS.preimage hinj.injOn).subset fun e ⟨i, b, he⟩ => ?_
    obtain ⟨t, n, u, j, r, b0, h1, h2, h3, -⟩ := Prog.unit_name hn he
    obtain ⟨hlt, h2⟩ := List.getElem?_eq_some_iff.1 h2
    subst h2
    obtain ⟨us, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨hu, h4⟩ := List.getElem?_eq_some_iff.1 h4
    subst h4
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 h5
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨t, ⟨n, hlt⟩, ⟨u, hu⟩, ⟨j, hj⟩, h1⟩
  refine (h1.union h2).subset fun e he => ?_
  cases h : H.ev e with
  | init l v => exact (he ⟨_, _, h⟩).elim
  | own => exact .inl ⟨_, _, _, _, h⟩
  | unit => exact .inr ⟨_, _, h⟩

/-- Each place has a last write. -/
theorem last_at {F : Type} {H : Exec (ids (Thread k) Nat Nat Loc) F} (hx : (k.prog d).ExecutesUpTo runs H) (ha : H.Admitted) {l : Loc} (hi : ∃ e v, H.ev e = .init l v) : ∃ w, LastAt H l w := by
  obtain ⟨e0, v0, h0⟩ := hi
  have hw0 : H.Writes e0 := by simp [Exec.Writes, Exec.acc?, h0]
  have hl0 : H.In e0 l := by simp [Exec.In, Exec.fp, h0]
  have hfin : {e | H.Writes e ∧ H.In e l ∧ ¬H.IsInit e}.Finite := (finite_events hx).subset fun e h => h.2.2
  by_cases hne : ∃ e, H.Writes e ∧ H.In e l ∧ ¬H.IsInit e
  swap
  · refine ⟨e0, hw0, hl0, fun w' h1 h2 h3 => ?_⟩
    have hi : H.IsInit w' := by by_contra h; exact hne ⟨w', h1, h2, h⟩
    by_cases he : w' = e0
    · subst he; exact ha.wf.co_irrefl _ h3
    · exact ha.co_cycle h3 (ha.wf.co_init w' e0 hi hw0 ⟨l, h2, hl0⟩ he)
  obtain ⟨p, hp, hmax⟩ := hfin.toFinset.exists_max_image (fun a => (hfin.toFinset.filter (H.co · a)).card) (by obtain ⟨e, he⟩ := hne; exact ⟨e, by simpa using he⟩)
  have hp' : H.Writes p ∧ H.In p l ∧ ¬H.IsInit p := by simpa using hp
  refine ⟨p, hp'.1, hp'.2.1, fun w' h1 h2 h3 => ?_⟩
  by_cases hi : H.IsInit w'
  · exact ha.co_cycle h3 (ha.wf.co_init w' p hi hp'.1 ⟨l, h2, hp'.2.1⟩ (by rintro rfl; exact hp'.2.2 hi))
  have hw' : w' ∈ hfin.toFinset := by simpa using ⟨h1, h2, hi⟩
  refine absurd (Finset.card_lt_card (s := hfin.toFinset.filter (H.co · p)) (t := hfin.toFinset.filter (H.co · w')) ⟨fun y hy => ?_, fun hs => ?_⟩) (Nat.not_lt.2 (hmax w' hw'))
  · obtain ⟨hy, hyp⟩ := Finset.mem_filter.1 hy
    have hy' : H.Writes y ∧ H.In y l ∧ ¬H.IsInit y := by simpa using hy
    exact Finset.mem_filter.2 ⟨hy, ha.wf.co_trans _ _ _ hyp h3 ⟨l, hy'.2.1, h2⟩⟩
  · exact ha.wf.co_irrefl p (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hp, h3⟩))).2

open private early from Proofs.Kit.Warp.Inputs in
/-- The parameter's loads give the launch's values in a stall too: they come before any line that may wait or fail. -/
theorem param_hang (h : Setup k d) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs G) {D : E → Prop} (hh : G.HangAt D) : Warp.Inputs k d runs := by
  have early := h.dec.early
  -- before the sixth line nothing fails, and no line after it leads back
  have quiet {t : Thread k} : ∀ {rs : List Rec} {s z : TState Reg}, Run (env k d t) s rs z → z.pc < 6 → s.pc < 6 ∧ ∀ r ∈ rs, r.fails = false := by
    intro rs
    induction rs with
    | nil => intro s z hz hp; obtain rfl : z = s := hz; exact ⟨hp, nofun⟩
    | cons r rs ih =>
      intro s z ⟨y, hv, hz⟩ hp
      obtain ⟨h1, h2⟩ := ih hz hp
      obtain ⟨g, i, hc, hF⟩ := Warp.stepFacts hv
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 early
      have hlen : (env k d t).code.length = 16466 := h.dec.length
      have hi := List.all_eq_true.1 h4 ((g, i), s.pc) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
      by_cases h0 : s.pc < 6
      · refine ⟨h0, List.forall_mem_cons.2 ⟨hv.quiet hc ?_, h2⟩⟩
        simp only [h0, ite_true] at hi
        cases i <;> first | rfl | cases hi
      · exfalso
        cases hf : r.fails with
        | true => rcases fail_past h hv hf with h5 | h5 <;> omega
        | false =>
          simp only [h0, ite_false] at hi
          have hsucc : (Warp.succs s.pc g i).all (6 ≤ ·) = true := by
            split at hi
            · contradiction
            · exact hi
          rcases Warp.nextPc_mem (hF.pc hf) with hm | hm
          · have : 6 ≤ y.pc := of_decide_eq_true (List.all_eq_true.1 hsucc _ hm)
            omega
          · omega
  obtain ⟨H, hp, ha, -⟩ := hh.2.2.2.2
  intro t i s0 r s1 hri hv hpre
  classical
  refine Warp.param_step h.dec.paired h.admits h.names h.noParam hr.later (he.performs (he.before hh) hp) ha hri hv ?_
  intro g sem k' ds a hc j fp sem' v hj
  obtain ⟨e, he'⟩ := he.own_event hj
  refine ⟨⟨e, Warp.param_done early he hh hpre (quiet hpre ?_).2 hv hc he'⟩, hp.own he'⟩
  by_contra h0
  obtain ⟨-, h4⟩ := Bool.and_eq_true_iff.1 early
  have hi := List.all_eq_true.1 h4 (_, s0.pc) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
  simp [h0] at hi

/-- **The world of a stall**: each thread counted up to its first record that is not done. -/
theorem world_hang (h : Setup k d) {T0 : Thread k → Tree} {l : Nat} (hs : ∀ t, Sim (env k d t) (Ok k d t) l Qb (env k d t).start (T0 t)) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs G) {D : E → Prop} (hh : G.HangAt D)
    (hfail : ∀ e t r k', D e → G.ev e ≠ .own t r k' .fail)
    (hend : ∀ t, (∀ e, G.thOf e = some t → D e) → ∃ z, Run (env k d t) (env k d t).start (runs t) z ∧ ∀ r y, ¬Valid (env k d t) z r y) (hl : ∀ t, (runs t).length < l) :
    ∃ (H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}) (n : Thread k → Nat), World k d T0 runs H n ∧ ∃ t, n t < (runs t).length := by
  obtain ⟨H, hp, ha, hblk⟩ := hh.2.2.2.2
  have hbef := he.before hh
  have hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, _, _, _, h, _⟩ := id he; exact h
  have hup : (k.prog d).ExecutesUpTo runs H := he.performs hbef hp
  have hP : Warp.Inputs k d runs := param_hang h hr he hh
  -- the first record that is not done
  let U : Thread k → Nat → Prop := fun t i => ∃ e k' x, G.ev e = .own t (t, i) k' x ∧ ¬D e
  let n : Thread k → Nat := fun t => if hx : ∃ i, U t i then Nat.find hx else (runs t).length
  have hdone {t : Thread k} {i : Nat} (hi : i < n t) {e k' x} (hev : G.ev e = .own t (t, i) k' x) : D e := by
    by_contra hd
    have hx : ∃ i, U t i := ⟨i, e, k', x, hev, hd⟩
    simp only [n, dite_eq_left hx] at hi
    exact Nat.find_min hx hi ⟨e, k', x, hev, hd⟩
  have hfst {t : Thread k} {i : Nat} (h : U t i) : n t ≤ i ∧ U t (n t) := by
    have hx : ∃ i, U t i := ⟨i, h⟩
    simp only [n, dite_eq_left hx]; exact ⟨Nat.find_min' hx h, Nat.find_spec hx⟩
  -- the wait there
  have hwait {t : Thread k} {i : Nat} (h : U t i) : ∃ b k' a, G.WaitsAt D b ∧ G.ev b = .own t (t, n t) k' (.acc a) ∧ a.op.blocks = true := by
    obtain ⟨-, e, k', x, hev, hd⟩ := hfst h
    obtain ⟨b, hb, hbe⟩ := hh.held e ⟨_, _, _, _, hev⟩ hd
    have hbt : ∃ i' k1 y, G.ev b = .own t (t, i') k1 y ∧ i' ≤ n t := by
      rcases hbe with rfl | hpo
      · exact ⟨_, _, _, hev, le_rfl⟩
      · obtain ⟨t', r', _, k1, _, y, _, h1, -, -⟩ := id hpo
        obtain ⟨i', _, _, rfl, -⟩ := he.upTo.own_at h1
        obtain ⟨rfl, h2⟩ := he.upTo.po_at hpo h1 hev
        exact ⟨i', _, _, h1, by omega⟩
    obtain ⟨i', k1, y, h1, h2⟩ := hbt
    have : i' = n t := by
      rcases Nat.lt_or_eq_of_le h2 with h3 | h3
      · exact (hb.1 (hdone h3 h1)).elim
      · exact h3
    subst this
    have hbl := hb.2.1
    cases y with
    | acc a => exact ⟨b, k1, a, hb, h1, by
        have : (a.op.mapR Empty.elim : Op E .thread).blocks = a.op.blocks := by
          obtain ⟨_, o⟩ := a
          cases o with
          | read s u v => cases u <;> rfl
          | rmw s u b v => rcases b with _ | b <;> [rfl; (cases b <;> rfl)]
          | _ => rfl
        rw [← this]; simpa [Exec.blocks, Exec.acc?, h1] using hbl⟩
    | _ => simp [Exec.blocks, Exec.acc?, h1] at hbl
  have hpath : ∀ t, ∃ T' m' c', Path (env k d t) Qb (T0 t) 0 0 (runs t) T' m' c' ∧ ((runs t).length ≤ n t → Rest (env k d t) m' c' T') := fun t => by
    have issues {z} (hz : Run (env k d t) (env k d t).start (runs t) z) : IssuesP (env k d t) (Ok k d t) (env k d t).start (runs t) z := by
      have := Warp.runP_prefix hz fun _ _ _ _ hi hv hpre => hP hi hv hpre
      clear hz
      have key : ∀ {rs : List Rec} {s z : TState Reg}, Warp.RunP (env k d t) (Ok k d t) s rs z → IssuesP (env k d t) (Ok k d t) s rs z := by
        intro rs
        induction rs with
        | nil => intro s z h; exact h
        | cons r rs ih => intro s z ⟨y, h1, h2, h3⟩; exact ⟨y, .inl h1, h2, ih h3⟩
      exact key this
    by_cases hx : ∃ i, U t i
    · obtain ⟨i, hx⟩ := hx
      obtain ⟨z, hz⟩ := hr.1 t
      obtain ⟨T', m', c', h1, -⟩ := path_of h (issues hz) (hs t) (hl t)
      refine ⟨T', m', c', h1, fun hle => ?_⟩
      obtain ⟨-, e, k', x, hev, -⟩ := hfst hx
      obtain ⟨_, _, r, h2, h3, -⟩ := he.upTo.own_at hev
      obtain ⟨-, rfl⟩ := Prod.mk.inj h2
      have := (List.getElem?_eq_some_iff.1 h3).1; omega
    · obtain ⟨z, hz, hxz⟩ := hend t fun e h => by
        by_contra hd
        cases hev : G.ev e with
        | own t' r k' x =>
          obtain ⟨i, _, _, rfl, -⟩ := he.upTo.own_at hev
          obtain rfl : t' = t := by simpa [Exec.thOf, hev] using h
          exact hx ⟨i, e, k', x, hev, hd⟩
        | init => exact hd (hh.1 e ⟨_, _, hev⟩)
        | unit j a =>
          obtain ⟨t', i, _, x, _, _, hj⟩ := he.unit_issuer hev
          obtain rfl : t' = t := by simpa [Exec.thOf, hev, hj] using h
          exact hd (hh.2.2.1 e j (by by_contra hdj; exact hx ⟨i, j, 0, x, hj, hdj⟩) (by simp [Exec.issueOf, hev]))
      obtain ⟨T', m', c', h1, h2⟩ := path_of h (issues hz) (hs t) (hl t)
      exact ⟨T', m', c', h1, fun _ => h2 hxz⟩
  have hdesc {t : Thread k} {i : Nat} {r : Rec} (hri : (runs t)[i]? = some r) : ∃ m c, Desc (env k d t) m c r := by
    obtain ⟨T', m', c', hp', -⟩ := hpath t
    exact ⟨_, _, hp'.desc (words h t) i r hri⟩
  have own {x : {e // D e}} {t r k' y} : H.ev x = .own t r k' y ↔ G.ev x.1 = .own t r k' y := hp.own_iff
  have hini : ∀ l, ∃ e v, H.ev e = .init l v := fun l => by
    obtain ⟨name, -, hcov, hnm, -⟩ := id he
    obtain ⟨e, h1⟩ := hcov (.init l) (by simp [Prog.evAt])
    have h2 := hnm e
    rw [h1] at h2
    have h4 : ∃ v, G.ev e = .init l v := by
      cases h3 : G.ev e with
      | init l' v => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2; exact ⟨v, by rw [h2.1]⟩
      | own => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2
      | unit => rw [h3] at h2; simp [Prog.evAt, Event.mapE] at h2
    obtain ⟨v, h4⟩ := h4
    refine ⟨⟨e, hh.1 e ⟨_, _, h4⟩⟩, v, ?_⟩
    have h5 := hp.1 ⟨e, hh.1 e ⟨_, _, h4⟩⟩
    replace h5 := h5.trans h4
    cases h6 : H.ev ⟨e, hh.1 e ⟨_, _, h4⟩⟩ <;> rw [h6] at h5 <;> simp [Event.mapE] at h5
    rw [h5.1, h5.2]
  have hat {t : Thread k} {r : Rec} (hri : (runs t)[n t]? = some r) : U t (n t) := by
    have hx : ∃ i, U t i := by
      by_contra hx
      simp only [n, dite_eq_right hx] at hri
      simp at hri
    exact (hfst hx.choose_spec).2
  refine ⟨H, n, ⟨h, hr.later, hr.2.1, hup, ha, hini, fun t => ?_, fun hi hx => ?_, fun {e t i k' x} hev => ?_, fun {t r} hri => ?_, fun {t r} hri => ?_, ?_, fun _ {t i r} hi hri => ?_, fun {t i ls ld lm k' v w} hi hri => ?_⟩, ?_⟩
  · obtain ⟨T', m', c', h1, h2⟩ := hpath t; exact ⟨T', m', c', h1, fun _ => h2⟩
  · obtain ⟨e, hev⟩ := he.own_event hx
    exact ⟨⟨e, hdone hi hev⟩, own.2 hev⟩
  · by_contra hn
    have hev' := own.1 hev
    have hx : ∃ i, U t i := by
      by_contra hx
      simp only [n, dite_eq_right hx] at hn
      obtain ⟨_, _, r, h1, h2, -⟩ := he.upTo.own_at hev'
      obtain ⟨-, rfl⟩ := Prod.mk.inj h1
      have := (List.getElem?_eq_some_iff.1 h2).1; omega
    obtain ⟨b, k1, a, hb, h1, -⟩ := hwait hx.choose_spec
    exact hb.1 (hbef b e.1 e.2 (Prog.po_own hro h1 hev' (.inl (by omega))))
  · obtain ⟨b, k1, a, hb, h1, h2⟩ := hwait (hat hri)
    obtain ⟨_, j, r', h3, h4, h5⟩ := he.upTo.own_at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj h3
    obtain rfl := Option.some.inj (hri.symm.trans h4)
    obtain ⟨m, c, hd⟩ := hdesc hri
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    exact ⟨(hd.waits h h5 h2).1, st, List.mem_of_getElem? h6, a, List.mem_of_getElem? h7, h2⟩
  · obtain ⟨b, k1, ⟨fp, o⟩, hb, h1, h2⟩ := hwait (hat hri)
    obtain ⟨_, j, r', h3, h4, h5⟩ := he.upTo.own_at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj h3
    obtain rfl := Option.some.inj (hri.symm.trans h4)
    obtain ⟨m, c, hd⟩ := hdesc hri
    obtain ⟨-, hne, s, q, v, rfl⟩ := hd.waits h h5 h2
    refine ⟨k1, j, fp, s, q, v, h5, hne, fun k'' j' x hlt hx => ?_, fun z hz hall hev => ?_⟩
    · obtain ⟨e, he'⟩ := he.own_event (show ownAt runs t (n t) k'' j' = some x by simpa [ownAt, hri] using hx)
      exact ⟨⟨e, hb.2.2 e (Prog.po_own hro he' h1 (.inr ⟨rfl, hlt⟩))⟩, own.2 he'⟩
    · refine Exec.AnswersLast.not_blocked (H := H) ⟨z, hz, ?_, fun w l hbl hw hwl hlast => ?_, ?_⟩ (hblk b hb trivial)
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨w, g1, g2, g3⟩ := last_at hup ha (hini l)
        exact ⟨w, l, by simpa [Exec.In, Exec.fp, h1, Ev.fp] using hl, g1, g2, g3⟩
      · exact hall w l (by simpa [Exec.In, Exec.fp, h1, Ev.fp] using hbl) ⟨hw, hwl, hlast⟩
      · simp [h1, Exec.acc?, Op.mapR, Op.withVal, Op.answers, hev]
  · intro a t i k1 l s u k' j' sem N v hev hlt hx
    have hev' := own.1 hev
    obtain ⟨e, he'⟩ := he.own_event hx
    exact ⟨⟨e, hbef e a.1 a.2 (Prog.po_own hro he' hev' (.inr ⟨rfl, hlt⟩))⟩, own.2 he'⟩
  · by_contra hf
    obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (Bool.not_eq_false _ ▸ hf)
    obtain ⟨k1, h3⟩ := List.mem_iff_getElem?.1 h1
    obtain ⟨j, h4⟩ := List.mem_iff_getElem?.1 h2
    obtain ⟨e, hev⟩ := he.own_event (show ownAt runs t i k1 j = some .fail by simp [ownAt, hri, h3, h4])
    exact hfail e _ _ _ (hdone hi hev) hev
  · obtain ⟨j, rd, cp, sg, e1, e2, e3, e4, e5, e6⟩ := copy_events he hri
    have dj : D j := hdone hi e1
    have du {e : E} {b} (h : G.ev e = .unit j b) : D e := hh.2.2.1 e j dj (by simp [Exec.issueOf, h])
    have unit {x : {e // D e}} {b : Access Loc {e // D e} .unit} {b' : Access Loc E .unit} (h : G.ev x.1 = .unit j b') (hb : (⟨b.fp, b.op.mapR Subtype.val⟩ : Access Loc E .unit) = b') : H.ev x = .unit ⟨j, dj⟩ b := by
      have h7 := (hp.1 x).trans h
      cases h6 : H.ev x with
      | unit i b0 =>
        rw [h6] at h7
        simp only [Event.mapE, Event.unit.injEq] at h7
        obtain ⟨h7, h8⟩ := h7
        have hi : i = ⟨j, dj⟩ := Subtype.ext h7
        subst hb
        obtain ⟨fp, o⟩ := b0; obtain ⟨fp', o'⟩ := b
        obtain ⟨rfl, h8⟩ := Access.mk.inj h8
        rw [hi]; congr 2
        cases o <;> cases o' <;> simp [Op.mapR] at h8 ⊢
        all_goals first | exact h8 | exact Subtype.ext h8 | trivial
      | init => rw [h6] at h7; simp [Event.mapE] at h7
      | own => rw [h6] at h7; simp [Event.mapE] at h7
    refine ⟨⟨j, dj⟩, ⟨rd, du e2⟩, ⟨cp, du e3⟩, ⟨sg, du e4⟩, own.2 e1, unit e2 rfl, unit e3 rfl, unit e4 rfl, fun e x he' => Subtype.ext (e5 _ _ (own.1 he')), fun e b he' => ?_⟩
    have h7 := hp.1 e
    rw [he'] at h7
    exact (e6 _ _ h7.symm).imp (fun h => Subtype.ext h) (·.imp (fun h => Subtype.ext h) fun h => Subtype.ext h)
  · obtain ⟨e, ⟨t, r, k', x, hev⟩, hne⟩ := hh.2.2.2.1
    obtain ⟨i, _, r', rfl, h1, -⟩ := he.upTo.own_at hev
    have := (hfst ⟨e, k', x, hev, hne⟩).1
    exact ⟨t, by have := (List.getElem?_eq_some_iff.1 h1).1; omega⟩

theorem run_last {env : Env Reg Loc} {r : Rec} : ∀ {rs : List Rec} {s z : TState Reg}, Run env s (rs ++ [r]) z → ∃ y, Valid env y r z
  | [], s, z, ⟨y, hv, h⟩ => ⟨s, by obtain rfl : z = y := h; exact hv⟩
  | _ :: rs, _, _, ⟨_, _, h⟩ => run_last (rs := rs) h

/-- **A launch whose trees have a plan is safe.** -/
theorem safe_of_plan (h : Setup k d) {T0 : Nat → Thread k → Tree} (hs : ∀ (F l : Nat) t, l ≤ F → Sim (env k d t) (Ok k d t) l Qb (env k d t).start (T0 F t)) {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {End : Nat → Mem → Prop} {N N' B F0 : Nat}
    (P : ∀ F ≥ F0, Plan h (T0 F) M0 Inp Gx D End N N' B) : (k.prog d).Safe := by
  have fuel (runs : Thread k → List Rec) : ∃ F ≥ F0, ∀ t, (runs t).length < F := by
    refine ⟨F0 + (Finset.univ.sup fun t => (runs t).length) + 1, by omega, fun t => ?_⟩
    have := Finset.le_sup (f := fun t => (runs t).length) (Finset.mem_univ t); omega
  refine ⟨⟨last N N' B + 1, fun runs hI E G he ha => ?_⟩, ?_⟩
  · obtain ⟨F, hF, hl⟩ := fuel runs
    have W := world_full h (fun t => hs F F t le_rfl) hI he ha hl (.inl fun _ => rfl)
    have hw := not_wrong (P F hF) W fun _ => le_rfl
    refine ⟨fun t => ?_, hw, fun hc => ?_⟩
    · by_contra hn
      have hi : last N N' B + 1 < (runs t).length := by omega
      obtain ⟨O, Z, rem, hs⟩ := step_at (P F hF) W t (cr (runs t) (last N N' B + 1))
      have := (hs.sound t rfl (rnd (runs t) (last N N' B + 1))).few t _ ⟨rfl, hi, rfl, rfl⟩ hi
      omega
    have W2 := world_full h (fun t => hs F F t le_rfl) hI he ha hl (n := fun t => (runs t).length + 1) (.inr ⟨fun _ => rfl, hc, fun h => hw (.inr (.inr (.inr (.inr (.inr h)))))⟩)
    have hst : Stall runs fun t => (runs t).length + 1 := ⟨((⟨0, by rw [h.nctas]; have := h.rows_pos; omega⟩, ⟨0, by rw [h.nthreads]; decide⟩) : Thread k), by simp⟩
    obtain ⟨h1, h2⟩ := not_faulty (P F hF) W2 (fun _ => Nat.le_succ _) hst fun t => by
      obtain ⟨z, hz, hx⟩ := hc.run (hc.not_cancels (noCancel h)) t
      rcases hrs : (runs t).reverse with _ | ⟨r, rs⟩
      · have : runs t = [] := by simpa using hrs
        rw [this] at hz
        obtain rfl : z = _ := hz
        exfalso
        rw [Exited, List.getElem?_eq_getElem (by rw [show (env k d t).code.length = 16466 from h.dec.length]; exact (by decide : 0 < 16466))] at hx; cases hx
      · have hl : runs t = rs.reverse ++ [r] := by rw [← List.reverse_reverse (runs t), hrs]; simp
        obtain ⟨s0, s1⟩ := run_last (hl ▸ hz)
        refine ⟨rs.reverse.length, by rw [hl]; simp [exit_step h s1 (he.quiet (fun h => hw (.inr (.inr (.inr (.inr (.inr h)))))) t _ (by rw [hl]; simp)) hx], fun j hj => by rw [hl] at hj; simp at hj ⊢; omega⟩
    rintro (h3 | h3 | h3)
    · exact hw h3
    · exact h1 h3
    · exact h2 h3
  · rintro ⟨runs, hsched, E, G, D, _, he, hh, hfail, hend⟩
    replace hh := hh.whole
    have hr := Prog.Runs.of_post hsched hend
    obtain ⟨F, hF, hl⟩ := fuel runs
    obtain ⟨H, n, W, t, ht⟩ := world_hang h (fun t => hs F F t le_rfl) hr he hh hfail (fun t hall => by
      obtain ⟨z, hz, hx⟩ := hend t; exact ⟨z, hz, (hx hall).resolve_right fun ⟨e, u, q, r, _, hc, _⟩ => he.noCancel (noCancel h) hr.1 e u q r hc⟩) hl
    have := ((P F hF).steps W (h.rw_lt t.1)).2 ⟨t, by omega⟩ |>.1 t rfl
    omega
end Lachesis.TopK
#print axioms Lachesis.TopK.safe_of_plan
