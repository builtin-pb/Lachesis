import Kernels.MoeGemmSecond.Rules
import Proofs.Kit.Input

/-! # The rules for the host's numbers, the exit, and meetings -/

namespace Lachesis.MoeGemmSecond
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

section
variable {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem can_ld (h : Setup k d) {s : State} {w x v : Nat} {sp : Win} {a : Src Reg} {fp : Fp} (hs : At s pc m cl b) (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .ld .weak sp w [x] a)) (ha : opd (win t) b a = some v)
    (he : (env k d t).bytes sp w w v = some fp) : ∃ r z, Valid (env k d t) s r z :=
  progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by rw [List.length_singleton, Env.elems_one, he]; rfl)

/-- A load of the host's bytes. -/
theorem Go.fixed (h : Setup k d) {w x v a' : Nat} {sp : Win} {a : Src Reg} {fp : Fp} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .ld .weak sp w [x] a)) (ha : opd (win t) b a = some v)
    (he : (env k d t).bytes sp w w v = some fp) (hf : fp ≠ [] ∧ ∀ l ∈ fp, Fixed k l) (hl : fp.length = w) (hi : ∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a' / 256 ^ j % 256)) (hv : a' < 256 ^ w)
    (cont : Go k d t n (pc + 1) m cl ((x, a') :: b) F) : Go k d t (n + 1) pc m cl b F := by
  refine .step (h.text t) hp hc (fun s hs => let ⟨_, _, hv⟩ := can_ld h hs hp hc ha he; let ⟨c, p, h⟩ := took (hs.fetch (h.text t) hp hc) rfl hv; ⟨c, p, _, _, h⟩) fun s r z hs ht _ => ?_
  obtain ⟨l, u, y, rfl, hg, hrd, rfl⟩ := valid_ld (hs.fetch (h.text t) hp hc) (valid_of (hs.fetch (h.text t) hp hc) ht.choose_spec.choose_spec)
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hg
  cases hg
  have hq : Quiet k ⟨[[.acc ⟨fp, .read .weak .ret u⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, hf⟩⟩
  by_cases ho : Heard k d ⟨[[.acc ⟨fp, .read .weak .ret u⟩]], []⟩
  · obtain ⟨y', rfl, hy⟩ := ho _ (.head _) fp u (.head _) hf.2 a' hi
    obtain rfl : y = a' := by
      simp only [Loaded] at hrd
      rw [hrd, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; norm_num, ← hl, hy, hl, Nat.mod_eq_of_lt (by assumption)]
    have := (hs.set x y).next
    exact .inl ⟨none, some F, _, _, Rest cl, ⟨hq, ho, hs.mt, rfl⟩, ⟨this.pc, rfl, this.kn, this.rest⟩, by rw [show ((s.set x y).adv).meets = m from hs.mt]; exact cont⟩
  · exact .inr ⟨none, hq, ho⟩

/-- A parameter. -/
theorem Go.param (h : Setup k d) {i w x v : Nat} {a : Src Reg} (q : Var) (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] a)) (ha : opd (win t) b a = some v) (hv : v = 2 ^ 18 * (i + 1))
    (hq : pars[i]? = some q) (hw : q.size = w) (h0 : 0 < w) (hal : q.align % w = 0) (cont : Go k d t n (pc + 1) m cl ((x, k.arg i) :: b) F) : Go k d t (n + 1) pc m cl b F := by
  subst hv
  have hn : q.name = parName i := by
    have hi : i < 10 := (List.getElem?_eq_some_iff.1 hq).1
    exact (h.dec.shape i hi q hq).2.1
  have hpq : d.params[i]? = some q := by rw [h.params]; exact hq
  refine .fixed h hp hc ha (h.parBytes t q hq hw h0 hal) ⟨?_, ?_⟩ (by simp) ?_ ?_ cont
  · intro e; have := congrArg List.length e; simp at this; omega
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    exact .inl ⟨q, List.mem_of_getElem? hq, j, by rw [hw]; exact List.mem_range.1 hj, by rw [hn]⟩
  · intro j l hl
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_range] at hl
    obtain ⟨j', hj', rfl⟩ := hl
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.getElem_range]
    rw [← hn]
    exact KLaunch.init_arg h.admits (by rw [h.params]; exact h.par_names) hpq j
  · have := KLaunch.field_arg h.admits hpq
    rw [Nat.field, pow_zero, Nat.div_one, hw] at this
    rw [← this]; exact Nat.mod_lt _ (by positivity)

theorem count_lt (h : Setup k d) {g : Nat} (hg : g < 32) : count k g ≤ M k ∧ M k < 2 ^ 26 := by
  have h1 := h.host.fits g hg; have h2 := h.host.room.2.2
  unfold tiled at h1; omega

/-- The count of an expert. -/
theorem Go.count (h : Setup k d) {g x v : Nat} {a : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .ld .weak (.sp .global) 4 [x] a)) (ha : opd (win t) b a = some v) (hv : v = k.arg 0 + 4 * g) (hg : g < 32)
    (cont : Go k d t n (pc + 1) m cl ((x, MoeGemmSecond.count k g) :: b) F) : Go k d t (n + 1) pc m cl b F := by
  subst hv
  obtain ⟨h4, hw⟩ := h.host.counts
  have hb := h.glBytes t (KLaunch.Written.buffer hw) (a := k.arg 0 + 4 * g) (w := 4) (by omega) (by omega) (by decide) (by omega)
  obtain ⟨-, hlen, hj⟩ := h.gl_get (KLaunch.Written.buffer hw) (a := k.arg 0 + 4 * g) (w := 4) (by omega) (by omega)
  have hc4 := count_lt h hg
  refine .fixed h hp hc ha hb ⟨fun e => (by rw [e] at hlen; cases hlen), fun l hl => ?_⟩ hlen (fun j l hl => ?_) (by omega) cont
  · obtain ⟨j, hj, hl⟩ := mem_gl hl
    exact .inr ⟨4 * g + j, by omega, by rw [← Nat.add_assoc]; exact hl⟩
  · exact KLaunch.Holds.init h.admits (h.wordHolds hw (by omega) (by omega)) ((hj j l).1 hl).1 ((hj j l).1 hl).2

theorem Go.exit (h : Setup k d) (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .exit)) : Go k d t (n + 2) pc m cl b [] := by
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hr⟩ _ => ?_
  cases hr
  refine .inl ⟨none, some [], _, [], (fun _ => True), ⟨⟨rfl, .inr ⟨_, rfl, trivial⟩⟩, fun _ h => ?_, hs.mt, rfl⟩, ⟨rfl, rfl, nofun, trivial⟩, fun s' hs' => .inl ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 h
    intro _ _ h; cases List.mem_singleton.1 h
  · simp [Exited, hs'.pc]
  · exact Exited.stuck (by simp [Exited, hs'.pc])

/-! ## Meetings -/

theorem syncEvs_eq (h : Setup k d) {s : State} (hs : At s pc m cl b) (x : Nat) (ord : Bool) (told : Told) : syncEvs (env k d t) s full x ord told = met t.1 (wp t) m pc x ord told := by
  simp only [syncEvs, meetEv, hs.pc, hs.mt, h.peers t, met]; rfl

/-- What a meeting's step does: its checks fail, or it makes its record. -/
theorem meet_split (h : Setup k d) {s z : State} {r : Rec} {i : Instr Reg} {mk : Src Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (hs : At s pc m cl b)
    (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295) (hr : meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z)) :
    (r = ⟨[[.meet (.meet t.1 (wp t) full m) ⟨pc, x⟩ told.ins], [.fail]], []⟩ ∧ (MeetOk s told.ins && ok) = false) ∨
      ∃ rest', r = ⟨met t.1 (wp t) m pc x ord told ++ rest', []⟩ ∧ ∀ s'', s' = some s'' → rest' = rest ∧ z = { s''.adv with meets := s.meets + 1 } := by
  simp only [meetStep, hk, hs.kn.opd (h.text t) hv, show 4294967295 % 2 ^ 32 = full from rfl, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, -, rfl, rfl⟩ := hr
  cases hn : MeetOk s told.ins && ok with
  | false => exact .inl ⟨by simp [StepOut.fail, meetEv, hs.pc, hs.mt]; rfl, rfl⟩
  | true =>
    cases s' with
    | some s' => exact .inr ⟨rest, by simp [syncEvs_eq h hs], fun s'' e => by cases e; exact ⟨rfl, rfl⟩⟩
    | none => exact .inr ⟨rest ++ [[.fail]], by simp [syncEvs_eq h hs, StepOut.fail], nofun⟩

theorem meet_can (h : Setup k d) {s : State} {i : Instr Reg} {mk : Src Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (hs : At s pc m cl b)
    (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295) : ∃ r z, meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) := by
  simp only [meetStep, hk, hs.kn.opd (h.text t) hv, Option.bind_eq_bind, Option.bind_some, show 4294967295 % 2 ^ 32 = full from rfl, guard, full_names, ↓reduceIte, Option.pure_def]
  exact ⟨_, _, rfl⟩

/-- What a meeting tells that is as it should be. -/
theorem Right.of_mem {c w m : Nat} {a : Act} {o ins} {st} {own u} (hr : Right c w m a ⟨st :: own, u⟩) (hm : Ev.meet (.meet c w full m) o ins ∈ st) (q : Fin 32) : ∃ o', ins q = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off c q, o'.arg = v :=
  hr st (.head _) o ins hm q

theorem Right.met {c w m p x : Nat} {a : Act} {ord told own u} (hr : Right c w m a ⟨met c w m p x ord told ++ own, u⟩) (q : Fin 32) : ∃ o', told.ins q = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off c q, o'.arg = v :=
  hr _ (.head _) ⟨p, x⟩ told.ins (.head _) q

theorem all_of {ins : Offers} {p : Offer → Bool} (h : ∀ q, ∀ o, ins q = some o → p o = true) : ins.all p = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  cases hq : ins q with
  | none => rfl
  | some o => exact h q o hq

/-- **One rule for all meetings**: if the step is a meeting's, of the action's line and offer, and nothing goes wrong in it where all is as it should be, what is left is what follows it. -/
theorem Go.meet (h : Setup k d) {i : Instr Reg} {ph q mm : Nat} {a : Act} {mk : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, i)) (hm : mm = m) (hsite : a.site = some pc)
    (hk : i.mask = some mk) (hv : opd (win t) b mk = some 4294967295) (hn : ∀ p q, a ≠ .tcld p q)
    (step : ∀ s, At s pc m cl b → (∃ (told : Told) (pick : Pick) (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i x ord told pick rest s' ok) ∧
      ∀ told pick r z, Instr.step (env k d t) s told pick i = some (r, z) → ∃ (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) ∧
        (∀ v ∈ a.off t.1 (ln t), x = v) ∧ ord = a.ord ∧ (Fine t.1 a told.ins → ok = true) ∧
        ((∀ q : Fin 32, ∃ o', told.ins q = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off t.1 q, o'.arg = v) → Did k d t.1 (wp t) (ln t) m a ⟨met t.1 (wp t) m pc x ord told ++ rest, []⟩ ∧ ∃ s'', s' = some s'' ∧ ∃ pc' cl' b', At { s''.adv with meets := s.meets + 1 } pc' (m + 1) cl' b' ∧ Go k d t n pc' (m + 1) cl' b' F)) :
    Go k d t (n + 1) pc m cl b (⟨ph, q, mm, a⟩ :: F) := by
  have hmt : a.meets = 1 := by rw [Act.meets, hsite]; rfl
  refine .act h hp hc hm (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨⟨told, pick, x, ord, ok, rest, s', e⟩, -⟩ := step s hs
    obtain ⟨r, z, hr⟩ := meet_can h (x := x) (ord := ord) (ok := ok) (told := told) (pick := pick) (rest := rest) (s' := s') hs hk hv
    exact ⟨told, pick, r, z, e.trans hr⟩
  · obtain ⟨x, ord, ok, rest, s', hr, ha, hd, hok, hgo⟩ := (step s hs).2 told pick r z hr
    rcases meet_split h hs hk hv hr with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine t.1 a told.ins := fun hf => by
        rw [hok hf, Bool.and_true] at hbad
        rw [MeetOk, all_of (fun q o hq => ?_)] at hbad
        · cases hbad
        · have hs' := (hf q o hq).1
          rw [hsite] at hs'; rw [hs.pc]; simpa using (Option.some.inj hs').symm
      refine ⟨.bad hsite ha hb hn, fun _ => rfl, fun ho => (hb fun q o hq => ?_).elim⟩
      obtain ⟨o', ho', h1, h2⟩ := ho.of_mem (.head _) q
      cases hq.symm.trans ho'; exact ⟨h1, h2⟩
    · subst hd
      refine ⟨.met hsite ha hn, fun hb => (hb.2 _ (.head _) _ (.tail _ (.head _))).elim, fun ho => ?_⟩
      obtain ⟨hd, s'', hs'', pc', cl', b', hz', cont⟩ := hgo ho.met
      obtain ⟨rfl, rfl⟩ := hz s'' hs''
      rw [hmt]
      exact ⟨hd, pc', cl', b', hz', cont⟩

theorem At.meet {s : State} (hs : At s pc m cl b) : At { s.adv with meets := s.meets + 1 } (pc + 1) (m + 1) cl b :=
  ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn, hs.rest⟩

theorem Go.clu (h : Setup k d) {ph q mm r r' p : Nat} {o : Wr} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .cluArrive o)) (hm : mm = m) (e : p = pc) (hr : cl = 2 * r) (e' : r' = r)
    (cont : Go k d t n (pc + 1) (m + 1) (cl + 1) b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .clu (some o) p r'⟩ :: F) := by
  subst e e' hr
  have g (s : State) (hs : At s p m (2 * r') b) : (guard (s.clu % 2 = 0) : Option Unit) = some () := by rw [At.clu hs]; simp [guard]
  have hround (s : State) (hs : At s p m (2 * r') b) : (env k d t).round (s.clu / 2) = .cround (MoeGemmSecond.ld t.1) r' := by
    rw [At.clu hs, show 2 * r' / 2 = r' by omega]; exact congrArg (Loc.cround · r') (h.clu (h.cta t))
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, by simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some]; rfl⟩, fun told pick r z hr => ?_⟩
  simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some, hround s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ => ⟨.arr, _, rfl, p + 1, _, _, ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn, by simp [Rest, TState.adv, At.clu hs]⟩, cont⟩⟩

theorem Go.cluW (h : Setup k d) {ph q mm r r' p : Nat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .cluWait)) (hm : mm = m) (e : p = pc) (hr : cl = 2 * r + 1) (e' : r' = r)
    (cont : Go k d t n (pc + 1) (m + 1) (cl + 1) b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .clu none p r'⟩ :: F) := by
  subst e e' hr
  have g (s : State) (hs : At s p m (2 * r' + 1) b) : (guard (s.clu % 2 = 1) : Option Unit) = some () := by rw [At.clu hs, show (2 * r' + 1) % 2 = 1 by omega]; rfl
  have hround (s : State) (hs : At s p m (2 * r' + 1) b) : (env k d t).round (s.clu / 2) = .cround (MoeGemmSecond.ld t.1) r' := by
    rw [At.clu hs, show (2 * r' + 1) / 2 = r' by omega]; exact congrArg (Loc.cround · r') (h.clu (h.cta t))
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, by simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some]; rfl⟩, fun told pick r z hr => ?_⟩
  simp only [Instr.step, g s hs, Option.bind_eq_bind, Option.bind_some, hround s hs, h.cluSize t] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ => ⟨.come, _, rfl, p + 1, _, _, ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn, by simp [Rest, TState.adv, At.clu hs]⟩, cont⟩⟩

theorem Go.wbar (h : Setup k d) {ph q mm p : Nat} {mk : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .barWarp mk)) (hm : mm = m) (e : p = pc) (hv : opd (win t) b mk = some 4294967295)
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .wbar p⟩ :: F) := by
  subst e
  have key (s : State) (hs : At s p m cl b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.barWarp mk) = meetStep (env k d t) s (.barWarp mk) 0 true told pick [] (some s) := by
    simp only [Instr.step, hs.kn.opd (h.text t) hv, guard, show (4294967295 % 2 ^ 32 = full) = True by decide, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine .meet h hp hc hm rfl rfl hv (by simp) fun s hs => ⟨⟨.all, .all, 0, true, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  exact ⟨0, true, true, [], some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ => ⟨by rw [List.append_nil]; exact .wbar, _, rfl, _, _, _, hs.meet, cont⟩⟩

theorem Go.tcwait (h : Setup k d) {ph q mm p : Nat} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .tcWait false)) (hm : mm = m) (e : p = pc)
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .tcwait p⟩ :: F) := by
  subst e
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, rfl⟩, fun told pick r z hr => ?_⟩
  exact ⟨0, false, true, _, some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ => ⟨.tcwait, _, rfl, _, _, _, hs.meet, cont⟩⟩

theorem Go.shfl (h : Setup k d) {ph q mm p x y v bv arg : Nat} {f : Nat → Nat} {src : Fin 32} {a e u mk : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .shfl .idx x y a e u mk)) (hm : mm = m) (e1 : p = pc)
    (hv : opd (win t) b mk = some 4294967295) (ha : opd (win t) b a = some v) (hb : opd (win t) b e = some bv) (hu : opd (win t) b u = some 31) (hs : bv = src.val) (hf : f (ln t) = v) (hlt : v < 2 ^ 32) (harg : f src = arg)
    (cont : Go k d t n (pc + 1) (m + 1) cl ((y, 1) :: (x, arg) :: b) F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .shfl p f src⟩ :: F) := by
  subst e1 hf harg
  have hsrc : shflSrc .idx (env k d t).lane bv 31 = (src.val, true) := by
    rw [hs]; have := src.isLt
    have e : src.val % 32 &&& 31 = src.val := by
      have : ∀ x : Fin 32, x.val % 32 &&& 31 = x.val := by decide
      exact this src
    simp [shflSrc, e]; omega
  have hmod : f (ln t) % 2 ^ 32 = f (ln t) := Nat.mod_eq_of_lt hlt
  have hsf : (⟨src.val % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = src := Fin.ext (Nat.mod_eq_of_lt src.isLt)
  refine .meet h hp hc hm rfl rfl hv (by simp) fun s hs => ⟨⟨.all, .all, f (ln t), false, true, _, _, by simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, hs.kn.opd (h.text t) hu, hsrc, Option.bind_eq_bind, Option.bind_some, hmod]; rfl⟩, fun told pick r z hr => ?_⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, hs.kn.opd (h.text t) hu, hsrc, hsf, Option.bind_eq_bind, Option.bind_some, hmod, ↓reduceIte] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun ho => ?_⟩
  obtain ⟨o', ho', -, harg⟩ := ho src
  rw [ho']
  refine ⟨by rw [List.append_nil]; exact .shfl, _, rfl, _, _, _, At.meet ((hs.set x o'.arg).set y 1), ?_⟩
  rw [harg (f src) (by simp [Act.off])]; exact cont

/-- The election of the lane that the launch says, `v` telling whether it is this one. -/
theorem Go.elect (h : Setup k d) {ph q mm p' x y W v : Nat} {mk : Src Reg} (hp : Nat.blt pc 1536 = true) (hv : (if W = ln t then 1 else 0) = v) (hc : line pc = (none, .elect x y mk)) (hm : mm = m) (e1 : p' = pc)
    (hk : opd (win t) b mk = some 4294967295) (hW : W = Elected k t.1 (wp t)) (cont : Go k d t n (pc + 1) (m + 1) cl ((y, v) :: (x, W) :: b) F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .elect p'⟩ :: F) := by
  subst e1 hv hW
  have led : (env k d t).elected full = some (Fin.ofNat 32 (k.leader t.1 (wp t) full)) := KLaunch.env_elected k d t.1 (by have := h.nthreads; have := t.2.isLt; omega)
  have me : (Fin.ofNat 32 (k.leader t.1 (wp t) full) = (env k d t).lane) = (Elected k t.1 (wp t) = ln t) := propext Fin.ext_iff
  have key (s : State) (hs : At s p' m cl b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.elect x y mk) =
      meetStep (env k d t) s (.elect x y mk) 0 false told pick [] (some ((s.set x (Elected k t.1 (wp t))).set y (if Elected k t.1 (wp t) = ln t then 1 else 0))) := by
    simp only [Instr.step, hs.kn.opd (h.text t) hk, show 4294967295 % 2 ^ 32 = full from rfl, led, me, Option.bind_eq_bind, Option.bind_some]; rfl
  refine .meet h hp hc hm rfl rfl hk (by simp) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  exact ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ => ⟨by rw [List.append_nil]; exact .elect, _, rfl, _, _, _, At.meet ((hs.set _ _).set _ _), cont⟩⟩

end

end Lachesis.MoeGemmSecond
