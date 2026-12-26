import Kernels.FA4Causal.Rules
import Proofs.Kit.Flow.Arith

/-! # The meetings of a warp -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

theorem syncEvs_eq (h : Setup k d q) {s : State} (hs : At s pc m b) (x : Nat) (ord : Bool) (told : Told) : syncEvs (env k d t) s full x ord told = met t.1 (wp t) m pc x ord told := by
  simp only [syncEvs, meetEv, hs.pc, hs.mt, h.peers t, met]; rfl

/-- The lane is one that the full mask names. -/
theorem mask_lane (t : Thread k) : (full % 2 ^ 32).testBit (env k d t).lane = true := by
  have : ∀ x : Fin 32, (full % 2 ^ 32).testBit x = true := by decide
  exact this _

/-- What a meeting's step does: its checks fail, or it makes its record. -/
theorem meet_split (h : Setup k d q) {s z : State} {r : Rec} {i : Instr Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (hs : At s pc m b)
    (hk : i.mask = some (.imm full)) (hr : meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z)) :
    (r = ⟨[[.meet (.meet t.1 (wp t) full m) ⟨pc, x⟩ told.ins], [.fail]], []⟩ ∧ (MeetOk s told.ins && ok) = false) ∨
      ∃ rest', r = ⟨met t.1 (wp t) m pc x ord told ++ rest', []⟩ ∧ ∀ s'', s' = some s'' → rest' = rest ∧ z = { s''.adv with meets := s.meets + 1 } := by
  simp only [meetStep, hk, show s.val (env k d t) (.imm full) = some full from rfl, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, -, rfl, rfl⟩ := hr
  rw [show full % 2 ^ 32 = full from rfl]
  cases hn : MeetOk s told.ins && ok with
  | false => exact .inl ⟨by simp [StepOut.fail, meetEv, hs.pc, hs.mt]; rfl, rfl⟩
  | true =>
    cases s' with
    | some s' => exact .inr ⟨rest, by simp [syncEvs_eq h hs], fun s'' e => by cases e; exact ⟨rfl, rfl⟩⟩
    | none => exact .inr ⟨rest ++ [[.fail]], by simp [syncEvs_eq h hs, StepOut.fail], nofun⟩

theorem meet_can {s : State} {i : Instr Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State}
    (hk : i.mask = some (.imm full)) : ∃ r z, meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) := by
  simp only [meetStep, hk, show s.val (env k d t) (.imm full) = some full from rfl, Option.bind_eq_bind, Option.bind_some, guard, mask_lane, ↓reduceIte, Option.pure_def]
  exact ⟨_, _, rfl⟩

theorem Right.met {c w m p x : Nat} {a : Act} {ord told own u} (hr : Right c w m a ⟨met c w m p x ord told ++ own, u⟩) :
    (∀ i : Fin 32, ∃ o', told.ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off w i, o'.arg = v) ∧ a.Says told.ins :=
  hr _ (.head _) ⟨p, x⟩ told.ins (.head _)

theorem all_of {ins : Offers} {p : Offer → Bool} (h : ∀ q, ∀ o, ins q = some o → p o = true) : ins.all p = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  cases hq : ins q with
  | none => rfl
  | some o => exact h q o hq

/-- A meeting where all is as it should be passes its checks. -/
theorem Fine.ok {s : State} {w : Nat} {a : Act} {ins : Offers} (hf : Fine w a ins) (hsite : a.site = some s.pc) : MeetOk s ins = true := by
  rw [MeetOk, all_of fun q o hq => ?_]
  have hs' := (hf.1 q o hq).1
  rw [hsite] at hs'; simpa using (Option.some.inj hs').symm

theorem Fine.arg {w v : Nat} {a : Act} {ins : Offers} (hf : Fine w a ins) (hv : ∀ q, a.off w q = some v) : ArgOk v ins = true :=
  all_of fun q o hq => by simpa using (hf.1 q o hq).2 v (hv q)

/-- What was heard as it should be is fine. -/
theorem fine_of {w : Nat} {a : Act} {ins : Offers} (h : (∀ i : Fin 32, ∃ o', ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off w i, o'.arg = v) ∧ a.Says ins) : Fine w a ins := by
  refine ⟨fun i o hi => ?_, h.2⟩
  obtain ⟨o', ho', h1, h2⟩ := h.1 i
  cases hi.symm.trans ho'; exact ⟨h1, h2⟩

/-- **One rule for all meetings**: if the step is a meeting's, of the action's line and offer, and nothing goes wrong in it where all is as it should be, what is left is what follows it. -/
theorem Go.meet (h : Setup k d q) {i : Instr Reg} {a : Act} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : a.site = some pc)
    (hk : i.mask = some (.imm full)) (hn : a.issues = none) (hh : ∀ r, Heeds a r)
    (step : ∀ s, At s pc m b → (∃ (told : Told) (pick : Pick) (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i x ord told pick rest s' ok) ∧
      ∀ told pick r z, Instr.step (env k d t) s told pick i = some (r, z) → ∃ (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) ∧
        (∀ v ∈ a.off (wp t) (ln t), x = v) ∧ ord = a.ord ∧ (Fine (wp t) a told.ins → ok = true) ∧
        ((∀ i : Fin 32, ∃ o', told.ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off (wp t) i, o'.arg = v) → a.Says told.ins →
          Did k q t.1 (wp t) (ln t) m a ⟨met t.1 (wp t) m pc x ord told ++ rest, []⟩ ∧ ∃ s'', s' = some s'' ∧ ∃ pc' b', At { s''.adv with meets := s.meets + 1 } pc' (m + 1) b' ∧ Go k d q t n pc' (m + 1) b' F)) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, a⟩ :: F) := by
  have hmt : a.meets = 1 := by rw [Act.meets, hsite]; rfl
  refine .act h hp hc (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨⟨told, pick, x, ord, ok, rest, s', e⟩, -⟩ := step s hs
    obtain ⟨r, z, hr⟩ := meet_can (t := t) (d := d) (s := s) (x := x) (ord := ord) (ok := ok) (told := told) (pick := pick) (rest := rest) (s' := s') hk
    exact ⟨told, pick, r, z, e.trans hr⟩
  · obtain ⟨x, ord, ok, rest, s', hr, ha, hd, hok, hgo⟩ := (step s hs).2 told pick r z hr
    rcases meet_split h hs hk hr with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine (wp t) a told.ins := fun hf => by
        rw [hok hf, Bool.and_true, hf.ok (by rw [hs.pc]; exact hsite)] at hbad
        cases hbad
      exact ⟨.bad hsite ha hb hn, fun _ => rfl, fun ho _ => (hb (fine_of (ho _ (.head _) _ _ (.head _)))).elim⟩
    · subst hd
      refine ⟨.met hsite ha hn, fun hb => (hb.2 _ (.head _) _ (.tail _ (.head _))).elim, fun ho _ => ?_⟩
      obtain ⟨hd, s'', hs'', pc', b', hz', cont⟩ := hgo ho.met.1 ho.met.2
      obtain ⟨rfl, rfl⟩ := hz s'' hs''
      rw [hmt]
      exact ⟨hd, pc', b', hz', cont⟩

theorem At.meet {s : State} (hs : At s pc m b) : At { s.adv with meets := s.meets + 1 } (pc + 1) (m + 1) b :=
  ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn, hs.rest⟩

theorem Go.shfl (h : Setup k d q) {x p v : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295))) (hxp : x ≠ p) (ha : opd 0 b a = some v) (hv : v % 2 ^ 32 = f (ln t))
    (cont : Go k d q t n (pc + 1) (m + 1) ((p, 1) :: (x, f 0) :: b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .shfl pc f 0⟩ :: F) := by
  have hsrc : shflSrc .idx (env k d t).lane 0 31 = (0, true) := by simp [shflSrc]
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295)) =
      meetStep (env k d t) s (.shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295)) (f (ln t)) false told pick [] ((told.ins 0).map fun o => (s.set x o.arg).set p 1) := by
    change ((s.val (env k d t) a).bind fun A => _) = _
    simp only [hs.kn.opd (h.text t) ha, Option.bind_some, hv, show s.val (env k d t) (.imm 0) = some 0 from rfl, show s.val (env k d t) (.imm 31) = some 31 from rfl, Option.bind_eq_bind, hsrc, ↓reduceIte]
    rfl
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun ho _ => ?_⟩
  obtain ⟨o', ho', -, harg⟩ := ho 0
  rw [ho']
  refine ⟨by rw [List.append_nil]; exact .shfl, _, rfl, _, _, At.meet ((hs.set x o'.arg).set p 1), ?_⟩
  rw [harg (f 0) (by simp [Act.off])]; exact cont

theorem Go.elect (h : Setup k d q) {r p x : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .elect r p (.imm 4294967295))) (hrp : r ≠ p) (hx : x = k.leader t.1 (wp t) full % 32)
    (cont : Go k d q t n (pc + 1) (m + 1) ((p, ind (ln t = x)) :: (r, x) :: b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .elect pc⟩ :: F) := by
  have key (s : State) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.elect r p (.imm 4294967295)) =
      meetStep (env k d t) s (.elect r p (.imm 4294967295)) 0 false told pick [] (some ((s.set r x).set p (if x = ln t then 1 else 0))) := by
    subst hx
    change ((env k d t).elected full).bind _ = _
    rw [show (env k d t).elected full = _ from k.env_elected d t.1 (by have := h.tid t; have := h.nthreads; omega)]
    exact congrArg (fun v => meetStep _ s _ 0 false told pick [] (some ((s.set r _).set p v))) (by simp only [Fin.ext_iff]; rfl)
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s _ _⟩, fun told pick r' z hr => ?_⟩
  rw [key] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨by rw [List.append_nil]; exact .elect, _, rfl, _, _, At.meet ((hs.set r x).set p _), ?_⟩⟩
  rw [show (if x = ln t then 1 else 0) = ind (ln t = x) by unfold ind; simp only [eq_comm]]
  exact cont

theorem weight_one (h : Setup k d q) : weight (env k d t) = 1 := by unfold weight; rw [h.peers t]; split <;> rfl

/-- A named barrier: 0 of all 512 threads, 2 of 416, the others of 64. -/
theorem Go.bar (h : Setup k d q) {a : Src Reg} {i : Fin 16} {cnt : Nat} {f : BarForm Reg} {w : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .bar a (.imm cnt) f)) (ha : opd 0 b a = some i.val) (hn : cnt = 0 ∨ cnt = 64 ∨ cnt = 416)
    (hf : (f = .sync ∧ w = true) ∨ (f = .arrive ∧ w = false ∧ cnt ≠ 0)) (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .bar pc i cnt w⟩ :: F) := by
  have hid (s : State) (hs : At s pc m b) : s.barId (env k d t) a = some i := by
    have e : i.val % 2 ^ 32 = i.val := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, e, i.isLt, ↓reduceDIte]
  have hsz : (env k d t).ctaSize = 512 := by
    change 32 * ((k.nthreads + 31) / 32) = 512
    rw [h.nthreads]
  have hk : (env k d t).barCount (cnt % 2 ^ 32) (f != .arrive) = some (if cnt = 0 then 512 else cnt) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -, h0⟩ <;> rcases hn with rfl | rfl | rfl <;> first | exact (h0 rfl).elim | simp [Env.barCount, hsz]
  have hm : cnt % 2 ^ 32 = cnt := by rcases hn with rfl | rfl | rfl <;> rfl
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.bar a (.imm cnt) f) =
      meetStep (env k d t) s (.bar a (.imm cnt) f) i.val false told pick ([[.acc ⟨[.bar t.1 i], .rmw (.strong (.relaxed, .release) .cta) (.bar (cnt, none) 0 (if cnt = 0 then 512 else cnt) 1) none (told.own 2)⟩]] ++
        if w then [[.acc ⟨[.bar t.1 i], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]] else []) (some s) (ArgOk i.val told.ins) := by
    change ((s.barId (env k d t) a).bind fun id => (some cnt).bind fun kk => ((env k d t).barCount (kk % 2 ^ 32) (f != .arrive)).bind fun c => _) = _
    rw [hid s hs, Option.bind_some, Option.bind_some, hk, Option.bind_some]
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> simp only [barEvs, weight_one h, hm] <;> rfl
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => hf.arg fun _ => rfl, fun _ _ => ⟨?_, _, rfl, _, _, hs.meet, cont⟩⟩
  rw [← List.append_assoc]; exact .bar

theorem Go.wbar (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .barWarp (.imm 4294967295))) (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .wbar pc⟩ :: F) := by
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, true, true, _, _, rfl⟩, fun told pick r z hr => ?_⟩
  exact ⟨0, true, true, [], some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨by rw [List.append_nil]; exact .wbar, _, rfl, _, _, hs.meet, cont⟩⟩

theorem Go.regs (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .setmaxnreg)) (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .regs pc⟩ :: F) := by
  have hl : (env k d t).wgLanes = 2 ^ 128 - 1 := by
    change (((List.range wgThreads).filter fun i => decide (t.2.val / wgThreads * wgThreads + i < k.nthreads)).map (2 ^ ·)).sum = _
    rw [List.filter_eq_self.2 fun i hi => ?_]
    · decide +kernel
    · have h1 := h.tid t; have h2 : i < 128 := List.mem_range.1 hi
      rw [decide_eq_true_eq, show wgThreads = 128 from rfl]; have h3 : k.nthreads = 512 := h.nthreads; omega
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick .setmaxnreg =
      meetStep (env k d t) s .setmaxnreg 0 false told pick [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg pc (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none (told.own 2)⟩]] (some s) := by
    have e1 : (env k d t).wg = some (.wg t.1 (wp t / 4)) := by
      change some (Loc.wg t.1 (t.2.val / wgThreads)) = _
      rw [show t.2.val / wgThreads = t.2.val / 32 / 4 by rw [Nat.div_div_eq_div_mul]]
    have e2 : (env k d t).tid % wgThreads = 32 * (wp t % 4) + ln t := by change t.2.val % 128 = 32 * (t.2.val / 32 % 4) + t.2.val % 32; omega
    simp only [Instr.step, e1, e2, hl, hs.pc, Option.bind_eq_bind, Option.bind_some]
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  exact ⟨0, false, true, _, some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨.regs, _, rfl, _, _, hs.meet, cont⟩⟩

theorem ballot_lt (ins : Offers) : voteOf .ballot ins < 2 ^ 32 := by
  have key (p : Fin 32 → Bool) : ∀ (l : List (Fin 32)) (a a' : Nat), a ≤ a' → (l.filter p).foldl (fun a k => a + 2 ^ k.val) a ≤ l.foldl (fun a k => a + 2 ^ k.val) a' := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
      intro a a' h
      rw [List.filter_cons]
      split
      · exact ih _ _ (Nat.add_le_add_right h _)
      · exact ih _ _ (Nat.le_trans h (Nat.le_add_right _ _))
  exact Nat.lt_of_le_of_lt (key _ _ 0 0 le_rfl) (by decide)

theorem Go.vote (h : Setup k d q) {x p : Nat} {hot : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .vote .ballot x (.reg p) false (.imm 4294967295))) (ha : (b.lookup p).isSome)
    (cont : ∀ v, v < 2 ^ 32 → (v ≠ 0 ↔ hot = true) → Go k d q t n (pc + 1) (m + 1) ((x, v) :: b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .vote pc hot⟩ :: F) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.vote .ballot x (.reg p) false (.imm 4294967295)) =
      meetStep (env k d t) s (.vote .ballot x (.reg p) false (.imm 4294967295)) (if (v != 0) != false then 1 else 0) false told pick [] (some (s.set x (voteOf .ballot told.ins))) := by
    change ((s.val (env k d t) (.reg p)).bind fun A => _) = _
    rw [hs.kn.opd (h.text t) (show opd 0 b (.reg p) = some v from hv)]; rfl
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ hsay => ⟨by rw [List.append_nil]; exact .vote, _, rfl, _, _, At.meet (hs.set x _), cont _ (ballot_lt _) hsay⟩⟩

theorem leads (h : Setup k d q) : (env k d t).leads = decide (ln t = 0) := by
  unfold Env.leads
  rw [h.lanes t, show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Option.some.injEq]
  constructor
  · intro e; exact (congrArg Fin.val e).symm
  · intro e; exact Fin.ext e.symm

/-! ### Tensor Memory taken and given back -/

theorem alloc_eq (h : Setup k d q) : (env k d t).alloc = some (.alloc t.1 1) := by
  change some (if d.paired = true then Loc.alloc (evenCta k.clusters t.1) 2 else .alloc t.1 1) = _
  rw [h.dec.paired]; rfl
theorem no_pair (h : Setup k d q) : (env k d t).pair = none := by
  change (if d.paired = true then some (pairOf k.clusters t.1) else none) = none
  rw [h.dec.paired]; rfl
theorem side_eq (h : Setup k d q) : (env k d t).side = 0 := by unfold Env.side; rw [no_pair h]; rfl
theorem sides_eq (h : Setup k d q) : (env k d t).sides = some [.own] := by
  unfold Env.sides; rw [no_pair h]

theorem tmem_at {r c : Nat} (hr : r < 128) (hc : c < 512) : (env k d t).locate (.sp .tmem) 1 (r * 2 ^ 16 + c) = some (.cell t.1 r c) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _
  have e2 : tmemLane (r * 2 ^ 16 + c) = r := by unfold tmemLane; omega
  have e3 : tmemCol (r * 2 ^ 16 + c) = c := by unfold tmemCol; omega
  simp only [Vars.locateIn, e2, e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]

theorem span_all : (env k d t).span 0 tmemLanes 512 = some (cells t.1) := by
  unfold Env.span cells
  rw [show tmemLanes = 128 from rfl, show ((List.range 128).flatMap fun r => (List.range 512).map fun n => Loc.cell t.1 r n) = ((List.range 128).flatMap fun r => (List.range 512).map (tmemAt 0 r)).map fun a => .cell t.1 (a / 2 ^ 16) (a % 2 ^ 16) from ?_]
  · refine mapM_all fun a ha => ?_
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hr hc
    have e : tmemAt 0 r c = r * 2 ^ 16 + c := by unfold tmemAt; omega
    rw [e, tmem_at hr hc]
    congr 2 <;> omega
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun r hr => ?_
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hr hc
    have e : tmemAt 0 r c = r * 2 ^ 16 + c := by unfold tmemAt; omega
    simp only [Function.comp, e]
    congr 1 <;> omega

theorem Go.relinq (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .relinquish)) (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .relinq pc⟩ :: F) := by
  have key (s : State) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick .relinquish =
      meetStep (env k d t) s .relinquish 0 false told pick (if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.relinquish 0) none (told.own 2)⟩]] else []) (some s) (ArgOk 0 told.ins) := by
    simp only [Instr.step, alloc_eq h, side_eq h, tcStep, leads h, Env.peerWait, no_pair h, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    by_cases e : ln t = 0 <;> simp [e]
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => hf.arg fun _ => rfl, fun _ _ => ⟨.relinq, _, rfl, _, _, hs.meet, cont⟩⟩
theorem Go.dealloc (h : Setup k d q) {a a' : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .dealloc a a')) (ha : opd 0 b a = some 0) (hb : opd 0 b a' = some 512) (cont : Go k d q t n (pc + 1) (m + 1) b F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, .dealloc pc⟩ :: F) := by
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.dealloc a a') =
      meetStep (env k d t) s (.dealloc a a') (Nat.pair 512 0) false told pick (if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.dealloc 0 0 16) none (told.own 2)⟩, .acc ⟨cells t.1, .rmw .weak (.dealloc 0 0 16) none (told.own 3)⟩]] else []) (some s) (ArgOk (Nat.pair 512 0) told.ins) := by
    simp only [Instr.step, alloc_eq h, side_eq h, tcStep, leads h, Env.peerWait, no_pair h, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, show nUnits 512 = some 16 from rfl, show unitCols * 16 = 512 from rfl, span_all, Option.bind_eq_bind, Option.bind_some]
    by_cases e : ln t = 0 <;> simp [e]
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  exact ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => hf.arg fun _ => rfl, fun _ _ => ⟨.dealloc, _, rfl, _, _, hs.meet, cont⟩⟩
theorem span_zero {a : Nat} {ls : List Loc} (hs : (env k d t).span a 128 512 = some ls) : a % 2 ^ 32 = 0 := by
  have key (r q : Nat) (hr : r < 128) (hq : q < 512) : tmemLane (tmemAt a r q) < 128 ∧ tmemCol (tmemAt a r q) < 512 := by
    unfold Env.span at hs
    obtain ⟨h1, h2⟩ := Front.mapM_getElem? hs
    have hm : tmemAt a r q ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) := List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have := h2 i
    rw [hi, Option.bind_some] at this
    have hi' : i < ls.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_eq_getElem hi'] at this
    change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _ at this
    simp only [Vars.locateIn] at this
    split at this
    · assumption
    · cases this
  have h1 := key 0 0 (by decide) (by decide)
  have h2 := key 0 511 (by decide) (by decide)
  have h3 := key 127 0 (by decide) (by decide)
  unfold tmemAt tmemLane tmemCol at h1 h2 h3
  omega

theorem Go.alloc (h : Setup k d q) {a a' : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .alloc a a')) (ha : opd 0 b a = some (adr handleAt)) (hb : opd 0 b a' = some 512) (cont : Go k d q t n (pc + 1) (m + 1) b F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, .alloc pc⟩ :: F) := by
  have he : (env k d t).bytes (.sp .shared) 4 4 (adr handleAt) = some (by_ t.1 handleAt 4) := by rw [by_]; exact h.bytesOwn t (.inl rfl) (by decide) (by decide) (by decide) (by decide)
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.alloc a a') =
      (if ln t = 0 then (guard ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16 = true) : Option Unit).bind fun _ => (env k d t).span (32 * pick.num 0) 128 512 else some []).bind fun cs =>
      meetStep (env k d t) s (.alloc a a') (Nat.pair 512 (adr handleAt)) false told pick ((if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.alloc (pick.num 0) 16) (some (.wait (.room 16))) (told.own 2)⟩], [.acc ⟨cs, .rmw .weak (.alloc (pick.num 0) 16) none (told.own 4)⟩],
        [.acc ⟨by_ t.1 handleAt 4, .write .weak (32 * pick.num 0)⟩], allocAgain t.1 (wp t) m (told.own 5)] else []) ++ [allocLast t.1 (wp t) m (told.own 6)]) (some s) (ArgOk (Nat.pair 512 (adr handleAt)) told.ins) := by
    have hm : (env k d t).meet full s.meets = .meet t.1 (wp t) full m := by rw [hs.mt]; rfl
    simp only [Instr.step, alloc_eq h, side_eq h, no_pair h, sides_eq h, tcStep, leads h, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, he, hm, h.peers t, show nUnits 512 = some 16 from rfl, show unitCols * 16 = 512 from rfl, show unitCols = 32 from rfl, show tmemLanes = 128 from rfl, Option.bind_eq_bind, Option.bind_some,
      show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.nil_append, List.append_nil]
    by_cases e : ln t = 0
    · simp only [e, decide_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Side.own, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      by_cases g : (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16 = true
      swap
      · simp only [guard, ite_eq_right g, Option.failure_eq_none, Option.bind_none]
      simp only [guard, ite_eq_left g, Option.pure_def, Option.bind_some]
      cases (env k d t).span (32 * pick.num 0) 128 512 with
      | none => rfl
      | some cs =>
        have : cs.mapM (fun l => some l) = some cs := by simpa using mapM_all (f := fun l : Loc => some l) (g := id) (l := cs) fun _ _ => rfl
        simp [this, allocAgain, allocLast]
    · simp [e, allocLast]
  have base (x : Nat) (e : x % 2 ^ 32 = 0) : (env k d t).span x 128 512 = some (cells t.1) := by
    rw [← span_all (d := d)]
    unfold Env.span
    rw [show tmemAt x = tmemAt 0 by funext r c; unfold tmemAt; omega]
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨?_, fun told pick r z hr => ?_⟩
  · have k1 := key s hs .all .all
    by_cases e : ln t = 0
    · rw [ite_eq_left e, show (guard _ : Option Unit) = some () from ite_eq_left (by decide), Option.bind_some, base _ (by rfl), Option.bind_some] at k1; exact ⟨_, _, _, _, _, _, _, k1⟩
    · rw [ite_eq_right e, Option.bind_some] at k1; exact ⟨_, _, _, _, _, _, _, k1⟩
  · rw [key s hs] at hr
    obtain ⟨cs, hcs, hr⟩ := Option.bind_eq_some_iff.1 hr
    refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => hf.arg fun _ => rfl, fun _ _ => ⟨?_, _, rfl, _, _, hs.meet, cont⟩⟩
    by_cases e : ln t = 0
    · rw [ite_eq_left e] at hcs
      obtain ⟨_, hf, hcs⟩ := Option.bind_eq_some_iff.1 hcs
      have hz := span_zero hcs
      rw [base _ hz] at hcs; cases hcs
      rw [ite_eq_left e]; exact .allocLead e hz ((Option.guard_eq_some' _).1 hf)
    · rw [ite_eq_right e]; exact .allocLane e

theorem row_cells (h : Setup k d q) {v a c : Nat} (hv : v = Act.tcAdr (wp t) a) (ha : a + c ≤ 512) (h0 : 0 < c) : (env k d t).tcCells .s32x32b false c (tmemAt v 0 0) 0 = some (rowCells t.1 (wp t) (ln t) a c) := by
  have ht : t.2.val % wgThreads / 32 = wp t % 4 := by change t.2.val % 128 / 32 = t.2.val / 32 % 4; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold Env.tcCells rowCells
  simp only [Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_cons, List.map_nil, reduceCtorEq, false_and, Nat.one_mul, Nat.add_zero]
  rw [show ((List.range c).flatMap fun j => [tmemAt (tmemAt v 0 0) (TcShape.s32x32b.off (env k d t).lane j).1 (TcShape.s32x32b.off (env k d t).lane j).2]) = (List.range c).map fun j => (32 * (wp t % 4) + ln t) * 2 ^ 16 + (a + j) from ?_, List.mapM_map]
  · refine mapM_all fun j hj => ?_
    rw [List.mem_range] at hj
    have e2 : tmemLane ((32 * (wp t % 4) + ln t) * 2 ^ 16 + (a + j)) = 32 * (wp t % 4) + ln t := by unfold tmemLane; omega
    simp only [Function.comp, e2]
    rw [ite_eq_left (by change _ = t.2.val % wgThreads / 32; rw [ht]; omega), tmem_at (by omega) (by omega)]
  · have one (f g : Nat → Nat) (hfg : ∀ j < c, f j = g j) : (List.range c).flatMap (fun j => [f j]) = (List.range c).map g := by
      rw [show (fun j => [f j]) = pure ∘ f from rfl, List.flatMap_pure_eq_map]; exact List.map_congr_left fun j hj => hfg j (List.mem_range.1 hj)
    refine one _ _ fun j hj => ?_
    subst hv
    change tmemAt (tmemAt (Act.tcAdr (wp t) a) 0 0) (ln t) j = _
    unfold tmemAt Act.tcAdr; omega

/-- A load or store of Tensor Memory, whose accesses are issued before the meeting. -/
theorem Go.tc (h : Setup k d q) {i : Instr Reg} {ac : Act} {op : AsyncOp} {a c : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : ac.site = some pc) (hk : i.mask = some (.imm full)) (hi : ac.issues = some (op, a, c))
    (hoff : ∀ w j, ac.off w j = some (Act.tcAdr w a)) (hown : ac.ord = false) (hh : ∀ r, Heeds ac r)
    (step : ∀ s, At s pc m b → ∀ told pick, ∃ (u : List (Access Loc Nat .unit)) (s' : State), Instr.step (env k d t) s told pick i = tcIssue (env k d t) s i (Act.tcAdr (wp t) a) told pick op u s' ∧ u.flatMap (·.fp) = rowCells t.1 (wp t) (ln t) a c ∧
      Did k q t.1 (wp t) (ln t) m ac ⟨[.issue op] :: met t.1 (wp t) m pc (Act.tcAdr (wp t) a) false told, [u]⟩ ∧ ∃ b', At s' pc m b' ∧ Go k d q t n (pc + 1) (m + 1) b' F) :
    Go k d q t (n + 1) pc m b (⟨tt, j, s, ac⟩ :: F) := by
  have hmt : ac.meets = 1 := by rw [Act.meets, hsite]; rfl
  refine .act h hp hc (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨u, s', e, -⟩ := step s hs .all .all
    obtain ⟨r, z, hr⟩ := meet_can (t := t) (d := d) (s := s) (x := Act.tcAdr (wp t) a) (ord := false) (ok := ArgOk (Act.tcAdr (wp t) a) Told.all.ins) (told := .all) (pick := .all) (rest := []) (s' := some s') hk
    exact ⟨_, _, _, _, e.trans (by unfold tcIssue; rw [hr]; rfl)⟩
  · obtain ⟨u, s', e, hu, hd, b', hz', cont⟩ := step s hs told pick
    rw [e] at hr
    obtain ⟨⟨r', z'⟩, hr', hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    rcases meet_split h hs hk hr' with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine (wp t) ac told.ins := fun hf => by
        rw [hf.arg (hoff _), Bool.and_true, hf.ok (by rw [hs.pc]; exact hsite)] at hbad
        cases hbad
      exact ⟨.tcBad hsite hi hb hu, fun _ => rfl, fun ho _ => (hb (fine_of (ho _ (.tail _ (.head _)) _ _ (.head _)))).elim⟩
    · obtain ⟨rfl, rfl⟩ := hz _ rfl
      rw [List.append_nil]
      refine ⟨.tc hsite hi hu, fun hb => (hb.2 _ (.tail _ (.head _)) _ (.tail _ (.head _))).elim, fun _ _ => ⟨hd, pc + 1, b', ?_, by rw [hmt]; exact cont⟩⟩
      rw [hmt]
      exact ⟨by simp [TState.adv, hz'.pc], by simp [TState.adv, hs.mt], hz'.kn, hz'.rest⟩

/-- Registers each given a number. -/
theorem sets_regs (f : Nat → Nat) : ∀ (xs : List Nat) (s : State), let z := (xs.map fun r => (r, f r)).foldl (fun t (p : Nat × Nat) => t.set p.1 p.2) s
    (∀ x, z.regs x = if x ∈ xs then some (f x) else s.regs x) ∧ { z with regs := s.regs } = s
  | [], _ => ⟨fun _ => by simp, rfl⟩
  | y :: xs, s => by
    obtain ⟨h1, h2⟩ := sets_regs f xs (s.set y (f y))
    refine ⟨fun x => ?_, ?_⟩
    · rw [List.map_cons, List.foldl_cons, h1 x]
      by_cases e : x = y
      · subst e; by_cases e' : x ∈ xs <;> simp [e', TState.set]
      · simp [e, TState.set]
    · rw [List.map_cons, List.foldl_cons]
      have := congrArg (fun u : State => { u with regs := s.regs }) h2
      exact this

theorem At.sets {s : State} (hs : At s pc m b) (f : Nat → Nat) (xs : List Nat) : At ((xs.map fun r => (r, f r)).foldl (fun t (p : Nat × Nat) => t.set p.1 p.2) s) pc m (xs.map (fun r => (r, f r)) ++ b) := by
  obtain ⟨h1, h2⟩ := sets_regs f xs s
  generalize (xs.map fun r => (r, f r)).foldl (fun t (p : Nat × Nat) => t.set p.1 p.2) s = z at h1 h2
  refine ⟨(congrArg TState.pc h2).trans hs.pc, (congrArg TState.meets h2).trans hs.mt, fun x v hx => ?_, trivial⟩
  rw [h1 x]
  have key : ∀ ys : List Nat, (ys.map (fun r => (r, f r)) ++ b).lookup x = some v → if x ∈ ys then some (f x) = some v else b.lookup x = some v := by
    intro ys
    induction ys with
    | nil => exact fun h => by simpa using h
    | cons y ys ih =>
      intro h
      rw [List.map_cons, List.cons_append, List.lookup_cons] at h
      by_cases e : x = y
      · subst e; simpa using h
      · rw [show (x == y) = false by simpa using e] at h
        have := ih h
        simpa [e] using this
  have := key xs hx
  split at this
  · rw [ite_eq_left ‹_›]; exact this
  · rw [ite_eq_right ‹_›]; exact hs.kn this

theorem pack_false (xs : List Nat) : tcPack false xs = xs := by cases xs <;> rfl

/-- A load of the lane's row of Tensor Memory: `v` is the address, column `a` of the warp's rows. -/
theorem Go.tcld (h : Setup k d q) {v a c : Nat} {xs : List Nat} {r : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcLd .s32x32b false xs r 0 0)) (hl : xs.length = c) (hd : xs.Nodup) (hr : opd 0 b r = some v) (hv : v = Act.tcAdr (wp t) a) (ha : a + c ≤ 512) (h0 : 0 < c)
    (cont : ∀ f : Nat → Nat, Go k d q t n (pc + 1) (m + 1) (xs.map (fun r => (r, f r)) ++ b) F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .tcld pc a c⟩ :: F) := by
  subst hl
  have hcells := row_cells (d := d) h hv ha h0
  have hlen : (rowCells t.1 (wp t) (ln t) a xs.length).length = xs.length := by simp [rowCells]
  have e0 : tmemAt v 0 0 = Act.tcAdr (wp t) a := by subst hv; unfold tmemAt Act.tcAdr; omega
  rw [e0] at hcells
  refine .tc h (ac := .tcld pc a xs.length) (op := .tcLd) hp hc rfl rfl rfl (fun _ _ => rfl) rfl (fun _ => trivial) fun s hs told pick => ?_
  let f : Nat → Nat := fun r => (told.unit 0 (xs.idxOf r)).loaded 4 (pick.num (xs.idxOf r))
  have hz : xs.zip ((List.range xs.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j)) = xs.map fun r => (r, f r) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < xs.length := by simpa using h2
    simp [f, hd.idxOf_getElem i hi]
  refine ⟨((rowCells t.1 (wp t) (ln t) a xs.length).zip ((List.range xs.length).map (told.unit 0))).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩, _, ?_, ?_, .tcld (by simp), _, hs.sets f xs, cont f⟩
  · simp only [Instr.step, hs.kn.opd (h.text t) hr, Option.bind_eq_bind, Option.bind_some, e0, hcells, hlen, pack_false]
    rw [hz]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp
  · rw [List.flatMap_map, ← List.map_eq_flatMap]
    exact List.map_fst_zip (by simp [hlen])

/-- A store of Tensor Memory. -/
theorem Go.tcst (h : Setup k d q) {v a c : Nat} {xs : List (Src Reg)} {r : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcSt .s32x32b false r 0 0 xs)) (hl : xs.length = c) (hx : (vals 0 b xs).isSome) (hr : opd 0 b r = some v) (hv : v = Act.tcAdr (wp t) a) (ha : a + c ≤ 512) (h0 : 0 < c)
    (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .tcst pc a c⟩ :: F) := by
  subst hl
  obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.1 hx
  have hcells := row_cells (d := d) h hv ha h0
  have hlen : (rowCells t.1 (wp t) (ln t) a xs.length).length = xs.length := by simp [rowCells]
  have e0 : tmemAt v 0 0 = Act.tcAdr (wp t) a := by subst hv; unfold tmemAt Act.tcAdr; omega
  rw [e0] at hcells
  refine .tc h (ac := .tcst pc a xs.length) (op := .tcSt) hp hc rfl rfl rfl (fun _ _ => rfl) rfl (fun _ => trivial) fun s hs told pick => ?_
  have hm := hs.kn.opds (h.text t) hns
  have hnl : ns.length = xs.length := (Front.mapM_getElem? hm).1
  refine ⟨((rowCells t.1 (wp t) (ln t) a xs.length).zip (ns.map (· % 2 ^ 32))).map fun (x, v) => ⟨[x], .write .weak v⟩, s, ?_, ?_, .tcst (by simp [hnl]), _, hs, cont⟩
  · simp only [Instr.step, hs.kn.opd (h.text t) hr, hm, Option.bind_eq_bind, Option.bind_some, e0, hcells, flatMap_tcUnpack_false]
  · rw [List.flatMap_map, ← List.map_eq_flatMap]
    exact List.map_fst_zip (by simp [hlen, hnl])
theorem Go.tcwait (h : Setup k d q) {st : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcWait st)) (cont : Go k d q t n (pc + 1) (m + 1) b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .tcwait pc st⟩ :: F) := by
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, rfl⟩, fun told pick r z hr => ?_⟩
  exact ⟨0, false, true, _, some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨.tcwait, _, rfl, _, _, hs.meet, cont⟩⟩
end Lachesis.FA4Causal
