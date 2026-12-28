import Kernels.MegaMhc.Acts

/-!
# What the lines of a whole warp record

At such a line the lane meets its mates, each offering its line and a number. Where they are at one line, and agree on the number at a line that asks it, the record is the meeting (`met`) and what the line does after it; else the meeting alone and a failure. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- **A meeting of the warp**: the lane offers `x` and sees `ins`, arrives, and waits for all 32. -/
def met (k : Job) (t : Thread k) (s : State) (x : Nat) (ord : Bool) (ins : Offers) (u v : Val) : List (List (Ev Loc)) :=
  let w := k.own (.meet t.1.val (t.2.val / 32) full s.meets)
  [[.meet w { site := s.pc, arg := x } ins, .acc ⟨[w], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none u⟩],
   [.acc ⟨[w], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩]]
/-- A meeting that fails. -/
def missed (k : Job) (t : Thread k) (s : State) (x : Nat) (ins : Offers) : StepOut Loc :=
  ⟨[[.meet (k.own (.meet t.1.val (t.2.val / 32) full s.meets)) { site := s.pc, arg := x } ins], [.fail]], []⟩

section
variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {ns : List Nat} {r : StepOut Loc}
include h

theorem Setup.sync (x : Nat) (ord : Bool) (told : Lachesis.Told) : syncEvs (env k t) s full x ord told = met k t s x ord told.ins (told.own 0) (told.own 1) := by
  simp only [syncEvs, meetEv, met, env_meet, h.peers t]
theorem Setup.names : full.testBit (env k t).lane = true := by
  have : ∀ x : Fin 32, full.testBit x.val = true := by decide
  exact this _

/-- **A line whose step is a meeting.** Three ways: the meeting and what follows; the meeting missed; or the line cannot do what it says after the meeting. -/
theorem Setup.meets {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {ord : Bool} {ok : Lachesis.Told → Bool} {rest : Lachesis.Told → Pick → List (List (Ev Loc))} {z : Lachesis.Told → Pick → Option State}
    (hm : (i.mask.bind (s.val (env k t))).isSome) (hf : i.maskAt (env k t) s = full)
    (hs : ∀ told pick, i.step (env k t) s told pick = meetStep (env k t) s i x ord told pick (rest told pick) (z told pick) (ok told)) :
    ∃ told pick, s'.meets = s.meets + 1 ∧
      (((MeetOk s told.ins && ok told) = true ∧ ((∃ z0, z told pick = some z0 ∧ r = ⟨met k t s x ord told.ins (told.own 0) (told.own 1) ++ rest told pick, []⟩ ∧ s'.regs = z0.regs) ∨
          z told pick = none ∧ r = ⟨met k t s x ord told.ins (told.own 0) (told.own 1) ++ rest told pick ++ [[.fail]], []⟩)) ∨
        (MeetOk s told.ins && ok told) = false ∧ r = missed k t s x told.ins) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨m, hm', hv⟩ := Option.bind_eq_some_iff.1 hv
  have e : v % 2 ^ 32 = full := by rw [← hf]; simp [Instr.maskAt, hm', hv]
  obtain ⟨told, pick, h1⟩ := A.took ⟨told0, .all, _, _, by
    rw [hs]; simp only [meetStep, hm', hv, e, h.names, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]; rfl⟩
  rw [hs] at h1
  obtain ⟨-, rfl, rfl⟩ := meetStep_read h1
  refine ⟨told, pick, rfl, ?_⟩
  rw [hf, h.sync]
  cases hk : (MeetOk s told.ins && ok told) with
  | false => right; exact ⟨rfl, by simp [StepOut.fail, meetEv, missed, env_meet]⟩
  | true =>
    left; refine ⟨rfl, ?_⟩
    cases z told pick with
    | none => right; exact ⟨rfl, rfl⟩
    | some z0 => left; exact ⟨z0, rfl, rfl, rfl⟩

/-- What a line with a sure sequel records: the meeting and `rest`, or the meeting missed. -/
theorem Setup.meets_sure {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {ord : Bool} {ok : Lachesis.Told → Bool} {rest : Lachesis.Told → Pick → List (List (Ev Loc))} {z : Lachesis.Told → Pick → State}
    (hm : (i.mask.bind (s.val (env k t))).isSome) (hf : i.maskAt (env k t) s = full)
    (hs : ∀ told pick, i.step (env k t) s told pick = meetStep (env k t) s i x ord told pick (rest told pick) (some (z told pick)) (ok told)) :
    ∃ told pick, s'.meets = s.meets + 1 ∧
      ((MeetOk s told.ins && ok told) = true ∧ r = ⟨met k t s x ord told.ins (told.own 0) (told.own 1) ++ rest told pick, []⟩ ∧ s'.regs = (z told pick).regs ∨
        (MeetOk s told.ins && ok told) = false ∧ r = missed k t s x told.ins) := by
  obtain ⟨told, pick, h1, ⟨h2, ⟨_, h3, h4, h5⟩ | ⟨h3, -⟩⟩ | h2⟩ := h.meets A hm hf hs
  · cases h3; exact ⟨told, pick, h1, .inl ⟨h2, h4, h5⟩⟩
  · cases h3
  · exact ⟨told, pick, h1, .inr h2⟩

/-- **What a line of the warp records**: the lane has offered `x` and seen `ins`; where the meeting is in order, at a line that asks it with all offers one, the record is the meeting and `rest`, of which `good` speaks, and else the meeting missed. -/
def Meets (k : Job) (t : Thread k) (s s' : State) (x : Nat) (ord agree : Bool) (good : Offers → List (List (Ev Loc)) → Prop) (r : StepOut Loc) : Prop :=
  s'.meets = s.meets + 1 ∧ ∃ ins,
    (MeetOk s ins = true ∧ (agree = true → ArgOk x ins = true)) ∧ (∃ u v rest, r = ⟨met k t s x ord ins u v ++ rest, []⟩ ∧ good ins rest) ∨
    ¬(MeetOk s ins = true ∧ (agree = true → ArgOk x ins = true)) ∧ r = missed k t s x ins

/-- Which of the two it is, the lane's offer is its record's first event. -/
theorem Meets.first {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop} (M : Meets k t s s' x ord agree good r) :
    ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet (k.own (.meet t.1.val (t.2.val / 32) full s.meets)) { site := s.pc, arg := x } ins) := by
  obtain ⟨-, ins, ⟨-, u, v, rest, rfl, -⟩ | ⟨-, rfl⟩⟩ := M <;> exact ⟨ins, rfl⟩

theorem Setup.meets_plain {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {ord : Bool} {rest : Lachesis.Told → Pick → List (List (Ev Loc))} {z : Lachesis.Told → Pick → State} {good : Offers → List (List (Ev Loc)) → Prop}
    (hm : (i.mask.bind (s.val (env k t))).isSome) (hf : i.maskAt (env k t) s = full)
    (hs : ∀ told pick, i.step (env k t) s told pick = meetStep (env k t) s i x ord told pick (rest told pick) (some (z told pick)))
    (hg : ∀ told pick, s'.regs = (z told pick).regs → good told.ins (rest told pick)) : Meets k t s s' x ord false good r := by
  obtain ⟨told, pick, h1, ⟨h2, h3, h4⟩ | ⟨h2, h3⟩⟩ := h.meets_sure A hm hf hs
  · exact ⟨h1, told.ins, .inl ⟨⟨by simpa using h2, nofun⟩, _, _, _, h3, hg _ _ h4⟩⟩
  · exact ⟨h1, told.ins, .inr ⟨by simpa using h2, h3⟩⟩
theorem Setup.meets_agree {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {ord : Bool} {rest : Lachesis.Told → Pick → List (List (Ev Loc))} {z : Lachesis.Told → Pick → State} {good : Offers → List (List (Ev Loc)) → Prop}
    (hm : (i.mask.bind (s.val (env k t))).isSome) (hf : i.maskAt (env k t) s = full)
    (hs : ∀ told pick, i.step (env k t) s told pick = meetStep (env k t) s i x ord told pick (rest told pick) (some (z told pick)) (ArgOk x told.ins))
    (hg : ∀ told pick, good told.ins (rest told pick)) : Meets k t s s' x ord true good r := by
  obtain ⟨told, pick, h1, ⟨h2, h3, h4⟩ | ⟨h2, h3⟩⟩ := h.meets_sure A hm hf hs
  · exact ⟨h1, told.ins, .inl ⟨by simpa using h2, _, _, _, h3, hg _ _⟩⟩
  · exact ⟨h1, told.ins, .inr ⟨by simpa using h2, h3⟩⟩

omit h in
theorem at_mask {i : Instr Nat} {m : Src Nat} {n : Nat} (hi : i.mask = some m) (hv : s.val (env k t) m = some n) (hn : n % 2 ^ 32 = full) : (i.mask.bind (s.val (env k t))).isSome ∧ i.maskAt (env k t) s = full := by
  refine ⟨by simp [hi, hv], ?_⟩
  simp only [Instr.maskAt, hi, hv, Option.bind_some, Option.getD_some]; exact hn
omit h in
theorem at_full {i : Instr Nat} (hi : i.mask = some (.imm full)) : (i.mask.bind (s.val (env k t))).isSome ∧ i.maskAt (env k t) s = full := at_mask hi rfl rfl

theorem At.barWarp {m : Src Nat} {n : Nat} (A : At (env k t) s (.barWarp m) [n] r s') (hn : n % 2 ^ 32 = full) : Meets k t s s' 0 true false (fun _ rest => rest = []) r := by
  have hv := (vals_cons.1 A.args).1
  obtain ⟨h1, h2⟩ := at_mask (i := .barWarp m) rfl hv hn
  exact h.meets_plain A (rest := fun _ _ => []) (z := fun _ _ => s) h1 h2 (fun told pick => by simp only [Instr.step, hv, hn, guard, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl) fun _ _ _ => rfl
theorem At.tcWait {b : Bool} (A : At (env k t) s (.tcWait b) ns r s') : Meets k t s s' 0 false false (fun _ rest => rest = [[.asyncWait (.tc b)]]) r := by
  obtain ⟨h1, h2⟩ := at_full (i := .tcWait b) (s := s) (t := t) rfl
  exact h.meets_plain A (rest := fun _ _ => [[.asyncWait (.tc b)]]) (z := fun _ _ => s) h1 h2 (fun told pick => rfl) fun _ _ _ => rfl
theorem At.setmaxnreg (A : At (env k t) s .setmaxnreg ns r s') :
    Meets k t s s' 0 false false (fun _ rest => ∃ u, rest = [[.acc ⟨[k.own (.wg t.1.val (t.2.val / 128))], .rmw .weak (.wg s.pc (t.2.val % 128) (2 ^ 128 - 1)) none u⟩]]) r := by
  obtain ⟨h1, h2⟩ := at_full (i := .setmaxnreg) (s := s) (t := t) rfl
  exact h.meets_plain A (rest := fun told _ => [[.acc ⟨[k.own (.wg t.1.val (t.2.val / 128))], .rmw .weak (.wg s.pc (t.2.val % 128) (2 ^ 128 - 1)) none (told.own 2)⟩]]) (z := fun _ _ => s) h1 h2
    (fun told pick => by simp only [Instr.step, env_wg, h.wgLanes t, env_tid, Option.bind_eq_bind, Option.bind_some]) fun _ _ _ => ⟨_, rfl⟩
/-- **An election**: the leader is the launch's choice. -/
theorem At.elect {d p : Nat} {m : Src Nat} {n : Nat} (hp : d ≠ p) (A : At (env k t) s (.elect d p m) [n] r s') (hn : n % 2 ^ 32 = full) :
    let l := k.ℓ.leader t.1 (t.2.val / 32) full % 32
    Meets k t s s' 0 false false (fun _ rest => rest = [] ∧ s'.regs d = some l ∧ s'.regs p = some (if t.2.val % 32 = l then 1 else 0)) r := by
  intro l
  have hv := (vals_cons.1 A.args).1
  obtain ⟨h1, h2⟩ := at_mask (i := .elect d p m) rfl hv hn
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  have he : (env k t).elected full = some ⟨l, hl⟩ := by
    rw [Env.elected, h.mates t, h.peers t, env_leader, List.getElem?_eq_getElem (by simpa using hl)]; simp [l]
  refine h.meets_plain A (rest := fun _ _ => []) (z := fun _ _ => (s.set d l).set p (if (⟨l, hl⟩ : Fin 32) = (env k t).lane then 1 else 0)) h1 h2 (fun told pick => by simp only [Instr.step, hv, hn, he, Option.bind_eq_bind, Option.bind_some]) fun _ _ hr => ⟨rfl, ?_, ?_⟩
  · rw [hr]; simp [TState.set, hp]
  · rw [hr]; simp only [TState.set, ite_true, Option.some.injEq]
    have : (⟨l, hl⟩ : Fin 32) = (env k t).lane ↔ t.2.val % 32 = l := by rw [Fin.ext_iff, env_lane]; exact eq_comm
    simp only [this]
/-- **A shuffle**: the lane offers its number and gets lane `j`'s. -/
theorem At.shfl {md : ShflMode} {d p x b c n : Nat} {a a1 a2 m : Src Nat} (hp : d ≠ p) (A : At (env k t) s (.shfl md d p a a1 a2 m) [x, b, c, n] r s') (hn : n % 2 ^ 32 = full) {j : Fin 32} {ok : Bool} (hj : shflSrc md (t.2.val % 32) b c = (j.val, ok)) :
    Meets k t s s' (x % 2 ^ 32) false false (fun ins rest => match ins j with
      | some o => rest = [] ∧ s'.regs d = some o.arg ∧ s'.regs p = some (if ok then 1 else 0)
      | none => rest = [[.fail]]) r := by
  obtain ⟨hv, q⟩ := vals_cons.1 A.args
  obtain ⟨hb, q⟩ := vals_cons.1 q
  obtain ⟨hc, q⟩ := vals_cons.1 q
  obtain ⟨h1, h2⟩ := at_mask (i := .shfl md d p a a1 a2 m) rfl (vals_cons.1 q).1 hn
  have hj' : (⟨j.val % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  obtain ⟨told, pick, h3, h4⟩ := h.meets A (x := x % 2 ^ 32) (ord := false) (ok := fun _ => true) (rest := fun _ _ => []) (z := fun told _ => (told.ins j).map fun o => (s.set d o.arg).set p (if ok then 1 else 0)) h1 h2 (fun told pick => by
    simp only [Instr.step, hv, hb, hc, env_lane, hj, hj', Option.bind_eq_bind, Option.bind_some])
  refine ⟨h3, told.ins, ?_⟩
  rcases h4 with ⟨h4, ⟨z, h5, h6, h7⟩ | ⟨h5, h6⟩⟩ | ⟨h4, h5⟩
  · obtain ⟨o, h8, rfl⟩ := Option.map_eq_some_iff.1 h5
    refine .inl ⟨⟨by simpa using h4, nofun⟩, _, _, _, h6, ?_⟩
    simp only [h8]; refine ⟨trivial, ?_, ?_⟩ <;> rw [h7] <;> simp [TState.set, hp]
  · refine .inl ⟨⟨by simpa using h4, nofun⟩, told.own 0, told.own 1, [[.fail]], by rw [h6, List.append_nil], ?_⟩
    simp only [Option.map_eq_none_iff.1 h5]
  · exact .inr ⟨by simpa using h4, h5⟩
omit h in
theorem shfl_idx {lane j : Nat} (hl : lane < 32) (hj : j < 32) : shflSrc .idx lane j 31 = (j, true) := by
  exact (by decide +kernel : ∀ l < 32, ∀ j < 32, shflSrc .idx l j 31 = (j, true)) lane hl j hj
omit h in
theorem shfl_bfly {lane j : Nat} (hl : lane < 32) (hj : j < 32) : shflSrc .bfly lane j 31 = (lane ^^^ j, true) := by
  exact (by decide +kernel : ∀ l < 32, ∀ j < 32, shflSrc .bfly l j 31 = (l ^^^ j, true)) lane hl j hj

/-- **A barrier of the block**: how many come is 768 where the line says 0. -/
theorem At.bar {a a1 : Src Nat} {b n : Nat} (A : At (env k t) s (.bar a a1 .sync) [b, n] r s') (hb : b < 16) (hn : n < 2 ^ 32) (h32 : n % 32 = 0) :
    Meets k t s s' b false true (fun _ rest => ∃ u v, rest = [[.acc ⟨[k.own (.bar t.1.val ⟨b, hb⟩)], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 768 else n) 1) none u⟩],
      [.acc ⟨[k.own (.bar t.1.val ⟨b, hb⟩)], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]]) r := by
  obtain ⟨hv, q⟩ := vals_cons.1 A.args
  have hv' := (vals_cons.1 q).1
  obtain ⟨h1, h2⟩ := at_full (i := .bar a a1 .sync) (s := s) (t := t) rfl
  have hid : s.barId (env k t) a = some ⟨b, hb⟩ := by
    simp only [TState.barId, hv, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), hb, ↓reduceDIte]
  have hc : (env k t).barCount n true = some (if n = 0 then 768 else n) := by
    unfold Env.barCount; split
    · simp [h.ctaSize t]
    · simp [h32]
  have hw : weight (env k t) = 1 := by unfold weight; rw [h.peers t]; simp
  refine h.meets_agree A (x := b) (rest := fun told _ => [[.acc ⟨[k.own (.bar t.1.val ⟨b, hb⟩)], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 768 else n) 1) none (told.own 2)⟩],
      [.acc ⟨[k.own (.bar t.1.val ⟨b, hb⟩)], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]]) (z := fun _ _ => s) h1 h2 (fun told pick => ?_) fun _ _ => ⟨_, _, rfl⟩
  have e : (BarForm.sync != (BarForm.arrive : BarForm Nat)) = true := rfl
  simp only [Instr.step, hid, hv', Nat.mod_eq_of_lt hn, e, hc, hw, env_bar, barEvs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]; rfl

/-! ## Tensor Memory -/

omit h in
/-- The cell of block `c` in row `q` and column `j`. -/
abbrev cl (k : Job) (c q j : Nat) : Loc := k.own (.cell c q j)
theorem Setup.cell_at {al b q j : Nat} (hq : q < 128) (hj : b + j < 512) : (env k t).locate (.sp .tmem) al (tmemAt b q j) = some (cl k t.1 q (b + j)) := by
  have e : tmemAt b q j = 2 ^ 16 * q + (b + j) := by unfold tmemAt; omega
  have h1 : tmemLane (2 ^ 16 * q + (b + j)) = q := by unfold tmemLane; omega
  have h2 : tmemCol (2 ^ 16 * q + (b + j)) = b + j := by unfold tmemCol; omega
  rw [e, h.cell t (by rw [h1]; exact hq) (by rw [h2]; exact hj), h1, h2]
/-- All rows of `n` columns from `b`. -/
def cols (k : Job) (c b n : Nat) : List Loc := (List.range 128).flatMap fun q => (List.range n).map fun j => cl k c q (b + j)
theorem Setup.span {b n : Nat} (hb : b + n ≤ 512) : (env k t).span b tmemLanes n = some (cols k t.1 b n) := by
  unfold Env.span cols
  rw [← flatten_mapM, Front.mapM_some (g := fun q => (List.range n).map fun j => cl k t.1 q (b + j)) fun q hq => ?_]
  · rfl
  · rw [List.mem_range] at hq
    rw [List.mapM_map]
    exact Front.mapM_some fun j hj => h.cell_at hq (by rw [List.mem_range] at hj; omega)
theorem Setup.span_cells {b m n : Nat} {l : List Loc} (hs : (env k t).span b m n = some l) : ∀ x ∈ l, ∃ q j, x = cl k t.1 q j := by
  intro x hx
  obtain ⟨v, -, hv⟩ := mapM_mem hs x hx
  rw [env_locate] at hv
  change ((k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) 1 v).map _ = _ at hv
  simp only [Vars.locateIn] at hv
  split at hv
  · cases hv; exact ⟨_, _, rfl⟩
  · cases hv
omit h in
theorem side_zero (hp : (env k t).pair = none) : (env k t).side = 0 ∧ (env k t).sides = some [.own] := by simp [Env.side, Env.sides, hp]

/-- **The deallocation**: the warp's lane 0 does it. -/
theorem At.dealloc {a a1 : Src Nat} {b : Nat} (A : At (env k t) s (.dealloc a a1) [b, 256] r s') (hb : b + 256 ≤ 512) :
    Meets k t s s' (Nat.pair 256 b) false true (fun _ rest => if t.2.val % 32 = 0 then ∃ u v, rest = [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.dealloc 0 b 8) none u⟩, .acc ⟨cols k t.1 b 256, .rmw .weak (.dealloc 0 b 8) none v⟩]] else rest = []) r := by
  obtain ⟨hv, q⟩ := vals_cons.1 A.args
  have hv' := (vals_cons.1 q).1
  obtain ⟨h1, h2⟩ := at_full (i := .dealloc a a1) (s := s) (t := t) rfl
  refine h.meets_agree A (rest := fun told _ => if t.2.val % 32 = 0 then [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.dealloc 0 b 8) none (told.own 2)⟩, .acc ⟨cols k t.1 b 256, .rmw .weak (.dealloc 0 b 8) none (told.own 3)⟩]] else []) (z := fun _ _ => s) h1 h2 (fun told pick => ?_) fun told _ => ?_
  · have hu : nUnits 256 = some 8 := by decide
    simp only [Instr.step, hv, hv', hu, h.alloc t, tcStep, h.leads t, Env.peerWait, h.pair t, (side_zero (h.pair t)).1, h.span (show b + unitCols * 8 ≤ 512 from hb), Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil, decide_eq_true_eq]
    split <;> rfl
  · split
    · exact ⟨_, _, rfl⟩
    · rfl

/-- **A line of the allocator**: its lane 0 does `rest`, and all do `after`. -/
theorem Setup.tc {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {rest : Lachesis.Told → Pick → Unit → Option (List (List (Ev Loc)))} {after : Lachesis.Told → List (List (Ev Loc))}
    (hm : (i.mask.bind (s.val (env k t))).isSome) (hf : i.maskAt (env k t) s = full)
    (hs : ∀ told pick, i.step (env k t) s told pick = tcStep (env k t) s i x told pick (rest told pick) (after told)) (hc : ∃ told pick, (rest told pick ()).isSome) :
    ∃ told pick rs, s'.meets = s.meets + 1 ∧ (if t.2.val % 32 = 0 then rest told pick () = some rs else rs = []) ∧
      ((MeetOk s told.ins && ArgOk x told.ins) = true ∧ r = ⟨met k t s x false told.ins (told.own 0) (told.own 1) ++ (rs ++ after told), []⟩ ∨
        (MeetOk s told.ins && ArgOk x told.ins) = false ∧ r = missed k t s x told.ins) := by
  have hl := h.leads t
  have key (told pick) : tcStep (env k t) s i x told pick (rest told pick) (after told) = (if t.2.val % 32 = 0 then rest told pick () else some []).bind fun rs => meetStep (env k t) s i x false told pick (rs ++ after told) (some s) (ArgOk x told.ins) := by
    simp only [tcStep, hl, decide_eq_true_eq]; split <;> rfl
  obtain ⟨told, pick, h1⟩ := A.took (by
    obtain ⟨told, pick, h1⟩ := hc
    obtain ⟨rs, h1⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨rs', h1⟩ : ∃ rs', (if t.2.val % 32 = 0 then rest told pick () else some []) = some rs' := by split; exacts [⟨_, h1⟩, ⟨_, rfl⟩]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨m, hm', hv⟩ := Option.bind_eq_some_iff.1 hv
    have e : v % 2 ^ 32 = full := by rw [← hf]; simp only [Instr.maskAt, hm', hv, Option.bind_some, Option.getD_some]
    exact ⟨told, pick, _, _, by
      rw [hs, key, h1, Option.bind_some]; simp only [meetStep, hm', hv, e, h.names, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]; rfl⟩)
  rw [hs, key, Option.bind_eq_some_iff] at h1
  obtain ⟨rs, h1, h2⟩ := h1
  refine ⟨told, pick, rs, ?_⟩
  have h3 : if t.2.val % 32 = 0 then rest told pick () = some rs else rs = [] := by
    split at h1 <;> rename_i h0
    · rw [ite_eq_left h0]; exact h1
    · rw [ite_eq_right h0]; exact (Option.some.inj h1).symm
  rcases meetStep_cases h2 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩
  · exact ⟨rfl, h3, .inl ⟨h4, by rw [hf, h.sync]⟩⟩
  · exact ⟨rfl, h3, .inr ⟨h4, by simp only [hf, meetEv, missed, env_meet]⟩⟩

/-- What an allocation of 8 units by the warp's lane 0 records: the grant of the columns from `32 * b` once there is room, its cells, the address stored at byte `o`, and the arrival that lets the warp go on. -/
def Granted (k : Job) (t : Thread k) (s : State) (o : Nat) (rest : List (List (Ev Loc))) : Prop :=
  ∃ b l u v w, (env k t).span (32 * b) tmemLanes 256 = some l ∧ (b + 8 ≤ 16 → l = cols k t.1 (32 * b) 256) ∧ ((Cond.room 8).eval u = some true → u.fits b 8 = true) ∧
    rest = [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) u⟩], [.acc ⟨l, .rmw .weak (.alloc b 8) none v⟩],
      [.acc ⟨smw k t.1 o 4, .write .weak (32 * b)⟩], [.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .rmw .weak .rendezvousArrive none w⟩]]
/-- **The allocation.** -/
theorem At.alloc {a a1 : Src Nat} {o : Nat} (A : At (env k t) s (.alloc a a1) [1024 + o, 256] r s') (ho : o + 4 ≤ smBytes) (ha : o % 4 = 0) :
    Meets k t s s' (Nat.pair 256 (1024 + o)) false true (fun _ rest => ∃ rest' v, rest = rest' ++ [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) v⟩]] ∧
      if t.2.val % 32 = 0 then Granted k t s o rest' else rest' = []) r := by
  obtain ⟨hv, q⟩ := vals_cons.1 A.args
  have hv' := (vals_cons.1 q).1
  obtain ⟨h1, h2⟩ := at_full (i := .alloc a a1) (s := s) (t := t) rfl
  obtain ⟨m, hm, vm, hvm, hvf⟩ : ∃ m, (Instr.alloc a a1).mask = some m ∧ ∃ v, s.val (env k t) m = some v ∧ v % 2 ^ 32 = full := ⟨_, rfl, _, rfl, rfl⟩
  have hu : nUnits 256 = some 8 := by decide
  have hb := h.shared_bytes t (.inl rfl) (n := 4) ho (by omega) ha rfl
  have hz : ((0 : Nat) == 1) = false := rfl
  have hstep : ∀ told pick, (Instr.alloc a a1).step (env k t) s told pick = tcStep (env k t) s (.alloc a a1) (Nat.pair 256 (1024 + o)) told pick (fun _ => do
        guard ((Cond.room 8).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 8)
        let l ← (env k t).span (32 * pick.num 0) tmemLanes 256
        pure [[.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.alloc (pick.num 0) 8) (some (.wait (.room 8))) (told.own 2)⟩], [.acc ⟨l, .rmw .weak (.alloc (pick.num 0) 8) none (told.own 4)⟩],
          [.acc ⟨smw k t.1 o 4, .write .weak (32 * pick.num 0)⟩], [.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .rmw .weak .rendezvousArrive none (told.own 5)⟩]])
      [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) (told.own 6)⟩]] := fun told pick => by
    simp only [Instr.step, hv, hv', hu, hb, h.alloc t, (side_zero (h.pair t)).1, (side_zero (h.pair t)).2, h.pair t, env_meet, h.peers t, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hz, Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.append_nil, ite_self]
    refine congrArg (fun f => tcStep (env k t) s (.alloc a a1) (Nat.pair 256 (1024 + o)) told pick f [[.acc ⟨[k.own (.meet t.1.val (t.2.val / 32) full s.meets)], .read .weak (.wait (.reached 33)) (told.own 6)⟩]]) (funext fun _ => ?_)
    cases hsp : (env k t).span (32 * pick.num 0) tmemLanes 256 with
    | none => simp [hsp]
    | some l =>
      have e : l.mapM (some : Loc → Option Loc) = some l := by simpa using Front.mapM_some (f := (some : Loc → Option Loc)) (g := id) (l := l) fun _ _ => rfl
      simp [hsp, e]
  obtain ⟨told, pick, rs, h3, h4, h5⟩ := h.tc A h1 h2 hstep ⟨told0, .all, by
    have hsp : (env k t).span (32 * Pick.all.num 0) tmemLanes 256 = some (cols k t.1 0 256) := h.span (b := 0) (by decide)
    simp only [hsp, guard]; rfl⟩
  refine ⟨h3, told.ins, ?_⟩
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · refine .inl ⟨by simpa using h5, _, _, _, h6, rs, _, rfl, ?_⟩
    split at h4 <;> rename_i h0
    · rw [ite_eq_left h0]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq] at h4
      obtain ⟨_, hg, l, hl, rfl⟩ := h4
      exact ⟨pick.num 0, l, told.own 2, told.own 4, told.own 5, hl, fun hb8 => Option.some.inj (hl.symm.trans (h.span (by omega))), hg, rfl⟩
    · rw [ite_eq_right h0]; exact h4
  · exact .inr ⟨by simpa using h5, h6⟩

/-- The cell that register `j` of a thread's `.16x256b` load or store is of, in the rows from `q` and the columns from `c`. -/
def cellOf (k : Job) (t : Thread k) (q c j : Nat) : Loc := cl k t.1 (q + (t.2.val % 32 / 4 + 8 * (j % 4 / 2))) (c + (8 * (j / 4) + 2 * (t.2.val % 32 % 4) + j % 2))
/-- Where a thread's `n` registers lie from row `q`, column `c`: in its warp's part of the rows. -/
structure Reach (t : Thread k) (q c n : Nat) : Prop where
  row : q / 32 = t.2.val % 128 / 32 ∧ q % 32 ≤ 16
  col : n % 4 = 0 ∧ c + 2 * n ≤ 512
omit h in
theorem at_lane {b q j : Nat} (hq : q < 128) (hj : b + j < 512) : tmemLane (tmemAt b q j) = q := by unfold tmemLane tmemAt; omega
omit h in
theorem singles {α β : Type} (f : α → β) (l : List α) : (l.flatMap fun x => [f x]) = l.map f := by induction l <;> simp_all
theorem Setup.tcCells {q c n : Nat} (R : Reach t q c n) : (env k t).tcCells .s16x256b false n (2 ^ 16 * q + c) 0 = some ((List.range n).map (cellOf k t q c)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := R
  have hl := env_lane t
  have hw : (env k t).tid % wgThreads / 32 = q / 32 := by rw [env_tid, h1]
  have hx : t.2.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have hq : q < 128 := by omega
  unfold Env.tcCells
  simp only [Bool.false_eq_true, ite_false, List.range_one, List.map_cons, List.map_nil, TcShape.off, hl, reduceCtorEq, false_and, Nat.one_mul, Nat.add_zero, singles, List.mapM_map, hw]
  refine Front.mapM_some fun j hj => ?_
  rw [List.mem_range] at hj
  unfold cellOf
  simp only [Function.comp]
  have hr : t.2.val % 32 / 4 + 8 * (j % 4 / 2) < 16 := by omega
  have hc : c + (8 * (j / 4) + 2 * (t.2.val % 32 % 4) + j % 2) < 512 := by omega
  generalize t.2.val % 32 / 4 + 8 * (j % 4 / 2) = q' at hr
  generalize 8 * (j / 4) + 2 * (t.2.val % 32 % 4) + j % 2 = c' at hc
  have e : tmemAt (2 ^ 16 * q + c) q' c' = tmemAt c (q + q') c' := by unfold tmemAt; omega
  rw [e, at_lane (by omega) hc, ite_eq_left (by omega)]
  exact h.cell_at (by omega) hc
omit h in
theorem fold_zip (v : Nat → Nat) (ds : List Nat) (s : State) : (ds.zip ((List.range ds.length).map v)).foldl (fun t (d, n) => t.set d n) s = ds.zipIdx.foldl (fun t (d, j) => t.set d (v j)) s := by
  have : ds.zip ((List.range ds.length).map v) = ds.zipIdx.map fun (d, j) => (d, v j) := by
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
    by_cases h : i < ds.length
    · simp [List.getElem?_range h, List.getElem?_eq_getElem h]
    · simp [List.getElem?_eq_none (show ds.length ≤ i by omega)]
  rw [this, List.foldl_map]

/-- A line that starts work on Tensor Memory and then meets. -/
theorem Setup.tcIssued {i : Instr Nat} (A : At (env k t) s i ns r s') {x : Nat} {c : AsyncOp} {unit : Lachesis.Told → List (Access Loc Nat .unit)} {z : Lachesis.Told → Pick → State}
    (hm : i.mask = some (.imm full)) (hs : ∀ told pick, i.step (env k t) s told pick = tcIssue (env k t) s i x told pick c (unit told) (z told pick)) :
    ∃ told pick r0, r = ⟨[.issue c] :: r0.own, [unit told]⟩ ∧ Meets k t s s' x false true (fun _ rest => rest = [] ∧ s'.regs = (z told pick).regs) r0 := by
  obtain ⟨h1, h2⟩ := at_full (i := i) (s := s) (t := t) hm
  obtain ⟨told, pick, h3⟩ := A.took (by
    have h4 : (full % 2 ^ 32) = full := rfl
    exact ⟨told0, .all, _, _, by
      rw [hs]; simp only [tcIssue, meetStep, hm, TState.val, h4, h.names, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]; rfl⟩)
  rw [hs] at h3
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨⟨r0, z0⟩, h3, rfl, rfl⟩ := h3
  refine ⟨told, pick, r0, rfl, ?_⟩
  rcases meetStep_cases h3 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩
  · exact ⟨rfl, told.ins, .inl ⟨by simpa using h4, _, _, [], by rw [h2, h.sync], rfl, rfl⟩⟩
  · exact ⟨rfl, told.ins, .inr ⟨by simpa using h4, by simp only [h2, meetEv, missed, env_meet]⟩⟩

/-- **A load of Tensor Memory**, of the thread's own cells. -/
theorem At.tcLd {ds : List Nat} {a : Src Nat} {q c : Nat} (A : At (env k t) s (.tcLd .s16x256b false ds a 0 0) [2 ^ 16 * q + c] r s') (hd : ds.Nodup) (R : Reach t q c ds.length) :
    ∃ (u : Nat → Val) (p : Nat → Nat) (r0 : StepOut Loc), r = ⟨[.issue .tcLd] :: r0.own, [(List.range ds.length).map fun j => ⟨[cellOf k t q c j], .read .weak (.feed .tmem) (u j)⟩]⟩ ∧
      Meets k t s s' (2 ^ 16 * q + c) false true (fun _ rest => rest = [] ∧ ∀ j d, ds[j]? = some d → s'.regs d = some ((u j).loaded 4 (p j))) r0 := by
  have hv := (vals_cons.1 A.args).1
  have hq : 2 ^ 16 * q + c < 2 ^ 32 := by have := h.tid t; have := R.row; have := R.col; omega
  have ha : tmemAt (2 ^ 16 * q + c) 0 0 = 2 ^ 16 * q + c := by unfold tmemAt; omega
  obtain ⟨told, pick, r0, h1, h2, ins, h3⟩ := h.tcIssued A (x := 2 ^ 16 * q + c) (c := .tcLd) (unit := fun told => (List.range ds.length).map fun j => ⟨[cellOf k t q c j], .read .weak (.feed .tmem) (told.unit 0 j)⟩)
    (z := fun told pick => ds.zipIdx.foldl (fun t (d, j) => t.set d ((told.unit 0 j).loaded 4 (pick.num j))) s) rfl (fun told pick => by
      simp only [Instr.step, hv, ha, h.tcCells R, Option.bind_eq_bind, Option.bind_some, zip_range, List.length_map, List.length_range, tcPack, fold_zip])
  refine ⟨told.unit 0, pick.num, r0, h1, h2, ins, h3.imp_left fun ⟨h4, u, v, rest, h5, h6, h7⟩ => ⟨h4, u, v, rest, h5, h6, fun j d hj => ?_⟩⟩
  have := fold_get (fun j => (told.unit 0 j).loaded 4 (pick.num j)) ds 0 s hd j d hj
  rw [Nat.zero_add] at this; rw [h7]; exact this
/-- **A store to Tensor Memory**, to the thread's own cells. -/
theorem At.tcSt {xs : List (Src Nat)} {ys : List Nat} {a : Src Nat} {q c : Nat} (A : At (env k t) s (.tcSt .s16x256b false a 0 0 xs) ((2 ^ 16 * q + c) :: ys) r s') (R : Reach t q c xs.length) :
    ∃ r0 : StepOut Loc, r = ⟨[.issue .tcSt] :: r0.own, [ys.zipIdx.map fun (y, j) => ⟨[cellOf k t q c j], .write .weak (y % 2 ^ 32)⟩]⟩ ∧ Meets k t s s' (2 ^ 16 * q + c) false true (fun _ rest => rest = []) r0 := by
  obtain ⟨hv, hy⟩ := vals_cons.1 A.args
  have hq : 2 ^ 16 * q + c < 2 ^ 32 := by have := h.tid t; have := R.row; have := R.col; omega
  have ha : tmemAt (2 ^ 16 * q + c) 0 0 = 2 ^ 16 * q + c := by unfold tmemAt; omega
  have hu : ys.flatMap (tcUnpack false) = ys.map (· % 2 ^ 32) := by rw [← singles]; rfl
  obtain ⟨told, pick, r0, h1, h2, ins, h3⟩ := h.tcIssued A (x := 2 ^ 16 * q + c) (c := .tcSt) (unit := fun _ => ys.zipIdx.map fun (y, j) => ⟨[cellOf k t q c j], .write .weak (y % 2 ^ 32)⟩) (z := fun _ _ => s) rfl (fun told pick => by
      simp only [Instr.step, hv, ha, hy, hu, h.tcCells R, Option.bind_eq_bind, Option.bind_some, List.zip_map_right, List.map_map]
      rw [← zip_vals (cellOf k t q c) (fun p => (⟨[p.1], .write .weak (p.2 % 2 ^ 32)⟩ : Access Loc Nat .unit)) (vals_length hy)]; rfl)
  exact ⟨r0, h1, h2, ins, h3.imp_left fun ⟨h4, u, v, rest, h5, h6, _⟩ => ⟨h4, u, v, rest, h5, h6⟩⟩
end
end Lachesis.MegaMhc
