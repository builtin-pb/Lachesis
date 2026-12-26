import Kernels.FA4Causal.KeepWhat

/-! # What a thread does with the scheduler's words, whatever it is told: the proof -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec} {rs : List Rec} {n pt : Nat}

/-! ## The first three meetings -/

/-- How many meetings came before line `p`, up to the third. -/
def metBy (p : Nat) : Nat := if p ≤ 22 then 0 else if p ≤ 25 then 1 else 2

/-- What `Begun` says of one record. -/
def HeardOne (t : Thread k) (r : Rec) : Prop := ∀ (m : Nat) (j j' : Nat) (o : Offer) (ins : Offers), m < 3 → (r.own[j]?).bind (·[j']?) = some (.meet (.meet t.1 (wp t) full m) o ins) →
  (∃ o', ins 0 = some o' ∧ o'.arg = if m = 0 then adr 0 else wp t) ∧ ∀ p o2, ins p = some o2 → o2.site = o.site

/-- A shuffle that takes lane 0's number, heard rightly. -/
theorem shfl_heard (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (hr : HeardOne t r) {p x y a v : Nat} (e : s.pc = p) (hl : line p = (none, .shfl .idx x y (.reg a) (.imm 0) (.imm 31) (.imm 4294967295))) (hxy : x ≠ y)
    (ha : s.val (env k d t) (.reg a) = some v) (hm : s.meets < 3) : z.meets = s.meets + 1 ∧ z.regs x = some (if s.meets = 0 then adr 0 else wp t) := by
  have hsrc : shflSrc .idx (env k d t).lane 0 31 = (0, true) := by simp [shflSrc]
  have key (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.shfl .idx x y (.reg a) (.imm 0) (.imm 31) (.imm 4294967295)) =
      meetStep (env k d t) s (.shfl .idx x y (.reg a) (.imm 0) (.imm 31) (.imm 4294967295)) (v % 2 ^ 32) false told pick [] ((told.ins 0).map fun o => (s.set x o.arg).set y 1) := by
    change ((s.val (env k d t) (.reg a)).bind fun A => _) = _
    simp only [ha, Option.bind_some, show s.val (env k d t) (.imm 0) = some 0 from rfl, show s.val (env k d t) (.imm 31) = some 31 from rfl, Option.bind_eq_bind, hsrc, ↓reduceIte]
    rfl
  obtain ⟨told, pick, hs⟩ := takes h (next_goes h hn).1 (by rw [e]; exact hl) (let ⟨r, z, e⟩ := meet_can (t := t) rfl; ⟨.all, .all, r, z, (key .all .all).trans e⟩) hn
  rw [key] at hs
  have hmk : (Instr.shfl .idx x y (.reg a) (.imm 0) (.imm 31) (.imm 4294967295) : Instr Reg).maskAt (env k d t) s = full := rfl
  obtain ⟨-, rfl, rfl⟩ := meetStep_read hs
  rw [hmk] at hr
  have first : ((StepOut.own (if ((if (MeetOk s told.ins && true) = true then (told.ins 0).map fun o => (s.set x o.arg).set y 1 else none).isSome) = true then (if (MeetOk s told.ins && true) = true then (⟨syncEvs (env k d t) s full (v % 2 ^ 32) false told ++ [], []⟩ : Rec) else ⟨[[meetEv (env k d t) s full (v % 2 ^ 32) told.ins]], []⟩)
      else (if (MeetOk s told.ins && true) = true then (⟨syncEvs (env k d t) s full (v % 2 ^ 32) false told ++ [], []⟩ : Rec) else ⟨[[meetEv (env k d t) s full (v % 2 ^ 32) told.ins]], []⟩).fail))[0]?).bind (·[0]?) = some (.meet (.meet t.1 (wp t) full s.meets) ⟨s.pc, v % 2 ^ 32⟩ told.ins) := by
    cases MeetOk s told.ins && true <;> cases (told.ins 0).map fun o => (s.set x o.arg).set y 1 <;> rfl
  obtain ⟨⟨o', h1, h2⟩, h3⟩ := hr _ _ _ _ _ hm first
  have ok : MeetOk s told.ins = true := all_of fun p o hp => by simpa using h3 p o hp
  refine ⟨rfl, ?_⟩
  simp [ok, h1, TState.adv, TState.set, hxy, h2]

/-- A line that is no meeting leaves their number. -/
theorem no_meet (h : Setup k d q) (hm : (line s.pc).2.mask = none) (hn : Next (env k d t) s r z) : z.meets = s.meets := by
  have valid {s' : State} {r : Rec} {z : State} (e : s'.pc = s.pc) (hv : Valid (env k d t) s' r z) : z.meets = s'.meets := by
    obtain ⟨g, i, hc, F⟩ := Warp.stepFacts hv
    obtain ⟨-, hl⟩ := line_at h hc
    rw [e] at hl
    rw [hl] at hm
    have := F.meets
    dsimp only at hm
    simpa [hm] using this
  rcases hn with hv | hf
  · exact valid rfl hv
  cases hf with
  | error => rfl
  | @unset _ _ r b full _ _ _ _ does _ => exact valid (s' := { s with regs := full }) (z := b) rfl does

theorem first_lines : ((List.range 27).all fun p => p = 22 || p = 25 || p = 26 || (line p).2.mask.isNone) = true := by decide +kernel
theorem rows_heard : (tab.all fun e => (!Nat.beq e.a 23 || (Nat.beq e.r 30 && (List.range 512).all fun x => Nat.beq (e.v.at x 0) 1024)) && (!Nat.beq e.a 26 || (Nat.beq e.r 34 && (List.range 512).all fun x => Nat.beq (e.v.at x 0) (x / 32))) &&
    (!Nat.beq e.a 27 || (Nat.beq e.r 36 && (List.range 512).all fun x => Nat.beq (e.v.at x 0) (x / 32)))) = true := by decide +kernel

/-- **What holds of a thread and of what it does next**, `n` answers noted, in part `pt` of the round. -/
structure Going (t : Thread k) (n pt : Nat) (s : State) (rs : List Rec) : Prop where
  keep : Keep t n pt s
  met : s.pc ≤ 26 → s.meets = metBy s.pc
  begun : Begun t rs

theorem Going.next (h : Setup k d q) (G : Going t n pt s (r :: rs)) (hn : Next (env k d t) s r z) (hz : Prog.Later (env k d t) z rs) (hr : rs ≠ []) : Going t (noted_ s.pc n) (next_ s.pc pt) z rs := by
  obtain ⟨hp, -, go⟩ := next_goes h hn
  have hx := h.tid t
  have hz' : z.pc < 5840 := by
    cases rs with
    | nil => exact (hr rfl).elim
    | cons r' rs => obtain ⟨_, u, hv, _⟩ := hz; exact (next_goes h hv).1
  have hb : HeardOne t r := fun m j j' o ins hm e => G.begun 0 m r j j' o ins hm (by have := List.length_pos_of_ne_nil hr; simp only [List.length_cons]; omega) rfl e
  have tail : Begun t rs := fun i m r' j j' o ins hm hi hr' e => G.begun (i + 1) m r' j j' o ins hm (by simp only [List.length_cons]; omega) hr' e
  have fw := goes_fwd hp go
  -- the three meetings
  have three : s.pc = 22 ∨ s.pc = 25 ∨ s.pc = 26 → z.meets = s.meets + 1 ∧ Heard3 t s z := fun hs => by
    obtain ⟨v, -, hk⟩ := G.keep.rows
    have rows := fun e (he : e ∈ tab) => List.all_eq_true.1 rows_heard e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, nbeq, List.all_eq_true, List.mem_range] at rows
    have m := G.met (by omega)
    rcases hs with e | e | e
    · rw [e] at m
      obtain ⟨h1, h2⟩ := shfl_heard h G.keep hn hb (x := 30) (y := 31) (a := 29) (v := 1024) e rfl (by decide) (fixed h G.keep e (by decide +kernel)) (by rw [m]; decide)
      refine ⟨h1, fun _ e' he ha => ?_⟩
      obtain ⟨h3, h4⟩ := (rows e' he).1.1.resolve_left (fun hh => hh (by omega))
      rw [h3, h2, m, h4 _ hx]; simp [metBy, adr]
    · rw [e] at m
      obtain ⟨h1, h2⟩ := shfl_heard h G.keep hn hb (x := 34) (y := 35) (a := 33) (v := wp t) e rfl (by decide) (hk ⟨33, 25, 26, .tid fun x => x / 32⟩ (List.mem_of_getElem? (i := 8) rfl) (by rw [e]; rfl)) (by rw [m]; decide)
      refine ⟨h1, fun _ e' he ha => ?_⟩
      obtain ⟨h3, h4⟩ := (rows e' he).1.2.resolve_left (fun hh => hh (by omega))
      rw [h3, h2, m, h4 _ hx]; simp [metBy, adr]
    · rw [e] at m
      obtain ⟨h1, h2⟩ := shfl_heard h G.keep hn hb (x := 36) (y := 37) (a := 34) (v := wp t) e rfl (by decide) (hk ⟨34, 26, 27, .tid fun x => x / 32⟩ (List.mem_of_getElem? (i := 9) rfl) (by rw [e]; rfl)) (by rw [m]; decide)
      refine ⟨h1, fun _ e' he ha => ?_⟩
      obtain ⟨h3, h4⟩ := (rows e' he).2.resolve_left (fun hh => hh (by omega))
      rw [h3, h2, m, h4 _ hx]; simp [metBy, adr]
  refine ⟨keep_next h G.keep hn (fun hs => (three hs).2 hs) hz', fun h26 => ?_, tail⟩
  have h1 : z.pc = s.pc + 1 := by
    rcases go with e | ⟨e, -⟩ | ⟨j, g, e, -⟩
    · omega
    · exact e
    · have : ((List.range 27).all fun p => match line p with | (_, .bra _) => false | _ => true) = true := by decide +kernel
      have := List.all_eq_true.1 this s.pc (List.mem_range.2 (by omega))
      rw [e] at this; cases this
  have m := G.met (by omega)
  by_cases hs : s.pc = 22 ∨ s.pc = 25 ∨ s.pc = 26
  · rw [(three hs).1, m, h1]
    rcases hs with e | e | e
    · rw [e]; rfl
    · rw [e]; rfl
    · omega
  · have := List.all_eq_true.1 first_lines s.pc (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
    rw [no_meet h (this.resolve_left (by omega)) hn, m, h1]
    unfold metBy; repeat' split
    all_goals omega

theorem going (h : Setup k d q) (hb : Begun t rs) : Going t 0 0 (env k d t).start rs := by
  refine ⟨⟨⟨0, by decide, fun e he hl => ?_⟩, fun e he => (by cases he), ?_, fun _ => ⟨rfl, rfl⟩, ⟨Nat.le_refl 0, Nat.zero_le _⟩⟩, fun _ => rfl, hb⟩
  · have : (tab.all fun e => !e.live 0 || (Nat.beq e.r 0 && (List.range 512).all fun x => Nat.beq (e.v.at x 0) x)) = true := by decide +kernel
    have := List.all_eq_true.1 this e he
    rw [show e.live 0 = true from hl] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, nbeq, List.all_eq_true, List.mem_range] at this
    rw [this.1, this.2 _ (h.tid t), h.initial t]; rfl
  · have := h.tid t
    change (zone 0).has t.2.val = true
    simp only [show zone 0 = ⟨0, 0, 16, false, 1⟩ from rfl, Zone.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_false, Bool.true_or, and_true]
    omega

/-! ## Records -/

theorem Words.off {c : Nat} (h : Words c r) (b : BarId) : ¬AtBar c b r := fun ⟨st, hst, a, ha, hl⟩ => by
  obtain ⟨p, -, -, e⟩ := h.1 st hst a ha _ hl; rw [sm_eq] at e; cases e
theorem talk_else {c : Nat} {l : Loc} (hl : Else l) : ¬Talk c l := by rintro (⟨p, -, -, rfl⟩ | rfl); exacts [hl.1 _ _ rfl, hl.2 _ _ rfl]
theorem Allocs.touches {c : Nat} (h : Allocs c r) : ¬Touches c r := by
  rintro (⟨st, hst, a, ha, l, hl, ht⟩ | ⟨u, hu, -⟩)
  · rcases h.2 st hst a ha with h1 | ⟨b, rfl, -⟩
    · exact talk_else (h1 l hl) ht
    · obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 hl
      rcases ht with ⟨p', h3, h4, e⟩ | e
      · obtain rfl := sm_inj e; unfold handleAt at h1 h2; omega
      · rw [sm_eq] at e; cases e
  · rw [h.1] at hu; cases hu
theorem Allocs.off {c : Nat} (h : Allocs c r) (b : BarId) : ¬AtBar c b r := fun ⟨st, hst, a, ha, hl⟩ => by
  rcases h.2 st hst a ha with h1 | ⟨b, rfl, -⟩
  · exact (h1 _ hl).2 _ _ rfl
  · obtain ⟨p, e, -⟩ := mem_by.1 hl; rw [sm_eq] at e; cases e
/-- A barrier's record: its accesses are at the barrier or elsewhere altogether. -/
theorem Cross.fp {c : Nat} {b : BarId} {m m' : Nat} {w : Bool} (h : Cross c b m m' w r) : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Else l ∨ l = .bar c b := fun st hst a ha l hl => by
  obtain ⟨rest, u, v, -, h1, h2⟩ := h
  rw [h2] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact .inl (h1 st hst a ha l hl)
    · obtain rfl := List.mem_singleton.1 hst
      simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
      exact .inr (List.mem_singleton.1 hl)
  · cases w with
    | false => cases hst
    | true =>
      obtain rfl := List.mem_singleton.1 hst
      simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
      exact .inr (List.mem_singleton.1 hl)
theorem Cross.unit {c : Nat} {b : BarId} {m m' : Nat} {w : Bool} (h : Cross c b m m' w r) : r.unit = [] := let ⟨_, _, _, h, _⟩ := h; h
theorem Cross.touches {c m m' : Nat} {w : Bool} (h : Cross c 2 m m' w r) : ¬Touches c r := by
  rintro (⟨st, hst, a, ha, l, hl, ht⟩ | ⟨u, hu, -⟩)
  · rcases h.fp st hst a ha l hl with h1 | rfl
    · exact talk_else h1 ht
    · rcases ht with ⟨p, -, -, e⟩ | e
      · rw [sm_eq] at e; cases e
      · simp at e
  · rw [h.unit] at hu; cases hu
theorem Cross.early {c : Nat} (h : Cross c 0 0 512 true r) : Early c r ∧ Bar0 c r := by
  obtain ⟨rest, u, v, h0, h1, h2⟩ := h
  exact ⟨.inr (.inr ⟨rest, u, v, h0, by rw [h2, List.append_assoc]; rfl, fun st hst a ha l hl => talk_else (h1 st hst a ha l hl)⟩), [.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 512 1) none u⟩], by rw [h2]; simp, _, List.mem_singleton.2 rfl, List.mem_singleton.2 rfl, rfl⟩

/-! ## The three statements -/

theorem letters_from (h : Setup k d q) : ∀ {rs : List Rec} {s : State} {n pt : Nat}, Going t n pt s rs → 175 ≤ s.pc → Prog.Later (env k d t) s rs → Letters t.1 (wp t) (ln t) n pt rs
  | [], _, _, _, _, _, _ => .nil
  | r :: rs, s, n, pt, G, hp, hl => by
    obtain ⟨z', z, hn, hz⟩ := hl
    have hz : Prog.Later (env k d t) z rs := ⟨z', hz⟩
    obtain ⟨hp', -, go⟩ := next_goes h hn
    refine .cons (n' := noted_ s.pc n) (p' := next_ s.pc pt) ?_ ?_
    · have oth (hs : s.pc ∉ lets) (ht : ¬Touches t.1 r) : Letter t.1 (wp t) (ln t) n pt r (noted_ s.pc n) (next_ s.pc pt) := by rw [(next_eq hs n pt).1, (next_eq hs n pt).2]; exact .other ht
      rcases what h G.keep hn with ⟨h1, h2, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨e, h1⟩ | ⟨h1, -⟩ | ⟨e, -, w, h1, -⟩
      · exact oth h2 h1.touches
      · exact h1
      · omega
      · exact oth (by rw [e]; decide) h1.touches
      · omega
      · exact oth ((by decide : ∀ p ∈ [747, 1375, 1384, 4426, 4435, 5837], p ∉ lets) _ e) h1.touches
    · by_cases hr : rs = []
      · subst hr; exact .nil
      have G' := G.next h hn hz hr
      refine letters_from h G' ?_ hz
      rcases goes_fwd hp' go with e | e | e <;> omega

theorem early_from (h : Setup k d q) : ∀ {rs : List Rec} {s : State}, Going t 0 0 s rs → s.pc < 175 → Prog.Later (env k d t) s rs →
    ∃ pro rest, rs = pro ++ rest ∧ (∀ r ∈ pro, Early t.1 r) ∧ Letters t.1 (wp t) (ln t) 0 0 rest ∧
      (rest ≠ [] → (∃ (i : Nat) (r : Rec), pro[i]? = some r ∧ Bar0 t.1 r) ∧ (s.pc ≤ 154 → ∃ (i i' : Nat) (r r' : Rec), i < i' ∧ pro[i]? = some r ∧ pro[i']? = some r' ∧ Bar0 t.1 r ∧ Bar0 t.1 r'))
  | [], _, _, _, _ => ⟨[], [], rfl, by simp, .nil, fun e => (e rfl).elim⟩
  | r :: rs, s, G, hp, hl => by
    obtain ⟨z', z, hn, hz⟩ := hl
    have hz : Prog.Later (env k d t) z rs := ⟨z', hz⟩
    obtain ⟨hp', -, go⟩ := next_goes h hn
    have hle : s.pc ∉ lets := fun e => by have := (by decide : ∀ p ∈ lets, 175 ≤ p) _ e; omega
    obtain ⟨early, bar⟩ : Early t.1 r ∧ (s.pc = 154 ∨ s.pc = 174 → Bar0 t.1 r ∨ z.pc = 5840) := by
      rcases what h G.keep hn with ⟨h1, -, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨e, -⟩ | ⟨-, h1⟩ | ⟨e, -⟩
      · exact ⟨.inl h1.touches, fun e => .inr (h2 e)⟩
      · exact (hle h1).elim
      · exact ⟨.inr (.inl h2), by omega⟩
      · omega
      · exact ⟨h1.early.1, fun _ => .inl h1.early.2⟩
      · have := (by decide : ∀ p ∈ [747, 1375, 1384, 4426, 4435, 5837], 175 ≤ p) _ e; omega
    by_cases hr : rs = []
    · subst hr
      exact ⟨[r], [], rfl, by simpa using early, .nil, fun e => (e rfl).elim⟩
    have G' := G.next h hn hz hr
    rw [(next_eq hle 0 0).1, (next_eq hle 0 0).2] at G'
    have hz' : z.pc ≠ 5840 := fun e => hr (Replay.ended (e.trans (h.length t).symm) hz)
    have fw := (goes_fwd hp' go).resolve_left hz'
    by_cases hz5 : 175 ≤ z.pc
    · have e : s.pc = 174 := by omega
      exact ⟨[r], rs, rfl, by simpa using early, letters_from h G' hz5 hz, fun _ => ⟨⟨0, r, rfl, (bar (.inr e)).resolve_right hz'⟩, by omega⟩⟩
    · obtain ⟨pro, rest, rfl, h1, h2, h3⟩ := early_from h G' (by omega) hz
      refine ⟨r :: pro, rest, rfl, by simpa using ⟨early, h1⟩, h2, fun hne => ?_⟩
      obtain ⟨⟨i, r1, h4, h5⟩, h6⟩ := h3 hne
      refine ⟨⟨i + 1, r1, h4, h5⟩, fun h154 => ?_⟩
      by_cases e : s.pc = 154
      · exact ⟨0, i + 1, r, r1, by omega, rfl, h4, (bar (.inl e)).resolve_right hz', h5⟩
      · obtain ⟨i, i', r1, r2, h7, h8, h9, h10⟩ := h6 (by omega)
        exact ⟨i + 1, i' + 1, r1, r2, by omega, h8, h9, h10⟩

/-- **Whatever a thread is told**, its records are those of the first lines, and then the scheduler's words are used in their order. -/
theorem letters (h : Setup k d q) {rs : List Rec} (hl : Prog.Later (env k d t) (env k d t).start rs) (hb : Begun t rs) :
    ∃ pro rest, rs = pro ++ rest ∧ (∀ r ∈ pro, Early t.1 r) ∧ Letters t.1 (wp t) (ln t) 0 0 rest ∧
      (rest ≠ [] → ∃ (i i' : Nat) (r r' : Rec), i < i' ∧ pro[i]? = some r ∧ pro[i']? = some r' ∧ Bar0 t.1 r ∧ Bar0 t.1 r') := by
  obtain ⟨pro, rest, h1, h2, h3, h4⟩ := early_from h (going h hb) (show 0 < 175 by decide) hl
  exact ⟨pro, rest, h1, h2, h3, fun hne => (h4 hne).2 (Nat.zero_le _)⟩

/-- Each record is of a line that a thread as the table has it is at. -/
theorem along (h : Setup k d q) : ∀ {rs : List Rec} {s : State} {n pt : Nat}, Going t n pt s rs → Prog.Later (env k d t) s rs → ∀ {i : Nat} {r : Rec}, rs[i]? = some r →
    ∃ s n pt z, Going t n pt s (r :: rs.drop (i + 1)) ∧ Next (env k d t) s r z ∧ Prog.Later (env k d t) z (rs.drop (i + 1))
  | r :: rs, s, n, pt, G, ⟨z', z, hn, hz⟩, 0, r', hi => by cases hi; exact ⟨s, n, pt, z, G, hn, z', hz⟩
  | r :: rs, s, n, pt, G, ⟨z', z, hn, hz⟩, i + 1, r', hi => by
    have hi : rs[i]? = some r' := hi
    exact along h (G.next h hn ⟨z', hz⟩ (by rintro rfl; cases hi)) ⟨z', hz⟩ hi

/-- Behind the last arrival at barrier 2 no line meets it. -/
theorem after_two (h : Setup k d q) : ∀ {rs : List Rec} {s : State} {n pt : Nat}, Going t n pt s rs → Prog.Later (env k d t) s rs → ((4427 ≤ s.pc ∧ s.pc < 4430 ∧ wp t < 8) ∨ s.pc = 5838) → ∀ r ∈ rs, ¬AtBar t.1 2 r
  | r :: rs, s, n, pt, G, ⟨z', z, hn, hz⟩, hp, r', hr' => by
    obtain ⟨hp', -, go⟩ := next_goes h hn
    have hs : s.pc = 4427 ∨ s.pc = 4428 ∨ s.pc = 4429 ∨ s.pc = 5838 := by omega
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact (next_easy h (by rcases hs with e | e | e | e <;> rw [e] <;> rfl) hn).bar2
    have hne : rs ≠ [] := by rintro rfl; cases hr'
    have G' := G.next h hn ⟨z', hz⟩ hne
    have hz' : z.pc ≠ 5840 := fun e => hne (Replay.ended (e.trans (h.length t).symm) ⟨z', hz⟩)
    refine after_two h G' ⟨z', hz⟩ ?_ r' hr'
    rcases hs with e | e | e | e
    · rcases go with g | ⟨g, -⟩ | ⟨j, g, g1, -⟩
      · exact (hz' g).elim
      · omega
      · rw [e] at g1; cases g1
    · rcases go with g | ⟨g, -⟩ | ⟨j, g, g1, -⟩
      · exact (hz' g).elim
      · omega
      · rw [e] at g1; cases g1
    · rcases go with g | ⟨g, -⟩ | ⟨j, g, g1, g2, -⟩
      · exact (hz' g).elim
      · have := (here G'.keep (g.trans (congrArg (· + 1) e)) (show zone 4430 = ⟨4430, 8, 12, false, 1⟩ from rfl) (show (part_ 4430).2 = (0, 5) from rfl)).1
        omega
      · rw [e] at g1; cases g1; exact .inr g2
    · rcases go with g | ⟨-, g, -⟩ | ⟨j, g, g1, -⟩
      · exact (hz' g).elim
      · rw [e] at g; exact (g rfl).elim
      · rw [e] at g1; cases g1

/-- What block `c`'s threads do at barrier 2, whatever they are told: warps 0 to 12 alone come there, and who does not wait does not come again. -/
theorem crossings (h : Setup k d q) {rs : List Rec} (hl : Prog.Later (env k d t) (env k d t).start rs) (hb : Begun t rs) {i : Nat} {r : Rec} (hi : rs[i]? = some r) :
    (∀ u ∈ r.unit, ∀ a ∈ u, .bar t.1 2 ∉ a.fp) ∧ (AtBar t.1 2 r → t.2.val < 416 ∧ ∃ w, Crosses t.1 2 416 416 w r ∧ (w = false → ∀ (i' : Nat) (r' : Rec), i < i' → rs[i']? = some r' → ¬AtBar t.1 2 r')) := by
  obtain ⟨s, n, pt, z, G, hn, hz⟩ := along h (going h hb) hl hi
  rcases what h G.keep hn with ⟨h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, m, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, hw, w, h1, h2⟩
  · exact ⟨fun u hu a ha hl => (h1.unit u hu a ha _ hl).1 2 rfl, fun h2 => (h1.bar2 h2).elim⟩
  · exact ⟨fun u hu a ha hl => (by obtain ⟨p, -, -, e⟩ := h1.2 u hu a ha _ hl; rw [sm_eq] at e; cases e), fun h2 => (h1.off 2 h2).elim⟩
  · have key {o : Nat} : ¬AtBar t.1 2 ⟨[[.acc ⟨mb t.1 o, .fresh m⟩]], []⟩ := fun ⟨st, hst, a, ha, hl⟩ => by
      obtain rfl := List.mem_singleton.1 hst
      simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
      obtain ⟨p, e, -⟩ := mem_by.1 hl; rw [sm_eq] at e; cases e
    rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨by simp, fun h2 => (key h2).elim⟩
  · exact ⟨by simp [h1.1], fun h2 => (h1.off 2 h2).elim⟩
  · refine ⟨by simp [h1.unit], fun ⟨st, hst, a, ha, hl⟩ => ?_⟩
    rcases h1.fp st hst a ha _ hl with h2 | h2
    · exact (h2.2 _ _ rfl).elim
    · simp at h2
  · refine ⟨by simp [h1.unit], fun _ => ⟨by have : wp t = t.2.val / 32 := rfl; omega, w, ?_, fun e i' r' hi' hr' => ?_⟩⟩
    · obtain ⟨rest, u, v, h3, h4, h5⟩ := h1
      exact ⟨rest, u, v, h3, fun st hst a ha hl => (h4 st hst a ha _ hl).2 _ _ rfl, h5⟩
    · have hm : r' ∈ rs.drop (i + 1) := by
        refine List.mem_of_getElem? (i := i' - (i + 1)) ?_
        rw [List.getElem?_drop, show i + 1 + (i' - (i + 1)) = i' by omega]; exact hr'
      have hne : rs.drop (i + 1) ≠ [] := fun e => by rw [e] at hm; cases hm
      have hz' : z.pc ≠ 5840 := fun e => hne (Replay.ended (e.trans (h.length t).symm) hz)
      refine after_two h (G.next h hn hz hne) hz ?_ r' hm
      obtain ⟨-, -, go⟩ := next_goes h hn
      rcases go with g | ⟨g, -⟩ | ⟨j, g, g1, -⟩
      · exact (hz' g).elim
      · rcases h2 e with ⟨e, h8⟩ | e <;> omega
      · rcases h2 e with ⟨e, -⟩ | e <;> (rw [e] at g1; cases g1)

/-- Who writes the word of Tensor Memory's handle, whatever it was told, writes 0. -/
theorem handles (h : Setup k d q) {rs : List Rec} (hl : Prog.Later (env k d t) (env k d t).start rs) (hb : Begun t rs) {i : Nat} {r : Rec} (hi : rs[i]? = some r) :
    (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.writes = true → ∀ p, handleAt ≤ p → p < handleAt + 4 → sm t.1 p ∈ a.fp → ∃ b, a = ⟨by_ t.1 handleAt 4, .write .weak (32 * b)⟩ ∧ 32 * b % 2 ^ 32 = 0) ∧
    ∀ u ∈ r.unit, ∀ a ∈ u, a.op.writes = true → ∀ p, handleAt ≤ p → p < handleAt + 4 → sm t.1 p ∉ a.fp := by
  obtain ⟨s, n, pt, z, G, hn, -⟩ := along h (going h hb) hl hi
  have h280 : handleAt = 280 := rfl
  have word {p : Nat} (h1 : handleAt ≤ p) (h2 : p < handleAt + 4) (e : ∃ p', 2336 ≤ p' ∧ p' < 2368 ∧ sm t.1 p = sm t.1 p') : False := by
    obtain ⟨p', h3, h4, e⟩ := e; obtain rfl := sm_inj e; omega
  have bar {b : BarId} {m m' : Nat} {w : Bool} (h1 : Cross t.1 b m m' w r) : (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.writes = true → ∀ p, handleAt ≤ p → p < handleAt + 4 → sm t.1 p ∈ a.fp → ∃ b, a = ⟨by_ t.1 handleAt 4, .write .weak (32 * b)⟩ ∧ 32 * b % 2 ^ 32 = 0) ∧
      ∀ u ∈ r.unit, ∀ a ∈ u, a.op.writes = true → ∀ p, handleAt ≤ p → p < handleAt + 4 → sm t.1 p ∉ a.fp := ⟨fun st hst a ha _ p _ _ hl => (h1.fp st hst a ha _ hl).elim (fun h2 => (h2.1 _ _ rfl).elim) fun h2 => (by rw [sm_eq] at h2; cases h2), by simp [h1.unit]⟩
  rcases what h G.keep hn with ⟨h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, m, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, -, w, h1, -⟩
  · exact ⟨fun st hst a ha hw p h2 h3 hl => (((h1.own st hst a ha _ hl).1 p rfl).2 hw (by omega)).elim, fun u hu a ha hw p h2 h3 hl => ((h1.unit u hu a ha _ hl).2 hw p rfl).2 (by omega)⟩
  · exact ⟨fun st hst a ha _ p h2 h3 hl => (word h2 h3 (h1.1 st hst a ha _ hl)).elim, fun u hu a ha _ p h2 h3 hl => word h2 h3 (h1.2 u hu a ha _ hl)⟩
  · have key {o : Nat} (ho : 2336 ≤ o ∧ o + 8 ≤ 2368) (e : r = ⟨[[.acc ⟨mb t.1 o, .fresh m⟩]], []⟩) : Words t.1 r := by
      subst e; exact ⟨by simpa using by_words (c := t.1) ho.1 ho.2, by simp⟩
    have h1 : Words t.1 r := by rcases h1 with ⟨-, e⟩ | ⟨-, e⟩; exacts [key (by decide) e, key (by decide) e]
    exact ⟨fun st hst a ha _ p h2 h3 hl => (word h2 h3 (h1.1 st hst a ha _ hl)).elim, fun u hu a ha _ p h2 h3 hl => word h2 h3 (h1.2 u hu a ha _ hl)⟩
  · exact ⟨fun st hst a ha _ p _ _ hl => (h1.2 st hst a ha).resolve_left fun h2 => (h2 _ hl).1 _ _ rfl, by simp [h1.1]⟩
  · exact bar h1
  · exact bar h1

end Lachesis.FA4Causal
