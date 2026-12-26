import Proofs.Kit.Round
import Proofs.Kit.Kit

/-!
# Kernel proofs: a kernel's runs in rounds of `bar.sync 0`

`Round.lean` states the barrier's facts over any execution, each on premises about its words and the rounds of its
accesses. For a kernel's launch (`KLaunch`) they follow from the shape of each thread's records alone: data records
(an ordinary load or store, an `ld.global.nc` read or the exit, of global bytes or the thread's CTA's shared bytes)
and the records of its `bar.sync 0`s, the `m`-th at its warp's instance `m` and, with index `m`, at its CTA's barrier
word `.bar c 0` (`Phased`), read off the kernel's annotation. The round of an access is the barrier records before it
(`rnd`). Proved here once, for every launch and every code whose runs are phased:
* `rounds`: the execution's rounds (`Exec.Rounds`) at the words `.bar c 0`, the CTA's threads their participants, each
  weighing `weight` toward the count, 32 for each warp (`weight_sum`);
* `no_race`: no race where two threads' data accesses of one byte, one a write, are of one CTA and two rounds;
* `quiet`: no access outside its CTA's lifetime, no phase window, no invalid access, no Tensor Memory held;
* `no_hang_at`: no stall where every thread makes more barriers than a least-ranked waiting event's round
  (`Exec.no_hang_at`, a wait of round `m` ranked `2m` at its warp's instance, `2m + 1` at its CTA's barrier word,
  `rank`); `not_hangs`, the launch's (`Prog.Hangs`) where every run stopped anywhere makes at most `M` barriers, `M`
  once exited;
* `sites`: under `Prog.Met`, a meeting at a barrier's instance reads offers of the instance's one line and barrier 0.
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A thread's records -/

/-- The record of a thread's `bar.sync 0` at line `c`, its `m + 1`-th (`Step.syncEvs`, `Step.barEvs`): its warp's
meeting and arrival at instance `m`, its wait there, its arrival at its CTA's barrier word (its weight toward the
CTA's count) and its wait for the phase that arrival read to complete. -/
def barRec (env : Env Reg Loc) (m c : Nat) (ins : Offers) (u0 w0 u w : Val) : StepOut Loc :=
  ⟨[[.meet (env.meet full m) { site := c, arg := 0 } ins,
      .acc ⟨[env.meet full m], .rmw .weak .rendezvousArrive none u0⟩],
    [.acc ⟨[env.meet full m], .read .weak (.wait (.reached (env.peers full))) w0⟩],
    [.acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩],
    [.acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩

/-- The record of a failed meeting there (`MeetOk`): the meeting, then the failure. -/
def badRec (env : Env Reg Loc) (m c : Nat) (ins : Offers) : StepOut Loc :=
  ⟨[[.meet (env.meet full m) { site := c, arg := 0 } ins], [.fail]], []⟩

/-- **`bar.sync 0`'s step** at the state's line, the thread's `m + 1`-th: its record is `barRec`, every offer of the
instance at the line and naming barrier 0, the thread one meeting on at the next line; or `badRec`, an offer elsewhere, the meeting
failed, the thread at its end. -/
theorem barSync_step {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc} {m : Nat}
    (hc : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync)) (hm : s.meets = m)
    (hv : Valid env s r s') :
    (∃ ins u0 w0 u w, (ins.all (·.site == s.pc) && ins.all (·.arg == 0)) = true ∧ r = barRec env m s.pc ins u0 w0 u w ∧
      s' = { s with meets := s.meets + 1 }.adv) ∨
    (∃ ins, (ins.all (·.site == s.pc) && ins.all (·.arg == 0)) = false ∧ r = badRec env m s.pc ins ∧
      s' = { s with pc := env.code.length, meets := s.meets + 1 }) := by
  subst hm
  obtain ⟨told, pick, h⟩ := valid_line hc hv
  have hid : s.barId env (.imm 0) = some 0 := by simp [TState.barId, TState.val]
  have hcnt : env.barCount 0 true = some env.ctaSize := by
    simp [Env.barCount]
  simp only [Instr.step, hid, TState.val, Nat.zero_mod, BarForm.sync_waits, hcnt, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at h
  rcases meetStep_cases h with ⟨ok, rfl, rfl⟩ | ⟨bad, rfl, rfl⟩
  · exact .inl ⟨told.ins, _, _, _, _, ok, rfl, rfl⟩
  · exact .inr ⟨told.ins, bad, rfl, by simp [TState.past, Instr.holds, Instr.dsts]⟩

/-- **A `bar.sync 0` line's step, given**: at the thread's `m + 1`-th meeting, every offer of the instance at the line
and naming barrier 0, the record `barRec` of any values read, the thread one meeting on. -/
theorem bar_valid {env : Env Reg Loc} {s : TState Reg} {c m : Nat}
    (hc : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync)) (hpc : s.pc = c)
    (hm : s.meets = m) {ins : Offers} (hok : ins.all (·.site == c) = true) (harg : ArgOk 0 ins = true)
    (u0 w0 u w : Val) : Valid env s (barRec env m c ins u0 w0 u w) { s with meets := s.meets + 1 }.adv := by
  refine valid_of (told := ⟨fun j => [u0, w0, u, w].getD j u0, fun _ _ => u0, ins⟩) (pick := .all) hc ?_
  have hid : s.barId env (.imm 0) = some 0 := by simp [TState.barId, TState.val]
  have hcnt : env.barCount 0 true = some env.ctaSize := by simp [Env.barCount]
  simp only [Instr.step, hid, TState.val, Nat.zero_mod, BarForm.sync_waits, hcnt, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rw [meetStep_some (i := .bar (.imm 0) (.imm 0) .sync) rfl (names_full rfl) (by simp [MeetOk, hpc, hok, harg])]
  simp [barRec, syncEvs, meetEv, barEvs, hm, hpc, maskAt_full (i := .bar (.imm 0) (.imm 0) .sync) rfl]

/-- A data event of a thread of CTA `c`: the exit, or a load returning its value or a store, of any strength, or an
`ld.global.nc` read, of bytes no CTA owns (a global or a parameter's byte) or `c`'s shared bytes. -/
def Ev.Data (c : Nat) : Ev Loc → Prop
  | .acc ⟨fp, a⟩ => (∀ l ∈ fp, l.ByteAt none ∨ ∃ nm b, l = .byte nm (some (c, none)) b) ∧
      ((∃ s v, a = .read s .ret v) ∨ (∃ s n, a = .write s n) ∨ ∃ v, a = .nc v)
  | .exit => True
  | _ => False

/-- A data record of a thread of CTA `c`: no unit, and no event or one data event. -/
def StepOut.Data (c : Nat) (r : StepOut Loc) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ x, r.own = [[x]] ∧ x.Data c)

/-- **A thread's records in rounds**, for a thread of CTA `c`: data records and its `bar.sync 0` records, the `m`-th
of these (from 0) at instance `m` and round `m + 1` (`barRec`), at line `site m`. -/
inductive Phased (env : Env Reg Loc) (c : Nat) (site : Nat → Nat) : Nat → List (StepOut Loc) → Prop
  | nil : Phased env c site 0 []
  | data {m : Nat} {rs : List (StepOut Loc)} {r : StepOut Loc} : Phased env c site m rs → r.Data c →
      Phased env c site m (rs ++ [r])
  | bar {m : Nat} {rs : List (StepOut Loc)} {ins : Offers} {u0 w0 u w : Val} : Phased env c site m rs →
      Phased env c site (m + 1) (rs ++ [barRec env m (site m) ins u0 w0 u w])

/-- A run stopped anywhere up to its first failed line: phased, or phased then a failed meeting. -/
def PhasedUpTo (env : Env Reg Loc) (c : Nat) (site : Nat → Nat) (rs : List (StepOut Loc)) : Prop :=
  (∃ m, Phased env c site m rs) ∨ ∃ m rs0 ins, Phased env c site m rs0 ∧ rs = rs0 ++ [badRec env m (site m) ins]

/-- A barrier record: its third stage an access of a CTA barrier's word. -/
def StepOut.isBar (r : StepOut Loc) : Bool := match r.own with
  | [_, _, [.acc ⟨[.bar ..], _⟩], _] => true
  | _ => false

/-- **The round of record `i`**: the barrier records before it. -/
def rnd (rs : List (StepOut Loc)) (i : Nat) : Nat := ((rs.take i).filter StepOut.isBar).length

/-! ## The rounds of records -/

namespace Phased

/-- No record comes before the first. -/
theorem rnd_zero (rs : List (StepOut Loc)) : rnd rs 0 = 0 := by simp [rnd]

/-- Past record `i`, the round goes up by one where it is a barrier record. -/
theorem rnd_succ {rs : List (StepOut Loc)} {i : Nat} {r : StepOut Loc} (h : rs[i]? = some r) :
    rnd rs (i + 1) = rnd rs i + if r.isBar then 1 else 0 := by
  simp only [rnd, List.take_add_one, h, Option.toList_some, List.filter_append, List.length_append]
  cases hb : r.isBar <;> simp [List.filter, hb]

/-- The round never goes down from one record to the next. -/
theorem rnd_le_succ (rs : List (StepOut Loc)) (i : Nat) : rnd rs i ≤ rnd rs (i + 1) := by
  cases h : rs[i]? with
  | none =>
    have : rs.length ≤ i := List.getElem?_eq_none_iff.1 h
    simp [rnd, List.take_of_length_le this, List.take_of_length_le (Nat.le_succ_of_le this)]
  | some r => rw [rnd_succ h]; omega

/-- The round is monotone in the record. -/
theorem rnd_mono (rs : List (StepOut Loc)) {i j : Nat} (h : i ≤ j) : rnd rs i ≤ rnd rs j :=
  monotone_nat_of_le_succ (rnd_le_succ rs) h

/-- A barrier record's round is below every later record's. -/
theorem rnd_lt {rs : List (StepOut Loc)} {i j : Nat} {r : StepOut Loc} (h : rs[i]? = some r) (hb : r.isBar = true)
    (hij : i < j) : rnd rs i < rnd rs j := by
  have := rnd_succ h
  rw [hb] at this
  have := rnd_mono rs (Nat.succ_le_of_lt hij)
  simp at *
  omega

/-- A round below record `i`'s is a barrier record's before it. -/
theorem bar_of_lt {rs : List (StepOut Loc)} {i m : Nat} (h : m < rnd rs i) :
    ∃ j < i, ∃ r, rs[j]? = some r ∧ r.isBar = true ∧ rnd rs j = m := by
  induction i with
  | zero => simp [rnd_zero] at h
  | succ i ih =>
    cases hr : rs[i]? with
    | none =>
      have : rs.length ≤ i := List.getElem?_eq_none_iff.1 hr
      have e : rnd rs (i + 1) = rnd rs i := by
        simp [rnd, List.take_of_length_le this, List.take_of_length_le (Nat.le_succ_of_le this)]
      obtain ⟨j, hj, hr'⟩ := ih (e ▸ h)
      exact ⟨j, by omega, hr'⟩
    | some r =>
      rw [rnd_succ hr] at h
      by_cases hm : m < rnd rs i
      · obtain ⟨j, hj, hr'⟩ := ih hm
        exact ⟨j, by omega, hr'⟩
      · cases hb : r.isBar
        · simp [hb] at h; omega
        · simp [hb] at h
          exact ⟨i, by omega, r, hr, hb, by omega⟩

/-- Two barrier records of one round are one. -/
theorem bar_unique {rs : List (StepOut Loc)} {j j' : Nat} {r r' : StepOut Loc} (h : rs[j]? = some r) (h' : rs[j']? = some r')
    (hb : r.isBar = true) (hb' : r'.isBar = true) (he : rnd rs j = rnd rs j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | rfl | hl
  · exact absurd he (Nat.ne_of_lt (rnd_lt h hb hl))
  · rfl
  · exact absurd he (Nat.ne_of_gt (rnd_lt h' hb' hl))

/-- A record appended changes no earlier record's round. -/
theorem rnd_append {rs : List (StepOut Loc)} {i : Nat} (r : StepOut Loc) (h : i ≤ rs.length) : rnd (rs ++ [r]) i = rnd rs i := by
  simp [rnd, List.take_append_of_le_length h]

/-- Past the last record, the round counts every barrier record. -/
theorem rnd_length (rs : List (StepOut Loc)) : rnd rs rs.length = (rs.filter StepOut.isBar).length := by
  simp [rnd]

/-- A list's records after a prefix: their rounds start at the prefix's barrier count. -/
theorem rnd_app (as bs : List (StepOut Loc)) (k : Nat) :
    rnd (as ++ bs) (as.length + k) = (as.filter StepOut.isBar).length + rnd bs k := by
  simp [rnd, List.take_append, List.take_of_length_le (show as.length ≤ as.length + k by omega)]

/-- Records after a prefix without barrier records are of round 0 through the prefix. -/
theorem rnd_free {as bs : List (StepOut Loc)} (h : ∀ r ∈ as, r.isBar = false) {k : Nat} (hk : k ≤ as.length) :
    rnd (as ++ bs) k = 0 := by
  have h2 := rnd_app as bs 0
  rw [List.filter_eq_nil_iff.2 (fun r hr => by simp [h r hr]), rnd_zero] at h2
  have := rnd_mono (as ++ bs) hk
  simp at h2; omega

/-- A list without barrier records has every record at round 0. -/
theorem rnd_nil {rs : List (StepOut Loc)} (h : ∀ r ∈ rs, r.isBar = false) (k : Nat) : rnd rs k = 0 := by
  simp only [rnd, List.length_eq_zero_iff]
  exact List.filter_eq_nil_iff.2 fun r hr => by simp [h r (List.mem_of_mem_take hr)]

end Phased

/-- A data record is no barrier record. -/
theorem StepOut.Data.isBar {c : Nat} {r : StepOut Loc} (h : r.Data c) : r.isBar = false := by
  rcases h with ⟨-, h | ⟨x, h, -⟩⟩ <;> simp [StepOut.isBar, h]

/-- Data records extend a phased run. -/
theorem Phased.app {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {m : Nat} {rs : List (StepOut Loc)} (h : Phased env c site m rs) :
    ∀ {ds : List (StepOut Loc)}, (∀ r ∈ ds, r.Data c) → Phased env c site m (rs ++ ds)
  | [], _ => by simpa using h
  | d :: ds, hds => by
    simpa using Phased.app (Phased.data h (hds d (by simp))) (ds := ds) fun r hr => hds r (by simp [hr])

/-- Data records are a phased run of round 0. -/
theorem Phased.of_data {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {rs : List (StepOut Loc)} (h : ∀ r ∈ rs, r.Data c) : Phased env c site 0 rs := by
  simpa using Phased.app (Phased.nil (env := env) (c := c) (site := site)) h

/-- A failed meeting's record is no barrier record. -/
theorem Phased.badRec_isBar (env : Env Reg Loc) (m c : Nat) (ins : Offers) : (badRec env m c ins).isBar = false := by
  simp [StepOut.isBar, badRec]

/-- **A phased run's records**: data records, and barrier records at their rounds, `M` of them. -/
theorem Phased.recs {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {M : Nat} {rs : List (StepOut Loc)}
    (hbar : ∀ m ins u0 w0 u w, (barRec env m (site m) ins u0 w0 u w).isBar = true) (h : Phased env c site M rs) :
    (rs.filter StepOut.isBar).length = M ∧ ∀ i r, rs[i]? = some r →
      r.Data c ∨ ∃ ins u0 w0 u w, r = barRec env (rnd rs i) (site (rnd rs i)) ins u0 w0 u w := by
  induction h with
  | nil => simp
  | @data m rs r _ hr ih =>
    refine ⟨by simp [List.filter_append, ih.1, hr.isBar], fun i r' hi => ?_⟩
    rcases Nat.lt_or_ge i rs.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      rw [rnd_append _ hl.le]
      exact ih.2 i r' hi
    · rw [List.getElem?_append_right hl] at hi
      cases hn : i - rs.length with
      | succ n => simp [hn] at hi
      | zero =>
        rw [hn] at hi
        simp at hi; subst hi; exact .inl hr
  | @bar m rs ins u0 w0 u w _ ih =>
    refine ⟨by simp [List.filter_append, ih.1, hbar], fun i r' hi => ?_⟩
    rcases Nat.lt_or_ge i rs.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      rw [rnd_append _ hl.le]
      exact ih.2 i r' hi
    · rw [List.getElem?_append_right hl] at hi
      cases hn : i - rs.length with
      | succ n => simp [hn] at hi
      | zero =>
        have hi' : i = rs.length := by omega
        rw [hn] at hi
        simp at hi; subst hi; subst hi'
        rw [rnd_append _ le_rfl, rnd_length, ih.1]
        exact .inr ⟨ins, u0, w0, u, w, rfl⟩

/-- **A phased run's record**, stopped anywhere: a data record, a barrier record at its round, or a failed meeting at
its round. -/
theorem PhasedUpTo.recs {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {rs : List (StepOut Loc)}
    (hbar : ∀ m ins u0 w0 u w, (barRec env m (site m) ins u0 w0 u w).isBar = true)
    (hph : PhasedUpTo env c site rs) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r) :
    r.Data c ∨ (∃ ins u0 w0 u w, r = barRec env (rnd rs i) (site (rnd rs i)) ins u0 w0 u w) ∨
      ∃ ins, r = badRec env (rnd rs i) (site (rnd rs i)) ins := by
  rcases hph with ⟨M, hM⟩ | ⟨m, rs0, ins, hM, rfl⟩
  · exact ((hM.recs hbar).2 i r hr).imp_right .inl
  · rcases Nat.lt_or_ge i rs0.length with hl | hl
    · rw [List.getElem?_append_left hl] at hr
      rw [Phased.rnd_append _ hl.le]
      exact ((hM.recs hbar).2 i r hr).imp_right .inl
    · rw [List.getElem?_append_right hl] at hr
      cases hn : i - rs0.length with
      | succ n => simp [hn] at hr
      | zero =>
        have hi' : i = rs0.length := by omega
        rw [hn] at hr; simp at hr; subst hr; subst hi'
        rw [Phased.rnd_append _ le_rfl, Phased.rnd_length, (hM.recs hbar).1]
        exact .inr (.inr ⟨ins, rfl⟩)

/-- Phased records start no unit. -/
theorem PhasedUpTo.unit {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {rs : List (StepOut Loc)}
    (hbar : ∀ m ins u0 w0 u w, (barRec env m (site m) ins u0 w0 u w).isBar = true)
    (hph : PhasedUpTo env c site rs) {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r) : r.unit = [] := by
  rcases hph.recs hbar hr with h | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact h.1
  · rfl
  · rfl

/-- **What a phased run holds at a position** (record `i`, stage `k`, index `j`): a data record's one event, an event of
a barrier record at its round, or a failed meeting at its round. -/
theorem PhasedUpTo.at_pos {env : Env Reg Loc} {c : Nat} {site : Nat → Nat} {rs : List (StepOut Loc)}
    (hbar : ∀ m ins u0 w0 u w, (barRec env m (site m) ins u0 w0 u w).isBar = true)
    (hph : PhasedUpTo env c site rs) {i k j : Nat} {r : StepOut Loc} {st : List (Ev Loc)} {x : Ev Loc}
    (hr : rs[i]? = some r) (hst : r.own[k]? = some st) (hx : st[j]? = some x) :
    (r.isBar = false ∧ k = 0 ∧ j = 0 ∧ x.Data c) ∨
    (∃ ins u0 w0 u w, r = barRec env (rnd rs i) (site (rnd rs i)) ins u0 w0 u w ∧
      ((k = 0 ∧ j = 0 ∧ x = .meet (env.meet full (rnd rs i)) { site := site (rnd rs i), arg := 0 } ins) ∨
       (k = 0 ∧ j = 1 ∧ x = .acc ⟨[env.meet full (rnd rs i)], .rmw .weak .rendezvousArrive none u0⟩) ∨
       (k = 1 ∧ j = 0 ∧
         x = .acc ⟨[env.meet full (rnd rs i)], .read .weak (.wait (.reached (env.peers full))) w0⟩) ∨
       (k = 2 ∧ j = 0 ∧
         x = .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
       (k = 3 ∧ j = 0 ∧ x = .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩))) ∨
    (∃ ins, r = badRec env (rnd rs i) (site (rnd rs i)) ins ∧ j = 0 ∧
      (k = 0 ∧ x = .meet (env.meet full (rnd rs i)) { site := site (rnd rs i), arg := 0 } ins ∨ k = 1 ∧ x = .fail)) := by
  rcases hph.recs hbar hr with hd | ⟨ins, u0, w0, u, w, rfl⟩ | ⟨ins, rfl⟩
  · have hb := hd.isBar
    obtain ⟨-, ho | ⟨y, hy, hyd⟩⟩ := hd
    · simp [ho] at hst
    · rw [hy] at hst
      rcases k with _ | k <;> simp at hst
      subst hst
      rcases j with _ | j <;> simp at hx
      subst hx
      exact .inl ⟨hb, rfl, rfl, hyd⟩
  · refine .inr (.inl ⟨ins, u0, w0, u, w, rfl, ?_⟩)
    rcases k with _ | _ | _ | _ | k <;> simp [barRec] at hst <;> subst hst <;>
      rcases j with _ | _ | j <;> simp at hx <;> subst hx
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
  · refine .inr (.inr ⟨ins, rfl, ?_⟩)
    rcases k with _ | _ | k <;> simp [badRec] at hst <;> subst hst <;> rcases j with _ | j <;> simp at hx <;> subst hx
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- A data event's bytes: bytes no CTA owns (global or parameter bytes), or its CTA's shared bytes. -/
theorem Ev.Data.fp {c : Nat} {x : Ev Loc} (h : x.Data c) {l : Loc} (hl : l ∈ x.fp) :
    l.ByteAt none ∨ ∃ nm b, l = .byte nm (some (c, none)) b := by
  cases x with
  | acc a => obtain ⟨fp, a⟩ := a; exact h.1 l hl
  | meet => simp [Ev.Data] at h
  | _ => simp [Ev.fp] at hl

/-- Each data access reaches variable or allocation bytes. -/
theorem Ev.Data.bytes {c : Nat} {x : Ev Loc} (h : x.Data c) : ∀ l ∈ x.fp, ∃ p, l.ByteAt p := by
  intro l hl
  rcases h.fp hl with hp | ⟨_, _, rfl⟩
  · exact ⟨none, hp⟩
  · exact ⟨_, rfl⟩


/-! ## Program order between a thread's events -/

namespace Phased

variable {Th Cta Clu L R E' : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E'}

/-- **Program order between two of a thread's ordinary events**, as `CausalPo`: `Prog.Executes.access_order`
for events of any shape, not only accesses, since a phased run's data event may be an `ld.global.nc` read (`.nc`),
which `access_order` (two `.acc` events) does not take. -/
theorem ord_order (hx : P.Executes rs G) {a b : E'} {t : Th} {i i' k k' : Nat} {x y : Ev L}
    (ha : G.ev a = .own t (t, i) k x) (hb : G.ev b = .own t (t, i') k' y) (hda : G.tcgen05 a = false)
    (hdb : G.tcgen05 b = false) (h : i < i' ∨ (i = i' ∧ k < k')) : G.CausalPo a b := by
  obtain ⟨-, -, -, -, hro, -⟩ := hx
  exact CausalPo.ordinary (Prog.po_own hro ha hb h) hda hdb

end Phased

/-! ## An execution of a launch's phased runs -/

section Launch

variable {ℓ : KLaunch} {d : KDecoded} {site : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- The round of an event: its record's (`rnd`); 0 for an initial value. -/
def round (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (e : E) : Nat :=
  match X.ev e with
  | .own t r _ _ => rnd (runs t) r.2
  | _ => 0

namespace Phased

/-- A launch thread's barrier records are barrier records (`StepOut.isBar`): their third stage is at a barrier word. -/
theorem launch_bar (c t m s : Nat) (ins : Offers) (u0 w0 u w : Val) :
    (barRec (ℓ.env d c t) m s ins u0 w0 u w).isBar = true := rfl

/-- **What an event is**: an initial value, or a thread's event (phased records start no unit). -/
theorem ev_cases (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) (e : E) :
    (∃ l, X.ev e = .init l (ℓ.init d l)) ∨ ∃ t r k x, X.ev e = .own t r k x := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases Prog.name_cases hn (fun t i r hr => (hph t).unit (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hr) e
    with ⟨l, -, h⟩ | ⟨t, i, k, j, x, -, -, h⟩
  · exact .inl ⟨l, h⟩
  · exact .inr ⟨t, _, k, x, h⟩

/-- **A thread's event, by its position** (`PhasedUpTo.at_pos` at the launch's words). -/
theorem own_shape {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {x : Ev Loc} (he : X.ev e = .own t r k x) :
    ∃ i j rr, r = (t, i) ∧ name e = .own t i k j ∧ (runs t)[i]? = some rr ∧
    ((rr.isBar = false ∧ k = 0 ∧ j = 0 ∧ x.Data t.1) ∨
    (∃ ins u0 w0 u w, rr = barRec (ℓ.env d t.1 t.2) (rnd (runs t) i) (site t (rnd (runs t) i)) ins u0 w0 u w ∧
      ((k = 0 ∧ j = 0 ∧ x = .meet (.meet t.1 (t.2 / 32) full (rnd (runs t) i))
          { site := site t (rnd (runs t) i), arg := 0 } ins) ∨
       (k = 0 ∧ j = 1 ∧ x = .acc ⟨[.meet t.1 (t.2 / 32) full (rnd (runs t) i)], .rmw .weak .rendezvousArrive none u0⟩) ∨
       (k = 1 ∧ j = 0 ∧ x = .acc ⟨[.meet t.1 (t.2 / 32) full (rnd (runs t) i)], .read .weak (.wait (.reached ((ℓ.env d t.1 t.2).peers full))) w0⟩) ∨
       (k = 2 ∧ j = 0 ∧ x = .acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩) ∨
       (k = 3 ∧ j = 0 ∧ x = .acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩))) ∨
    (∃ ins, rr = badRec (ℓ.env d t.1 t.2) (rnd (runs t) i) (site t (rnd (runs t) i)) ins ∧ j = 0 ∧
      (k = 0 ∧ x = .meet (.meet t.1 (t.2 / 32) full (rnd (runs t) i)) { site := site t (rnd (runs t) i), arg := 0 } ins ∨
       k = 1 ∧ x = .fail))) := by
  rcases Prog.name_cases hn (fun t i r hr => (hph t).unit (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hr) e
    with ⟨l, -, h⟩ | ⟨t', i, k', j, x', hnm, hx, h⟩
  · rw [he] at h; cases h
  · rw [he] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj h
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rr, hrr, st, hst, hx⟩ := hx
    exact ⟨i, j, rr, rfl, hnm, hrr,
      (hph _).at_pos (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hrr hst hx⟩

/-- Every thread event is ordinary (of no `tcgen05` instruction). -/
theorem own_dom {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {x : Ev Loc} (he : X.ev e = .own t r k x) :
    X.tcgen05 e = false := by
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · cases x <;> simp [Ev.Data] at hd
    all_goals first
      | (simp [Exec.tcgen05, he]; done)
      | (rename_i a
         obtain ⟨_, op⟩ := a
         rcases hd.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Exec.tcgen05, he])
  all_goals simp [Exec.tcgen05, he]

/-- Two of a thread's events at increasing positions are `CausalPo`-ordered. -/
theorem own_potc (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {a b : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {i i' k k' : Nat} {x y : Ev Loc} (ha : X.ev a = .own t (t, i) k x) (hb : X.ev b = .own t (t, i') k' y)
    (h : i < i' ∨ (i = i' ∧ k < k')) : X.CausalPo a b := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  exact ord_order hx ha hb (own_dom hn hph ha) (own_dom hn hph hb) h

/-- A thread's arrival adding one: its barrier record's arrival at its warp's instance. -/
theorem arrive_pos {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {l : Loc} {s : Strength (Rd × Wr)} {u : Val}
    (he : X.ev e = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩)) :
    ∃ i j rr, r = (t, i) ∧ name e = .own t i k j ∧ (runs t)[i]? = some rr ∧ rr.isBar = true ∧
      k = 0 ∧ j = 1 ∧ l = .meet t.1 (t.2 / 32) full (rnd (runs t) i) := by
  obtain ⟨i, j, rr, rfl, hnm, hrr, hsh⟩ := own_shape hn hph he
  refine ⟨i, j, rr, rfl, hnm, hrr, ?_⟩
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u', w, rfl, ⟨-, -, h⟩ | ⟨rfl, rfl, h⟩ | ⟨-, -, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨-, -, h⟩⟩ | ⟨ins, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩
  · simp [Ev.Data] at hd
  · cases h
  · simp at h; exact ⟨rfl, rfl, rfl, h.1⟩
  · simp at h
  · simp at h
  · simp at h
  · cases h
  · cases h

/-- **A thread arrives once at a warp instance's word**: its barrier records' rounds differ (`bar_unique`). -/
theorem arrive_unique (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {a a' : E}
    {l : Loc} {r r' : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k k' : Nat} {s s' : Strength (Rd × Wr)} {u u' : Val}
    (ha : X.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
    (ha' : X.ev a' = .own t r' k' (.acc ⟨[l], .rmw s' .rendezvousArrive none u'⟩)) : a = a' := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  obtain ⟨i, j, rr, rfl, hnm, hrr, hb, rfl, rfl, hl⟩ := arrive_pos hn hph ha
  obtain ⟨i', j', rr', rfl, hnm', hrr', hb', rfl, rfl, hl'⟩ := arrive_pos hn hph ha'
  apply hinj
  rw [hnm, hnm']
  rw [hl] at hl'
  simp at hl'
  obtain rfl := bar_unique hrr hrr' hb hb' hl'; rfl

/-- A thread's arrival at its CTA's barrier word: its barrier record's third stage. -/
theorem bar_pos {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {l : Loc} {s : Strength (Rd × Wr)} {q n w : Nat} {u : Val}
    (he : X.ev e = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n w) none u⟩)) :
    ∃ i rr, r = (t, i) ∧ name e = .own t i 2 0 ∧ (runs t)[i]? = some rr ∧ rr.isBar = true ∧ k = 2 ∧ l = .bar t.1 0 := by
  obtain ⟨i, j, rr, rfl, hnm, hrr, hsh⟩ := own_shape hn hph he
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u', w', rfl, ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨-, -, h⟩⟩ | ⟨ins, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩
  · simp [Ev.Data] at hd
  · cases h
  · simp at h
  · simp at h
  · simp at h; exact ⟨i, _, rfl, hnm, hrr, launch_bar _ _ _ _ _ _ _ _ _, rfl, h.1⟩
  · simp at h
  · cases h
  · cases h

end Phased

/-- **A launch's CTA weighs its barrier's count**: its threads' arrival weights sum to 32 for each warp
(`KLaunch.line_weight_sum`, a 1-D launch of as many threads, whose lanes and weights are these). -/
theorem weight_sum (c : Nat) : ∑ q : Fin ℓ.nthreads, weight (ℓ.env d c q) = 32 * ((ℓ.nthreads + 31) / 32) := by
  have hs := KLaunch.line_weight_sum (G := 1) (B := ℓ.nthreads) (D := 0) (args := []) (allocs := []) (d := d) c
  have hn : (KLaunch.line 1 ℓ.nthreads 0 [] []).nthreads = ℓ.nthreads := by simp [KLaunch.nthreads, KLaunch.line]
  rw [Fin.sum_univ_eq_sum_range (fun q => weight ((KLaunch.line 1 ℓ.nthreads 0 [] []).env d c q)), hn] at hs
  rw [Fin.sum_univ_eq_sum_range (fun q => weight (ℓ.env d c q)), ← hs]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weight, Env.peers_full, Env.lane, KLaunch.env, Front.threadEnv, KLaunch.line, KLaunch.nthreads, PTX.vol, Nat.mul_one]
  rfl

open Phased in
/-- **The rounds of an execution of phased runs** (`Exec.Rounds`): CTA `c`'s barrier word is `.bar c 0`, its count 32
for each of its warps, a thread's weight `weight`; an arrival's index and an access's round are its record's
(`round`). -/
theorem rounds (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) :
    X.Rounds (fun c => .bar c 0) (fun _ => 0) (fun _ => 32 * ((ℓ.nthreads + 31) / 32)) (fun t => weight (ℓ.env d t.1 t.2))
      (round runs X) (round runs X) := by
  classical
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -, hcta, -⟩ := hx'
  have hct : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, X.cta t = t.1 := fun t => by rw [hcta]; rfl
  refine ⟨fun t0 => ⟨?_, ?_, ?_, ?_, ?_, fun t _ => weight_pos _, ?_⟩, ?_, ?_⟩
  · rintro w ⟨l, v, hw⟩ hl
    have : Loc.bar (X.cta t0) 0 = l := by simpa [Exec.In, Exec.fp, hw] using hl
    subst this
    simp [Exec.wv, hw, hx.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    rcases ev_cases hx hph e with ⟨l, h⟩ | ⟨t, r, k, x, he⟩
    · exact absurd ⟨_, _, h⟩ hi
    obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
    have hl' : Loc.bar (X.cta t0) 0 ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hl
    rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rcases hd.fp hl' with h | ⟨_, _, h⟩
      · simp at h
      · cases h
    all_goals simp [Ev.fp] at hl'
    · exact ⟨t, by rw [hct, hl'], .inl ⟨_, _, _, by rw [hl']; exact he⟩⟩
    · exact ⟨t, by rw [hct, hl'], .inr ⟨_, _, _, _, by rw [hl']; exact he⟩⟩
  · refine ⟨∑ t, (runs t).length + 1, fun t a ⟨r, k, u, ha⟩ => ?_⟩
    obtain ⟨i, rr, rfl, -, -, -, -, -⟩ := bar_pos hn hph ha
    have h1 : round runs X a = rnd (runs t) i := by simp [round, ha]
    have h2 : rnd (runs t) i ≤ (runs t).length :=
      (List.length_filter_le _ _).trans (by simp)
    have h3 := Finset.single_le_sum (f := fun t => (runs t).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  · rintro t a a' ⟨r, k, u, ha⟩ ⟨r', k', u', ha'⟩ hι
    obtain ⟨i, rr, rfl, hnm, hrr, hb, -, -⟩ := bar_pos hn hph ha
    obtain ⟨i', rr', rfl, hnm', hrr', hb', -, -⟩ := bar_pos hn hph ha'
    simp only [round, ha, ha'] at hι
    obtain rfl := bar_unique hrr hrr' hb hb' hι
    exact hinj (hnm.trans hnm'.symm)
  · rintro t a ⟨r, k, u, ha⟩ hpos
    obtain ⟨i, rr, rfl, -, hrr, hb, rfl, hl⟩ := bar_pos hn hph ha
    have hc : X.cta t0 = X.cta t := by rw [hct t]; simpa using hl
    have h1 : round runs X a = rnd (runs t) i := by simp [round, ha]
    rw [h1] at hpos ⊢
    obtain ⟨j, hj, rr', hrr', hb', hm⟩ := bar_of_lt (Nat.sub_lt hpos Nat.one_pos)
    rcases (hph t).recs (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hrr' with hd | ⟨ins, u0, w0, u', w', rfl⟩ |
      ⟨ins, rfl⟩
    · rw [hd.isBar] at hb'; cases hb'
    · have m2 : ownAt runs t j 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u'⟩) := by
        simp [ownAt, hrr', barRec, KLaunch.env, Front.threadEnv]
      have m3 : ownAt runs t j 3 0 = some (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u'.phase)) w'⟩) := by
        simp [ownAt, hrr', barRec, KLaunch.env, Front.threadEnv]
      obtain ⟨a', ea'⟩ := hx.own_event m2
      obtain ⟨b, eb⟩ := hx.own_event m3
      refine ⟨a', b, ⟨_, _, _, by rw [hc, hct]; exact ea'⟩, by simp only [round, ea']; omega,
        ⟨_, _, _, by rw [hc, hct]; simp only [Exec.rv, ea', Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none]; exact eb⟩,
        (own_potc hx hph ea' eb (.inr ⟨rfl, by omega⟩)).1, (own_potc hx hph eb ha (.inl hj)).1⟩
    · rw [badRec_isBar] at hb'; cases hb'
  · rw [hct, ← weight_sum (d := d) t0.1]
    have mem t := @Finset.mem_filter _ (X.cta · = (t0.1 : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (t0.1, q)) (fun t _ => Finset.mem_univ _)
      (fun q _ => (mem _).2 ⟨Finset.mem_univ _, by rw [hct]⟩) (fun t ht => ?_) (fun q _ => rfl)
      (fun t ht => ?_)
    · rw [mem, hct] at ht; exact Prod.ext (Fin.ext ht.2.symm) rfl
    · rw [mem, hct] at ht; rw [ht.2]
  · rintro x t r k y a hxe hmx hox ⟨ra, ka, ua, hae⟩ hι
    obtain ⟨i, j, rr, rfl, -, hrr, hsh⟩ := own_shape hn hph hxe
    have hρ : round runs X x = rnd (runs t) i := by simp [round, hxe]
    rw [hct] at hae
    obtain ⟨i', rr', rfl, -, hrr', hb', rfl, -⟩ := bar_pos hn hph hae
    have hl : rnd (runs t) i' = rnd (runs t) i := by simpa [round, hae, hxe] using hι
    rcases hsh with ⟨hbx, rfl, -, hd⟩ | ⟨ins, u0, w0, u, w, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine own_potc hx hph hxe hae (.inl ?_)
      rcases Nat.lt_trichotomy i i' with h | rfl | h
      · exact h
      · rw [hrr] at hrr'; cases hrr'; rw [hbx] at hb'; cases hb'
      · exact absurd hl (Nat.ne_of_lt (rnd_lt hrr' hb' h))
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hxe] at hmx
    · obtain rfl := bar_unique hrr hrr' (launch_bar _ _ _ _ _ _ _ _ _) hb' hl.symm
      exact own_potc hx hph hxe hae (.inr ⟨rfl, by omega⟩)
    · obtain rfl := bar_unique hrr hrr' (launch_bar _ _ _ _ _ _ _ _ _) hb' hl.symm
      exact own_potc hx hph hxe hae (.inr ⟨rfl, by omega⟩)
    · exact absurd (by simp [Exec.In, Exec.fp, hxe, Ev.fp, hct]) (hox t)
    · exact absurd (by simp [Exec.In, Exec.fp, hxe, Ev.fp, hct]) (hox t)
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hxe] at hmx
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hxe] at hmx
  · rintro y t r k z m hye hmy hoy hm
    obtain ⟨i, j, rr, rfl, -, -, -⟩ := own_shape hn hph hye
    have hρ : round runs X y = rnd (runs t) i := by simp [round, hye]
    rw [hρ] at hm
    obtain ⟨j', hj', rr', hrr', hb', rfl⟩ := bar_of_lt hm
    rcases (hph t).recs (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hrr' with hd | ⟨ins, u0, w0, u, w, rfl⟩ |
      ⟨ins, rfl⟩
    · rw [hd.isBar] at hb'; cases hb'
    · have m2 : ownAt runs t j' 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩) := by
        simp [ownAt, hrr', barRec, KLaunch.env, Front.threadEnv]
      have m3 : ownAt runs t j' 3 0 = some (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
        simp [ownAt, hrr', barRec, KLaunch.env, Front.threadEnv]
      obtain ⟨a, ea⟩ := hx.own_event m2
      obtain ⟨b, eb⟩ := hx.own_event m3
      refine ⟨a, b, ⟨_, _, _, by rw [hct]; exact ea⟩, by simp [round, ea],
        ⟨_, _, _, by rw [hct]; simp only [Exec.rv, ea, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none]; exact eb⟩, own_potc hx hph eb hye (.inl hj')⟩
    · rw [badRec_isBar] at hb'; cases hb'

namespace Phased

/-- A thread's blocking event: its barrier record's wait at its warp's instance, or at its CTA's barrier word. -/
theorem wait_pos (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {b : E} (hb : X.blocks b) :
    ∃ t i ins u0 w0 u w,
      (runs t)[i]? = some (barRec (ℓ.env d t.1 t.2) (rnd (runs t) i) (site t (rnd (runs t) i)) ins u0 w0 u w) ∧
      (X.ev b = .own t (t, i) 1 (.acc ⟨[.meet t.1 (t.2 / 32) full (rnd (runs t) i)], .read .weak (.wait (.reached ((ℓ.env d t.1 t.2).peers full))) w0⟩) ∨
        X.ev b = .own t (t, i) 3 (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  rcases ev_cases hx hph b with ⟨l, h⟩ | ⟨t, r, k, x, he⟩
  · simp [Exec.blocks, h, Exec.acc?] at hb
  obtain ⟨i, j, rr, rfl, -, hrr, hsh⟩ := own_shape hn hph he
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, rfl, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨rfl, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · cases x with
    | acc a => obtain ⟨fp, a⟩ := a; obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩⟩ := hd <;> simp [Exec.blocks, he, Op.blocks, Exec.acc?] at hb
    | _ => simp [Exec.blocks, he, Exec.acc?] at hb
  all_goals try (simp [Exec.blocks, he, Op.blocks, Exec.acc?] at hb; done)
  · exact ⟨t, i, ins, u0, w0, u, w, hrr, .inl he⟩
  · exact ⟨t, i, ins, u0, w0, u, w, hrr, .inr he⟩

/-- **A thread of phased runs, stopped anywhere, arrives** at its warp's instance and at its CTA's barrier word, for
each of its barriers, the latter with that barrier's index. -/
theorem arrives_all (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) {m : Nat}
    (hm : m < ((runs t).filter StepOut.isBar).length) :
    (∃ a r k u, X.ev a = .own t r k (.acc ⟨[.meet t.1 (t.2 / 32) full m], .rmw .weak .rendezvousArrive none u⟩)) ∧
    ∃ a r k u, X.ev a = .own t r k (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩) ∧ round runs X a = m := by
  have hb := fun m ins u0 w0 u w => launch_bar (ℓ := ℓ) (d := d) t.1 t.2 m (site t m) ins u0 w0 u w
  rw [← rnd_length] at hm
  obtain ⟨j, -, rr, hrr, hbar, rfl⟩ := bar_of_lt hm
  rcases (hph t).recs hb hrr with hd | ⟨ins, u0, w0, u, w, rfl⟩ | ⟨ins, rfl⟩
  · rw [hd.isBar] at hbar; cases hbar
  · have h1 : ownAt runs t j 0 1 = some (.acc ⟨[.meet t.1 (t.2 / 32) full (rnd (runs t) j)], .rmw .weak .rendezvousArrive none u0⟩) := by simp [ownAt, hrr, barRec, KLaunch.env, Front.threadEnv]
    have h2 : ownAt runs t j 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩) := by
      simp [ownAt, hrr, barRec, KLaunch.env, Front.threadEnv]
    obtain ⟨a1, e1⟩ := hx.own_event h1
    obtain ⟨a2, e2⟩ := hx.own_event h2
    exact ⟨⟨a1, _, _, _, e1⟩, ⟨a2, _, _, _, e2, by simp [round, e2]⟩⟩
  · rw [Phased.badRec_isBar] at hbar; cases hbar

/-- A warp's participants: the lanes of its warp the launch holds, at most 32, for any launch shape
(`KLaunch.line_peers` is the 1-D launches' case, its proof). -/
theorem peers_eq (c t : Nat) : (ℓ.env d c t).peers full = min 32 (ℓ.nthreads - t / 32 * 32) := by
  simp only [Env.peers_full, KLaunch.env_lanes]
  have hf : ((List.range 32).filter fun k => decide (t / 32 * 32 + k < ℓ.nthreads)) =
      (List.range 32).filter fun k => decide (k < ℓ.nthreads - t / 32 * 32) := by
    apply List.filter_congr; intro k _; simp only [decide_eq_decide]; omega
  rw [hf]
  generalize ℓ.nthreads - t / 32 * 32 = n
  rcases Nat.lt_or_ge n 32 with h | h
  · interval_cases n <;> decide
  · rw [List.filter_eq_self.2 (fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega)),
      Nat.min_eq_left h]
    decide

/-- Every location has its initial value. -/
theorem init_exists (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) (l : Loc) :
    ∃ w, X.ev w = .init l (ℓ.init d l) := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  obtain ⟨e, he⟩ := hcov (.init l) (by simp [Prog.evAt])
  rcases Prog.name_cases hn (fun t i r hr => (hph t).unit (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hr) e
    with ⟨l', hl, h⟩ | ⟨t, i, k, j, x, hl, -, -⟩
  · rw [he] at hl; cases hl; exact ⟨e, h⟩
  · rw [he] at hl; cases hl

open Classical in
/-- **A word's arrivals number at least its participants** that arrive (`arrivals`), one per participant. -/
theorem arrivals_ge {E' Th : Type} [Fintype Th] (P : Th → E' → Prop) (huniq : ∀ t e e', P t e → P t e' → e = e')
    (hdet : ∀ t t' e, P t e → P t' e → t = t') (S : Finset Th) (hS : ∀ t ∈ S, ∃ e, P t e) :
    ∃ A : Finset E', (∀ a, a ∈ A ↔ ∃ t, P t a) ∧ S.card ≤ A.card := by
  obtain ⟨A, hA, -⟩ := arrivals P huniq
  refine ⟨A, hA, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simp
  obtain ⟨e0, -⟩ := hS t0 ht0
  have hf : ∀ t ∈ S, P t (if h : ∃ e, P t e then Classical.choose h else e0) := fun t ht => by
    split
    · exact Classical.choose_spec ‹_›
    · exact absurd (hS t ht) ‹_›
  refine Finset.card_le_card_of_injOn (fun t => if h : ∃ e, P t e then Classical.choose h else e0)
    (fun t ht => (hA _).2 ⟨t, hf t ht⟩) (fun t ht t' ht' h => ?_)
  have h' : (if h : ∃ e, P t e then Classical.choose h else e0) =
      (if h : ∃ e, P t' e then Classical.choose h else e0) := h
  have h1 := hf t ht
  rw [h'] at h1
  exact hdet t t' _ h1 (hf t' ht')

/-- A thread's access is named by its position: index 1 for a barrier record's first-stage arrival, else 0. -/
theorem mem_pos {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {x : Ev Loc} (he : X.ev e = .own t r k x) (hm : X.IsMemOp e) :
    ∃ i rr, r = (t, i) ∧ (runs t)[i]? = some rr ∧ name e = .own t i k (if rr.isBar = true ∧ k = 0 then 1 else 0) := by
  obtain ⟨i, j, rr, rfl, hnm, hrr, hsh⟩ := own_shape hn hph he
  refine ⟨i, rr, rfl, hrr, ?_⟩
  rw [hnm]
  rcases hsh with ⟨hb, rfl, rfl, -⟩ | ⟨ins, u0, w0, u, w, rfl, ⟨-, -, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp [hb]
  all_goals first
    | (simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm; done)
    | simp [launch_bar]

/-- A thread's access off the barrier words: a data access, or its warp instance's arrival or wait. -/
theorem mem_off {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name))
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {e : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {r : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat} {k : Nat} {x : Ev Loc} (he : X.ev e = .own t r k x) (hm : X.IsMemOp e)
    (hct : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, X.cta t = t.1) (ho : X.OffWords (fun c => .bar c 0) e) :
    ∃ i, r = (t, i) ∧ ((k = 0 ∧ x.Data t.1) ∨
      ∃ l a, x = .acc ⟨[l], a⟩ ∧ a.obj = true ∧ ∃ c w μ m, l = .meet c w μ m) := by
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
  refine ⟨i, rfl, ?_⟩
  rcases hsh with ⟨-, rfl, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact .inl ⟨rfl, hd⟩
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
  · exact .inr ⟨_, _, rfl, rfl, _, _, _, _, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, _, _, _, _, rfl⟩
  · exact absurd (by simp [Exec.In, Exec.fp, he, Ev.fp, hct]) (ho t)
  · exact absurd (by simp [Exec.In, Exec.fp, he, Ev.fp, hct]) (ho t)
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm

end Phased

open Phased in
/-- **No race** in an admitted execution of phased runs where two threads' data accesses of one byte, one a write,
are atomic with each other or of one CTA and two rounds, and no write touches an `ld.global.nc` read's byte
(`Rounds.no_race`). -/
theorem no_race (h : X.Admitted) (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th))
    (hnc : ∀ {i w : E} {t r k fp v}, X.ev i = .own t r k (.acc ⟨fp, .nc v⟩) → X.Writes w → ¬X.IsInit w → ¬X.Overlap w i)
    (hrule : ∀ a b t t' i i' x y, X.ev a = .own t (t, i) 0 x → X.ev b = .own t' (t', i') 0 y → t ≠ t' →
      x.Data t.1 → y.Data t'.1 → X.Overlap a b → (X.Writes a ∨ X.Writes b) →
      X.AtomicWith a b ∨ ((t.1 : Nat) = t'.1 ∧ rnd (runs t) i ≠ rnd (runs t') i')) : ¬X.Race := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -, hcta, -⟩ := hx'
  have hct : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, X.cta t = t.1 := fun t => by rw [hcta]; rfl
  refine Rounds.no_race h (rounds hx hph) (fun e _ hi => ?_) hnc (fun a b t r r' k k' y y' ha hb hma hmb hne pa pb => ?_)
    (fun a b t t' r r' k k' y y' ha hb htt hma hmb hov hwr hoa hob => ?_)
  · rcases ev_cases hx hph e with ⟨l, h'⟩ | ⟨t, r, k, y, he⟩
    · exact absurd ⟨_, _, h'⟩ hi
    · exact ⟨t, r, k, y, he⟩
  · -- a thread's own accesses: program order, or one event
    obtain ⟨i, rr, rfl, hrr, hnm⟩ := mem_pos hn hph ha hma
    obtain ⟨i', rr', rfl, hrr', hnm'⟩ := mem_pos hn hph hb hmb
    have hc : ∀ {a b : E} {i i' k k' x y}, X.ev a = .own t (t, i) k x → X.ev b = .own t (t, i') k' y →
        X.proxy a = .generic → X.proxy b = .generic → (i < i' ∨ (i = i' ∧ k < k')) → X.Cause a b := fun ha hb pa pb hlt =>
      h.causalPo_cause (own_potc hx hph ha hb hlt) pa pb
    rcases Nat.lt_trichotomy i i' with hl | rfl | hl
    · exact .inl (hc ha hb pa pb (.inl hl))
    · rcases Nat.lt_trichotomy k k' with hk | rfl | hk
      · exact .inl (hc ha hb pa pb (.inr ⟨rfl, hk⟩))
      · rw [hrr] at hrr'; cases hrr'
        exact absurd (hinj (hnm.trans hnm'.symm)) hne
      · exact .inr (hc hb ha pb pa (.inr ⟨rfl, hk⟩))
    · exact .inr (hc hb ha pb pa (.inl hl))
  · -- two threads' accesses: two data accesses, or two arrivals or waits at a warp instance's word
    obtain ⟨i, rfl, hda | ⟨l, x, rfl, hxo, c, w, _, m, rfl⟩⟩ := mem_off hn hph ha hma hct hoa <;>
      obtain ⟨i', rfl, hdb | ⟨l', x', rfl, hxo', c', w', _, m', rfl⟩⟩ := mem_off hn hph hb hmb hct hob
    · obtain ⟨rfl, hda⟩ := hda
      obtain ⟨rfl, hdb⟩ := hdb
      refine (hrule a b t t' i i' y y' ha hb htt hda hdb hov hwr).imp_right fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
      · rw [hct, hct]; exact h1
      · simpa [round, ha, hb] using h2
    · obtain ⟨l0, h1, h2⟩ := hov
      simp only [Exec.In, Exec.fp, hb, Ev.fp, List.mem_singleton] at h2
      subst h2
      simp only [Exec.In, Exec.fp, ha] at h1
      obtain ⟨p, hp⟩ := hda.2.bytes _ h1
      simp at hp
    · obtain ⟨l0, h1, h2⟩ := hov
      simp only [Exec.In, Exec.fp, ha, Ev.fp, List.mem_singleton] at h1
      subst h1
      simp only [Exec.In, Exec.fp, hb] at h2
      obtain ⟨p, hp⟩ := hdb.2.bytes _ h2
      simp at hp
    · obtain ⟨l0, h1, h2⟩ := hov
      simp only [Exec.In, Exec.fp, ha, hb, Ev.fp, List.mem_singleton] at h1 h2
      rw [h1] at h2
      rw [← h2] at hb
      exact .inl (AtomicWith.of_obj ha hb hxo hxo')

namespace Phased

/-- **What touches a warp instance's word**: its initial value, a warp's meeting, or an object access of it alone,
whose writes are arrivals. -/
theorem word_ev (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {l : Loc}
    (hl : ∃ c w μ m, l = .meet c w μ m) {e : E} (he : X.In e l) :
    (∃ v, X.ev e = .init l v) ∨ (∃ t r k o ins, X.ev e = .own t r k (.meet l o ins)) ∨
      ∃ t r k a, X.ev e = .own t r k (.acc ⟨[l], a⟩) ∧ a.obj = true ∧
        (a.writes = true → ∃ s u, a = .rmw s .rendezvousArrive none u) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  rcases ev_cases hx hph e with ⟨l', h⟩ | ⟨t, r, k, x, h⟩
  · simp only [Exec.In, Exec.fp, h, List.mem_singleton] at he
    subst he; exact .inl ⟨_, h⟩
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph h
  have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using he
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨c, w, _, m, rfl⟩ := hl
    rcases hd.fp hl' with h | ⟨_, _, h⟩
    · simp at h
    · cases h
  all_goals simp only [Ev.fp, List.mem_singleton, List.not_mem_nil] at hl' <;> subst hl'
  all_goals try (obtain ⟨c, w, _, m, h'⟩ := hl; cases h'; done)
  · exact .inr (.inl ⟨_, _, _, _, _, h⟩)
  · exact .inr (.inr ⟨_, _, _, _, h, rfl, fun _ => ⟨_, _, rfl⟩⟩)
  · exact .inr (.inr ⟨_, _, _, _, h, rfl, by simp [Op.writes]⟩)
  · exact .inr (.inl ⟨_, _, _, _, _, h⟩)

/-- **A warp instance's word is counted** (`Exec.Counted`): its initial value counts no arrival, and every other event
at it is a lane's meeting, arrival or wait there. -/
theorem counted (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {l : Loc}
    (hl : ∃ c w μ m, l = .meet c w μ m) : X.Counted l := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨c, w, μ, m, rfl⟩ := hl
  refine ⟨?_, fun e hel hi => ?_⟩
  · rintro w' ⟨l', v, hw⟩ hwl
    simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
    subst hwl
    simp [Exec.wv, hw, hx.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  rcases ev_cases hx hph e with ⟨l', h⟩ | ⟨t, r, k, x, he⟩
  · exact absurd ⟨_, _, h⟩ hi
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
  have hl' : Loc.meet c w μ m ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hel
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w', -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · rcases hd.fp hl' with h | ⟨_, _, h⟩
    · simp at h
    · cases h
  all_goals simp only [Ev.fp, List.mem_singleton] at hl'
  all_goals cases hl'
  all_goals first
    | exact .inl ⟨_, _, _, _, _, he⟩
    | exact .inr (.inl ⟨_, _, _, _, _, he⟩)
    | exact .inr (.inr ⟨_, _, _, _, _, _, he⟩)

/-- A word's reads return an arrival count (`Exec.Counted.rv_arrived`). -/
theorem word_rv (h : X.Admitted) (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {l : Loc}
    (hl : ∃ c w μ m, l = .meet c w μ m) {b : E} (hb : X.Reads b) (hbi : ¬X.IsInit b) (hbl : X.In b l) :
    ∃ k, X.rv b = .arrived k := by
  classical
  obtain ⟨A, hA, -⟩ := arrivals (fun t a => ∃ r k s u, X.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
    fun _ _ _ ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩ => arrive_unique hx hph h h'
  exact (counted hx hph hl).rv_arrived h hA hb hbl

/-- A write of a byte writes a number or leftover contents, never an object's state. -/
theorem byte_wv (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {w : E} {l : Loc} {p : Option (Nat × Option Nat)}
    (hb : l.ByteAt p) (hw : X.Writes w) (hl : X.In w l) : (X.wv w).obj = false := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  rcases ev_cases hx hph w with ⟨l', h⟩ | ⟨t, r, k, x, he⟩
  · simp only [Exec.In, Exec.fp, h, List.mem_singleton] at hl
    subst hl
    simp [Exec.wv, h, KLaunch.init_byte_obj ℓ d hb, Exec.acc?]
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
  have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hl
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · cases x with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩⟩ := hd
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
      · simp [Exec.wv, he, Val.obj, Exec.acc?]
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
    | _ => simp [Exec.Writes, Exec.acc?, he] at hw
  all_goals simp only [Ev.fp, List.mem_singleton, List.not_mem_nil] at hl' <;> subst hl' <;> simp at hb

/-- A thread's write of a byte writes a number: a data event's store. -/
theorem byte_num (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {w : E} {nm : String} {sh : Option (Nat × Option Nat)}
    {b : Nat} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w (.byte nm sh b)) : ∃ n, X.wv w = .num n := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  rcases ev_cases hx hph w with ⟨l, h⟩ | ⟨t, r, k, x, he⟩
  · exact absurd ⟨_, _, h⟩ hi
  obtain ⟨i, j, rr, rfl, -, -, hsh⟩ := own_shape hn hph he
  have hl' : Loc.byte nm sh b ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hl
  rcases hsh with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w', -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · cases x with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, m, rfl⟩ | ⟨v, rfl⟩⟩ := hd
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
      · exact ⟨m, by simp [Exec.wv, he, Exec.acc?]⟩
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
    | _ => simp [Exec.Writes, Exec.acc?, he] at hw
  all_goals simp [Ev.fp] at hl'

/-- A read of bytes returns a number (`Exec.Returns`: its sources write no object's state, `byte_wv`). -/
theorem read_num (h : X.Admitted) (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {r : E} (hr : X.Reads r)
    (hb : ∀ l ∈ X.fp r, ∃ p, l.ByteAt p) : ∃ n, X.rv r = .num n := by
  refine (h.wf.rv_wf r hr).number fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
  obtain ⟨p, hp⟩ := hb l hrl
  exact byte_wv hx hph hp hw hwl

end Phased

open Phased in
/-- **The other faults phased runs never have**, in an admitted execution: no access outside its CTA's lifetime (a
thread's shared bytes are its CTA's), no phase window (no mbarrier), no invalid access (`Exec.Invalid`: a byte holds
a number, a word a count; no `.local` byte, `Ev.Data`), no Tensor Memory held. -/
theorem quiet (h : X.Admitted) (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) :
    ¬X.OutsideLifetime ∧ ¬X.UnwaitedPhase ∧ ¬X.Invalid ∧ ¬X.Leak := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -, -, -, hsp, hhome, -⟩ := hx'
  -- a data event's bytes are bytes; a word's reads return a count
  have hct : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, X.cta t = t.1 := fun t => by
    obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; rfl
  have hwr : ∀ {b : E} {t r k} {l : Loc} {a : Op Empty .thread}, X.ev b = .own t r k (.acc ⟨[l], a⟩) →
      (∃ c w μ m, l = .meet c w μ m) → X.Reads b → ∃ n, X.rv b = .arrived n :=
    fun {b t r k l a} he hl hr => word_rv h hx hph (l := l) hl hr
      (not_init_own he) (by simp [Exec.In, Exec.fp, he, Ev.fp])
  have hbr : ∀ {b : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {r k} {a : Op Empty .thread}, X.ev b = .own t r k (.acc ⟨[.bar t.1 0], a⟩) →
      X.Reads b → ∃ s : BarState, X.rv b = .bar s ∧ (s.arrived = 0 ∨ s.form = (0, none)) :=
    fun {b t r k a} he hr => by
      have hw := (rounds hx hph).word t
      rw [hct] at hw
      exact hw.rv_bar h hr (by simp [Exec.In, Exec.fp, he, Ev.fp])
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- no access outside its CTA's lifetime: a thread's shared bytes are its CTA's
    rintro ⟨y, l, hr, -⟩
    have remote := hr.resolve_right fun ⟨_, _, _, hu, _⟩ => by
      rcases ev_cases hx hph y with ⟨l', h'⟩ | ⟨t, r, k, x, h'⟩ <;> simp [Exec.issueOf, h'] at hu
    have hi := remote.not_init
    obtain ⟨-, hyl, hsh, hor⟩ := remote
    rcases ev_cases hx hph y with ⟨l', h'⟩ | ⟨t, r, k, x, he⟩
    · exact hi ⟨_, _, h'⟩
    obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
    have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hyl
    have hor' : (t.1 : Nat) ≠ X.home l := by
      simpa [Exec.originCta, he, hx.own_cta he, KLaunch.prog] using hor
    rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rcases hd.fp hl' with hp | ⟨_, _, rfl⟩
      · rcases d.V.spaceOf_gridByte hp with h | h <;> simp [hsp, KLaunch.prog, h] at hsh
      · simp [hhome, KLaunch.prog, Loc.home] at hor'
    all_goals simp only [Ev.fp, List.mem_singleton, List.not_mem_nil] at hl' <;> subst hl' <;> simp [hsp, KLaunch.prog, Vars.spaceOf] at hsh
  · -- no phase window: no update is an mbarrier's
    rintro ⟨e, hu, -⟩
    rcases ev_cases hx hph e with ⟨l, h'⟩ | ⟨t, r, k, x, he⟩
    · simp [Exec.mbUpdate, Exec.upd?, h', Exec.acc?] at hu
    obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
    rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u', w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · cases x with
      | acc a => obtain ⟨fp, a⟩ := a; obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩⟩ := hd <;> simp [Exec.mbUpdate, Exec.upd?, he, Exec.acc?] at hu
      | _ => simp [Exec.mbUpdate, Exec.upd?, he, Exec.acc?] at hu
    all_goals simp [Exec.mbUpdate, Exec.upd?, he, Exec.acc?] at hu
  · -- no invalid access
    rintro (⟨e, a, hact, hdef⟩ | ⟨w, w', hco, -, hobj, hrw'⟩ | ⟨w, l, hst, hwl, hpl⟩)
    · rcases ev_cases hx hph e with ⟨l, h'⟩ | ⟨t, r, k, x, he⟩
      · simp [Exec.acc?, h'] at hact
      obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
      rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases x with
        | acc a' =>
          obtain ⟨fp, a'⟩ := a'
          simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq, Op.mapR] at hact
          subst hact
          have hfp := hd.bytes
          obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩⟩ := hd
          · obtain ⟨n, hn'⟩ := read_num h hx hph (r := e) (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
              (by simpa [Exec.fp, he, Ev.fp] using hfp)
            simp [Exec.rv, he, Op.rv?, Exec.acc?] at hn'; subst hn'; simp [Op.defined, Val.obj] at hdef
          · simp [Op.defined] at hdef
          · obtain ⟨n, hn'⟩ := read_num h hx hph (r := e) (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
              (by simpa [Exec.fp, he, Ev.fp] using hfp)
            simp [Exec.rv, he, Op.rv?, Exec.acc?] at hn'; subst hn'; simp [Op.defined, Val.obj] at hdef
        | _ => simp [Exec.acc?, he] at hact
      all_goals simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq, Op.mapR] at hact
      all_goals try (cases hact; done)
      all_goals subst hact
      all_goals first
        | (obtain ⟨n, hn'⟩ := hwr he ⟨_, _, _, _, rfl⟩ (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
           simp [Exec.rv, he, Op.rv?, Exec.acc?] at hn'; subst hn'; simp [Op.defined, Upd.eval, Cond.eval] at hdef)
        | (obtain ⟨s, hs, hc⟩ := hbr he (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
           simp [Exec.rv, he, Op.rv?, Exec.acc?] at hs; subst hs
           rcases hc with hc | hc <;> simp [Op.defined, Upd.eval, Cond.eval, BarState.arrive, hc] at hdef)
    · obtain ⟨hw, hw', l, hwl, hwl'⟩ := h.wf.co_wf w w' hco
      rcases ev_cases hx hph w' with ⟨l', h'⟩ | ⟨t, r, k, x, he⟩
      · exact h.co_cycle hco (h.wf.co_init w' w ⟨_, _, h'⟩ hw ⟨l, hwl', hwl⟩
          (fun e => by subst e; exact h.wf.co_irrefl _ hco))
      obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
      have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hwl'
      rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w1, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · obtain ⟨p, hp⟩ := hd.bytes l hl'
        simp [byte_wv hx hph hp hw hwl] at hobj
      all_goals first
        | (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw'; done)
        | simp [Exec.Reads, Exec.acc?, he, Op.reads] at hrw'
    · -- no `.local` byte: a data event's bytes are global, a parameter's or its CTA's shared ones
      rcases ev_cases hx hph w with ⟨l', h'⟩ | ⟨t, r, k, x, he⟩
      · simp [Exec.strong, Exec.scope?, h', Exec.acc?] at hst
      obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
      have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hwl
      rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w1, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · rcases hd.fp hl' with hp | ⟨_, _, rfl⟩
        · rcases d.V.spaceOf_gridByte hp with h | h <;> simp [hsp, KLaunch.prog, h] at hpl
        · simp [hsp, KLaunch.prog, Vars.spaceOf] at hpl
      all_goals simp only [Ev.fp, List.mem_singleton, List.not_mem_nil] at hl' <;> subst hl' <;> simp [hsp, KLaunch.prog, Vars.spaceOf] at hpl
  · -- no Tensor Memory held: no write writes an allocator's state but an initial value, all free
    rintro ⟨w, hwv, -⟩
    have hw := Exec.writes_of_owed hwv
    rcases ev_cases hx hph w with ⟨l, h'⟩ | ⟨t, r, k, x, he⟩
    · simp only [Exec.wv, h', Exec.acc?, Op.mapR] at hwv
      exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans hwv)
    obtain ⟨i, j, rr, rfl, -, -, hs⟩ := own_shape hn hph he
    rcases hs with ⟨-, -, -, hd⟩ | ⟨ins, u0, w0, u, w1, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩⟩ | ⟨ins, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · cases x with
      | acc a =>
        obtain ⟨fp, a⟩ := a
        obtain ⟨-, ⟨s, v, rfl⟩ | ⟨s, n, rfl⟩ | ⟨v, rfl⟩⟩ := hd
        · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
        · simp [Exec.wv, he, Exec.acc?, Val.owed] at hwv
        · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
      | _ => simp [Exec.Writes, Exec.acc?, he] at hw
    all_goals try (simp [Exec.wv, he, Exec.acc?, Val.owed] at hwv; done)
    all_goals first
      | (obtain ⟨n, hn'⟩ := hwr he ⟨_, _, _, _, rfl⟩ (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
         simp [Exec.rv, he, Op.rv?, Exec.acc?] at hn'; subst hn'; simp [Exec.wv, he, Upd.eval, Exec.acc?, Val.owed] at hwv)
      | (obtain ⟨s, hs, hc⟩ := hbr he (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
         simp [Exec.rv, he, Op.rv?, Exec.acc?] at hs; subst hs
         rcases hc with hc | hc <;> simp [Exec.wv, he, Upd.eval, BarState.arrive, hc, Exec.acc?, Val.owed] at hwv)

namespace Phased

/-- A wait's rank (`Exec.no_hang_at`): twice its record's round, one more at the barrier word (the record's last stage). -/
def rank (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (e : E) : Nat :=
  match X.ev e with
  | .own t r k _ => 2 * rnd (runs t) r.2 + if k = 3 then 1 else 0
  | _ => 0

/-- **A thread blocks before a record's stage only at a wait of lower rank**: a blocking event before stage `k ≤ 2` of
a record of round `m` is of an earlier barrier record, of rank below `2m`, or the record's instance wait, of rank `2m`,
before stage 2. -/
theorem rank_lt (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {a b' : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {i k : Nat} {y : Ev Loc} (ha : X.ev a = .own t (t, i) k y) (hk : k ≤ 2) (hb' : X.blocks b') (hpo : X.po b' a) :
    rank runs X b' < 2 * rnd (runs t) i ∨ (rank runs X b' = 2 * rnd (runs t) i ∧ k = 2) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, hro, -⟩ := hx'
  obtain ⟨t', i', ins, u0, w0, u, w, hrr', hbe | hbe⟩ := wait_pos hx hph hb'
  all_goals
    obtain ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, ho⟩ := hpo
    rw [hbe] at h1; rw [ha] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj h1
    obtain ⟨he2, rfl, rfl, rfl⟩ := Event.own.inj h2
    subst he2
    rw [hro] at ho
    simp only [true_and] at ho
    simp only [rank, hbe]
    rcases ho with ho | ⟨ho, hk'⟩
    · have := rnd_lt hrr' (launch_bar _ _ _ _ _ _ _ _ _) ho
      simp; omega
    · simp only [Prod.mk.injEq, true_and] at ho
      subst ho
      simp; omega

end Phased

open Phased in
/-- **No stall** at events done `D` in an execution, admitted or not, of phased runs stopped anywhere, where every
thread makes more barriers than a least-ranked waiting event's round (`Exec.no_hang_at`): that wait is at a warp's
instance, each of whose lanes arrives in the runs, or at its CTA's barrier word for the phase its record's arrival read,
each of whose threads arrives in the runs with that index; a wait of round `m` ranks `2m` at the instance, `2m + 1` at
the barrier word (`rank`). -/
theorem no_hang_at (hx : (ℓ.prog d).Executes runs X)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th)) {D : E → Prop}
    (hall : ∀ b, X.WaitsAt D b → (∀ b', X.WaitsAt D b' → rank runs X b ≤ rank runs X b') →
      ∀ t, rank runs X b / 2 < ((runs t).filter StepOut.isBar).length) : ¬X.HangAt D := by
  classical
  have hx' := hx
  obtain ⟨name, -, -, hn, hro, hcta, -⟩ := hx'
  have hct : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, X.cta t = t.1 := fun t => by rw [hcta]; rfl
  -- program order is by position
  have hpo : ∀ a b e, X.po a b → X.po b e → X.po a e := fun _ _ _ => hx.upTo.po_trans
  refine Exec.no_hang_at (rank runs X) hpo fun b hb hmin => ?_
  obtain ⟨t, i, ins, u0, w0, u, w, hrr, hbe⟩ := wait_pos hx hph hb.2.1
  have hm : ∀ t', rnd (runs t) i < ((runs t').filter StepOut.isBar).length := fun t' => by
    have h := hall b hb hmin t'
    rcases hbe with he | he <;> simp [rank, he] at h <;> omega
  rcases hbe with hbe | hbe
  · -- at its warp's instance: its lanes arrive there
    refine .inl ⟨t, _, 1, .meet t.1 (t.2 / 32) full (rnd (runs t) i), _, _, _,
      counted hx hph ⟨_, _, _, _, rfl⟩, ?_, hbe, ?_, fun a b' ha hb' hpo' => ?_⟩
    · obtain ⟨w', hw'⟩ := init_exists hx hph (.meet t.1 (t.2 / 32) full (rnd (runs t) i))
      exact ⟨w', ⟨_, _, hw'⟩, by simp [Exec.In, Exec.fp, hw']⟩
    · let P := fun (t' : Fin ℓ.nctas × Fin ℓ.nthreads) a => ∃ r k s u, X.ev a = .own t' r k
        (.acc ⟨[.meet t.1 (t.2 / 32) full (rnd (runs t) i)], .rmw s .rendezvousArrive none u⟩)
      have huniq : ∀ t e e', P t e → P t e' → e = e' := by
        rintro t e e' ⟨r, k, s, u, h⟩ ⟨r', k', s', u', h'⟩
        exact arrive_unique hx hph h h'
      have hdet : ∀ t t' e, P t e → P t' e → t = t' := by
        rintro t t' e ⟨r, k, s, u, h⟩ ⟨r', k', s', u', h'⟩
        rw [h] at h'; exact (Event.own.inj h').1
      let S : Finset (Fin ℓ.nctas × Fin ℓ.nthreads) := Finset.univ.image
        fun q : Fin (min 32 (ℓ.nthreads - t.2 / 32 * 32)) => (t.1, ⟨(t.2 : Nat) / 32 * 32 + (q : Nat), by omega⟩)
      obtain ⟨A, hA, hcard⟩ := arrivals_ge P huniq hdet S (by
        intro t' ht'
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht'
        obtain ⟨⟨a, r, k, u, h⟩, -⟩ := arrives_all hx hph (t.1, ⟨(t.2 : Nat) / 32 * 32 + (q : Nat), by omega⟩) (hm _)
        have hq : ((t.2 : Nat) / 32 * 32 + (q : Nat)) / 32 = (t.2 : Nat) / 32 := by omega
        simp only [hq] at h
        exact ⟨a, r, k, _, u, h⟩)
      refine ⟨A, hA, ?_⟩
      rw [peers_eq]
      refine le_trans (le_of_eq ?_) hcard
      rw [Finset.card_image_of_injective _ (fun q q' h => by
        simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at h; exact Fin.ext (by omega))]
      simp
    · -- an arrival there is of round `rnd (runs t) i`, its stage 0
      obtain ⟨t', r, k, s, u', hae⟩ := ha
      obtain ⟨i', j, rr, rfl, -, -, -, rfl, rfl, hla⟩ := arrive_pos hn hph hae
      obtain ⟨-, -, -, hm'⟩ := Loc.meet.inj hla
      have := rank_lt hx hph hae (Nat.zero_le _) hb' hpo'
      have hrb : rank runs X b = 2 * rnd (runs t) i := by simp [rank, hbe]
      rw [hrb]
      omega
  · -- at its CTA's barrier word: every thread arrives there with its record's index
    have h2 : ownAt runs t i 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩) := by
      simp [ownAt, hrr, barRec, KLaunch.env, Front.threadEnv]
    obtain ⟨a, hae⟩ := hx.own_event h2
    have hw : X.BarWord (.bar t.1 0) t.1 0 (32 * ((ℓ.nthreads + 31) / 32)) (fun t => weight (ℓ.env d t.1 t.2))
        (round runs X) := by
      have := (rounds hx hph).word t; rwa [hct t] at this
    have hrv : X.rv a = u := by simp [Exec.rv, hae, Op.rv?, Exec.acc?]
    have hra : round runs X a = rnd (runs t) i := by simp [round, hae]
    refine .inr ⟨.bar t.1 0, t.1, _, _, _, round runs X, t, a, hw, ?_, ⟨(t, i), 2, u, hae⟩,
      ⟨(t, i), 3, w, by rw [hrv]; exact hbe⟩,
      Prog.po_own hro hae hbe (.inr ⟨rfl, by decide⟩), fun t' ht' => ?_, fun t' a' b' ha' hia' hb' hpo' => ?_⟩
    · obtain ⟨w', hw'⟩ := init_exists hx hph (.bar t.1 0)
      exact ⟨w', ⟨_, _, hw'⟩, by simp [Exec.In, Exec.fp, hw']⟩
    · rw [hct t'] at ht'
      obtain ⟨-, a', r', k', u', hae', hr'⟩ := arrives_all hx hph t' (hm t')
      rw [← ht']
      exact ⟨a', ⟨_, _, _, hae'⟩, hr'.trans hra.symm⟩
    · obtain ⟨r', k', u', hae'⟩ := ha'
      obtain ⟨i', rr', rfl, -, -, -, rfl, -⟩ := bar_pos hn hph hae'
      have := rank_lt hx hph hae' le_rfl hb' hpo'
      rw [hra] at hia'
      simp only [round, hae'] at hia'
      have hrb : rank runs X b = 2 * rnd (runs t) i + 1 := by simp [rank, hbe]
      rw [hrb]
      omega

open Phased in
/-- **The launch does not hang** (`Prog.Hangs`) where no line fails in runs whose meetings read each other's offers (`hq`,
through `sites`) and every thread's run without a failed line, stopped anywhere, is phased with at most `M` barriers, `M` once no step is left (`no_hang_at`): at a stall, a least-ranked waiting event's round is below its own thread's
barriers, so below `M`; each thread whose events are all done has no step left, having made `M` barriers, and each other waits at
no lower rank, so at that round or a later one. -/
theorem not_hangs {M : Nat} (hn : ∀ th, ((ℓ.prog d).env th).NoCancel)
    (hq : ∀ runs, (ℓ.prog d).Runs runs → ∀ th, ∀ r ∈ runs th, r.fails = false)
    (hph : ∀ th rs s, Run ((ℓ.prog d).env th) ((ℓ.prog d).env th).start rs s → (∀ r ∈ rs, r.fails = false) →
      PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) rs ∧ (rs.filter StepOut.isBar).length ≤ M ∧
        ((∀ r s', ¬Valid ((ℓ.prog d).env th) s r s') → Phased (ℓ.env d th.1 th.2) th.1 (site th) M rs)) :
    ¬(ℓ.prog d).Hangs := by
  classical
  rintro ⟨runs, hm, E, X, D, _, hx, hh, -, hth⟩
  replace hh := hh.whole
  choose s hs hex using hth
  have quiet := hq runs ⟨fun th => ⟨s th, hs th⟩, hm⟩
  have hph' : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 (site th) (runs th) := fun th => (hph th _ _ (hs th) (quiet th)).1
  -- a waiting event's round is below its thread's barriers
  have hlt : ∀ b t, X.blocks b → X.thOf b = some t → rank runs X b / 2 < ((runs t).filter StepOut.isBar).length := by
    intro b t hb hbt
    obtain ⟨t2, i, ins, u0, w0, u, w, hrr, hbe⟩ := wait_pos hx hph' hb
    have h := rnd_lt hrr (launch_bar _ _ _ _ _ _ _ _ _) (List.getElem?_eq_some_iff.1 hrr).1
    rw [rnd_length] at h
    rcases hbe with he | he <;> simp only [Exec.thOf, he, Option.some.injEq] at hbt <;> subst hbt <;>
      simp [rank, he] <;> omega
  have hDt := hh.held
  refine no_hang_at hx hph' (fun b hb hmin t' => ?_) hh
  obtain ⟨t, r, k, y, hbe⟩ := hb.thread
  have hbt : X.thOf b = some t := by simp [Exec.thOf, hbe]
  by_cases hdone : ∀ e, X.thOf e = some t' → D e
  · -- a thread with no step left made `M` barriers
    rw [(((hph t' _ _ (hs t') (quiet t')).2.2 ((hex t' hdone).resolve_right fun ⟨e, u, q, r, _, k, _⟩ => hx.noCancel hn (fun th => ⟨s th, hs th⟩) e u q r k)).recs fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _).1]
    exact lt_of_lt_of_le (hlt b t hb.2.1 hbt) (hph t _ _ (hs t) (quiet t)).2.1
  · -- another waits at no lower rank
    push Not at hdone
    obtain ⟨e, he, hne⟩ := hdone
    have hte : X.IsThread e := by
      rcases ev_cases hx hph' e with ⟨l, h⟩ | ⟨t1, r1, k1, x1, h⟩
      · simp [Exec.thOf, h] at he
      · exact ⟨_, _, _, _, h⟩
    obtain ⟨b', hb', hb'e⟩ := hDt e hte hne
    have hb't : X.thOf b' = some t' := by
      rcases hb'e with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, -⟩
      · exact he
      · simp only [Exec.thOf, h2] at he; simp [Exec.thOf, h1, he]
    have := hlt b' t' hb'.2.1 hb't
    have := hmin b' hb'
    omega

open Phased in
/-- **A barrier's meeting reads its line's offers** under `Prog.Met` (`Prog.Met.all`): every meeting at instance
`m`'s word, in phased runs stopped anywhere, offers line `site m` and barrier 0. The records met (`rs`) may extend the
runs past failed lines, where every meeting at the word is within the runs (`hin`, `Prog.Stuck.prefix_meetings`). -/
theorem sites {site : Nat → Nat} {rs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hmet : (ℓ.prog d).Met rs)
    (hph : ∀ th, PhasedUpTo (ℓ.env d th.1 th.2) th.1 site (runs th)) (hpre : ∀ t, runs t <+: rs t)
    {th : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} {l : Loc} {o : Offer} {ins : Offers}
    (hm : ownAt runs th i k j = some (.meet l o ins))
    (hin : ∀ u i' k' j' o' y, ownAt rs u i' k' j' = some (.meet l o' y) → i' < (runs u).length) :
    (ins.all (·.site == o.site) && ins.all (·.arg == 0)) = true := by
  -- a meeting of phased runs is at its barrier's instance `m`, offering line `site m` and barrier 0
  have hshape : ∀ {t i k j l o y}, ownAt runs t i k j = some (.meet l o y) →
      ∃ m, l = .meet t.1 (t.2 / 32) full m ∧ o = { site := site m, arg := 0 } := by
    intro t i k j l o y h
    simp only [ownAt, Option.bind_eq_some_iff] at h
    obtain ⟨rr, hrr, st, hst, hx⟩ := h
    rcases (hph t).at_pos (fun m ins u0 w0 u w => launch_bar _ _ _ _ _ _ _ _ _) hrr hst hx with ⟨-, -, -, hd⟩ |
      ⟨ins, u0, w0, u, w, -, ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ | ⟨ins, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩
    · simp [Ev.Data] at hd
    · cases h; exact ⟨_, rfl, rfl⟩
    all_goals first | (cases h; exact ⟨_, rfl, rfl⟩) | cases h
  obtain ⟨m, rfl, ho⟩ := hshape hm
  have hm' := (ownAt_prefix hpre).1 hm
  have hc : ∀ {t' i' k' j' o' y}, ownAt rs t' i' k' j' = some (.meet (.meet th.1 (th.2 / 32) full m) o' y) → o' = o := by
    intro t' i' k' j' o' y h'
    obtain ⟨m', hl', ho'⟩ := hshape ((ownAt_prefix hpre).2 (hin _ _ _ _ _ _ h') h')
    obtain ⟨-, -, -, rfl⟩ := Loc.meet.inj hl'
    rw [ho', ho]
  have h1 := Prog.Met.all hmet hm' (p := (·.site == o.site)) fun _ _ _ _ _ _ h => by simp [hc h]
  have h2 := Prog.Met.all hmet hm' (p := (·.arg == 0)) fun _ _ _ _ _ _ h => by simp [hc h, ho]
  simp only [h1, h2, Bool.and_self]

end Launch

#print axioms barSync_step
#print axioms rounds
#print axioms no_race
#print axioms quiet
#print axioms no_hang_at
#print axioms not_hangs
#print axioms sites

end Lachesis
