import Kernels.MegaMhc.Stuck
import Kernels.MegaMhc.Opening

/-! # Who halts at its warp's meeting has a mate that halts elsewhere

A lane waits at a meeting for the mates that have not come. The one of them that has met least often halts at another wait, before that meeting (`Ways.behind`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

variable {S : Launches} {X : Run S}

private theorem exits_all : (Tag.all.all fun t => (Nat.beq t.sites.length 0 || t != .exit) && !t.next .wait && (!t.next .exit || t.sites[0]? == some 4179) &&
    t.log.items.all fun it => (match (lines it.pc).2 with | .exit => false | _ => true) || t == .exit) = true := by decide +kernel
theorem exit_only {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hx : (lines it.pc).2 = .exit) : t = .exit := by
  have := List.all_eq_true.1 exits_all t (Tag.mem_all t h)
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 it hi
  rw [hx] at this; simpa using this

namespace Who
/-- **A lane that has come to its exit has met more often** than a mate at a meeting. -/
theorem past_exit {u v : Who} (m : Mate u v) {j J n : Nat} {x y : Tag × Spot} (f : v.Fits) (h : u.sched j = some x) (hn : n < x.1.sites.length) (h' : v.sched J = some y) (hy : y.1 = .exit) : u.past j + n < v.past J := by
  have ex : ∀ {t : Tag}, t.ok = true → (t.next .wait = false) ∧ (t.next .exit = true → t.sites[0]? = some 4179) := fun {t} h => by
    have := List.all_eq_true.1 exits_all t (Tag.mem_all t h)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    exact ⟨this.1.1.2, fun h => this.1.2.resolve_left (by simp [h])⟩
  have no : ∀ {y'}, v.sched (J + 1) ≠ some y' := fun {y'} hy' => by
    obtain ⟨z, h1, h2⟩ := linked f hy'
    cases h'.symm.trans h1
    have := h2.next
    rw [hy] at this; cases hy' : y'.1 <;> rw [hy'] at this <;> cases this
  by_cases hw : u.w < 2
  · have h1 := sites_few hw h (List.getElem?_eq_getElem hn)
    have h2 := (List.getElem?_eq_some_iff.1 h1).1
    have h3 : (few u.w).length = 7 := by unfold few; split <;> rfl
    obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by
      have : J ≠ 0 := by rintro rfl; cases h'; cases hy
      omega⟩
    obtain ⟨z, h4, h5⟩ := linked f h'
    have h6 := (ex (okay f h4)).2 (hy ▸ h5.next)
    have h7 := sites_few (m.w ▸ hw) h4 h6
    have h8 : v.past J + 0 = 6 := by
      generalize v.past J + 0 = q at h7
      have := (List.getElem?_eq_some_iff.1 h7).1
      unfold few at h7 this
      split at h7 <;> rename_i h0 <;> simp only [h0, ite_true, ite_false, List.length_cons, List.length_nil] at this <;> interval_cases q <;> first | rfl | simp at h7
    have h9 : v.past (J + 1) = v.past J + z.1.sites.length := by change _ + _ = _; rw [h4]; rfl
    have := (List.getElem?_eq_some_iff.1 h6).1
    omega
  · have hs := fun j => sites_alike m (by omega) j
    have hj : j < J := by
      by_contra hc
      have down : ∀ n, ∀ {y}, v.sched (J + 1 + n) = some y → False := fun n => by
        induction n with
        | zero => exact fun h => no h
        | succ n ih => exact fun h => by obtain ⟨z, h1, -⟩ := linked f h; exact ih h1
      have h1 := hs j
      rw [h] at h1
      obtain ⟨y', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h4 | rfl
      · exact down (j - J - 1) (by rw [show J + 1 + (j - J - 1) = j by omega]; exact h2)
      · cases h'.symm.trans h2
        rw [hy] at h3; dsimp only at h3; rw [← h3] at hn; cases hn
    rw [← past_alike m (by omega)]
    have := past_mono u (show j + 1 ≤ J from hj)
    have h9 : u.past (j + 1) = u.past j + x.1.sites.length := by change _ + _ = _; rw [h]; rfl
    omega
end Who

namespace Guide
variable (W : Guide X) (u : Threads S)

/-- A step at which a thread meets, as its leg has it. -/
structure Stands (i j : Nat) (x : Tag × Spot) (it : Item) : Prop where
  tag : W.tag u j = some x
  mem : it ∈ x.1.stops
  step : i = W.base u j + it.o
  at_ : it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i)
  site : x.1.sites[x.1.met it.o]? = some it.pc
  meets : (W.st u i).meets = (W.who u).past (j + (W.who u).skip) + x.1.met it.o

variable {W u}

theorem Stands.record {i j : Nat} {x : Tag × Spot} {it : Item} (H : W.Stands u i j x it) (hi : i < (X.all u).length) :
    ∃ pre r0 y ord agree, (X.all u)[i].own = pre ++ r0.own ∧ (pre = [] ∨ ∃ c, pre = [[.issue c]]) ∧ (y = it.arg (W.val u j) ∧ (agree = true → it.key.isSome = true)) ∧ Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) y ord agree Sure r0 :=
  Item.meets_rec (X.setup u.1) ((x.1.stops_eq (W.tag_ok u H.tag)).2.2 it H.mem) H.at_ (W.coded u) (W.next u hi) ((W.val_low u H.tag rfl).trans (W.isW u)) (fun _ => by rw [W.val_low u H.tag rfl]; exact W.based u)

/-- The step of each meeting that a lane is past. -/
theorem met_at {i n : Nat} (hi : i ≤ (X.all u).length) (hp : W.Paid u i) (hn : n < (W.st u i).meets) : ∃ m < i, (W.st u m).meets = n ∧ ∃ x it l, W.Stands u m l x it := by
  obtain ⟨m, h1, h2, h3⟩ : ∃ m < i, (W.st u m).meets = n ∧ (W.st u (m + 1)).meets = n + 1 := by
    clear hp
    induction i with
    | zero =>
      have : (W.st u 0).meets = 0 := by rw [(W.tape u).start]; rfl
      omega
    | succ i ih =>
      by_cases h : n < (W.st u i).meets
      · obtain ⟨m, h1, h2⟩ := ih (by omega) h; exact ⟨m, by omega, h2⟩
      · have := (Warp.next_meets (W.next u (i := i) (by omega))).1
        exact ⟨i, by omega, by split at this <;> omega, by split at this <;> omega⟩
  have hi' : m < (X.all u).length := by omega
  obtain ⟨l, o, ins, hM⟩ : ∃ l o ins, Warp.MeetR (X.all u)[m] l o ins := by
    by_contra hc
    have := (Warp.next_meets (W.next u hi')).1
    rw [ite_eq_right hc] at this; omega
  obtain ⟨j, x, hx, it, a1, a2, a3, -, -, a4, a5⟩ := W.meets_in u hi' (hp.mono h1.le) hM
  exact ⟨m, h1, h2, x, it, j, hx, a1, a2, a3, a4, a5⟩

/-- **A lane that has met more often than `n` times has arrived at its warp's `n`-th meeting**, if no line failed. -/
theorem attended (hf : X.Fine) {i n : Nat} (hi : i ≤ (X.all u).length) (hh : X.Here u i) (hp : W.Paid u i) (hn : n < (W.st u i).meets) :
    ∃ m < i, (W.st u m).meets = n ∧ ∃ e j s v, X.H.ev e = .own u (u, m) j (.acc ⟨[meetOf u n], .rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨m, h1, h2, x, it, l, H⟩ := met_at hi hp hn
  have hi' : m < (X.all u).length := by omega
  obtain ⟨pre, r0, y, ord, agree, b1, -, -, -, ins', ⟨-, p, q, rest, rfl, -⟩ | ⟨-, rfl⟩⟩ := H.record hi'
  · obtain ⟨e, he⟩ := hh m h1 pre.length 1 _ (by rw [own_rec hi', b1, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
    exact ⟨m, h1, h2, e, _, _, _, by rw [he, h2]⟩
  · obtain ⟨e, he⟩ := hh m h1 (pre.length + 1) 0 .fail (by rw [own_rec hi', b1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl)
    exact absurd he hf

/-- **A meeting that a lane is past has had all the lanes of its warp.** -/
theorem mates_met (hf : X.Fine) {i n : Nat} (hi : i ≤ (X.all u).length) (hh : X.Here u i) (hp : W.Paid u i) (hn : n < (W.st u i).meets) {v : Threads S} (m : Mate u v) :
    ∃ i', ∃ hi' : i' < (X.all v).length, X.Here v i' ∧ (W.st v i').meets = n ∧ ∃ l o y, Warp.MeetR ((X.all v)[i']'hi') l o y := by
  obtain ⟨m0, h1, h2, x, it, l, H⟩ := met_at hi hp hn
  have hi' : m0 < (X.all u).length := by omega
  obtain ⟨pre, r0, y, ord, agree, b1, -, -, -, ins', ⟨-, p, q, rest, rfl, -⟩ | ⟨-, rfl⟩⟩ := H.record hi'
  · obtain ⟨e, he⟩ := hh m0 h1 (pre.length + 1) 0 (.acc ⟨[meetOf u n], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) q⟩) (by
      rw [own_rec hi', b1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← h2]; rfl)
    obtain ⟨t, g1, g2, g3, i', k, j, o, y, g4, e', z, g5⟩ := X.all_here he ⟨v.2.2.val % 32, Nat.mod_lt _ (by decide)⟩
    obtain rfl : v = ⟨u.1, t⟩ := by
      obtain ⟨κ, b, c⟩ := v; obtain ⟨κ', t'⟩ := u; obtain ⟨m1, m2, m3⟩ := m
      dsimp only at m1; subst m1
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by rw [g1]; exact m2)) (Fin.ext (by dsimp only at g2 g3 m3 ⊢; omega))))
    have hlt := lt_of g5
    rw [own_rec hlt] at g4
    exact ⟨i', hlt, Run.here g5, (W.mate_of hlt ⟨k, j, g4⟩).2, _, _, _, k, j, g4⟩
  · obtain ⟨e, he⟩ := hh m0 h1 (pre.length + 1) 0 .fail (by rw [own_rec hi', b1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl)
    exact absurd he hf

/-- The wait of a warp's meeting at step `i`. -/
def AtMeet (W : Guide X) (u : Threads S) (i : Nat) (a : Access Loc Empty .thread) : Prop := ∃ s v, a = ⟨[meetOf u (W.st u i).meets], .read s (.wait (.reached 32)) v⟩

end Guide

namespace Ways
variable (W : Ways X) {κ : Fin S.launches.length} {u : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

theorem paid_at (h : X.Halts u i j a) : W.Paid u i := W.paid u i h.lt.le h.here

/-- Who halts is at an item of its leg, whose line has a step. -/
theorem halts_step (h : X.Halts u i j a) : ∃ l x it, W.tag u l = some x ∧ it ∈ x.1.log.items ∧ i = W.base u l + it.o ∧ it.Is (S.prog.env u) (W.val u l) (lines it.pc) (W.st u i) ∧
    Valid (S.prog.env u) (W.st u i) ((X.all u)[i]'h.lt) (W.st u (i + 1)) ∧ ∃ m : Nat, (((X.all u)[i]'h.lt).own[j]?).bind (·[m]?) = some (Ev.acc a) := by
  obtain ⟨m, hm⟩ := h.at_
  have hm := (Guide.own_rec h.lt).symm.trans hm
  obtain ⟨l, x, it, h1, h2, h3, hI⟩ := W.item_of h.lt (W.paid_at h) (by intro e; rw [e] at hm; simp at hm)
  refine ⟨l, x, it, h1, h2, h3, hI, ?_, m, hm⟩
  rcases W.next u h.lt with h4 | h4
  · exact h4
  exfalso
  obtain ⟨⟨g, i0⟩, hc⟩ := next_line (W.next u h.lt)
  have hl := (W.coded u _ _ hc).1
  rw [hI.pc] at hl
  have h5 := (h4.of_set hc fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · have := hI.guard
      rw [← hl] at this
      rcases g with _ | ⟨c, b⟩
      · cases ha
      · obtain rfl := List.mem_singleton.1 ha
        obtain ⟨_, h6, -⟩ := Option.map_eq_some_iff.1 this
        rw [h6]; rfl
    · have := hI.args
      rw [← hl] at this
      obtain ⟨n, h6, h7⟩ := List.getElem_of_mem ha
      obtain ⟨h8, h9⟩ := mapM_getElem? this
      have h9 := h9 n
      dsimp only at h6 h8 h9
      rw [List.getElem?_eq_getElem h6, Option.bind_some, h7] at h9
      rw [h9, List.getElem?_eq_getElem (by omega)]; rfl).1
  rw [h5] at hm
  rcases j with _ | j <;> rcases m with _ | m <;> simp at hm

/-- At a meeting all the warp's lanes are named. -/
theorem _root_.Lachesis.MegaMhc.Item.mask_full {L : Type} {e : Env Nat L} {ρ : Valuation} {it : Item} {s : State} (hm : it.meets = true) (hi : it.Is e ρ (lines it.pc) s) : (lines it.pc).2.maskAt e s = full := by
  unfold Item.meets at hm
  rw [Bool.and_eq_true] at hm
  have hm := hm.2
  have ha := hi.args
  generalize (lines it.pc).2 = l at hm ha ⊢
  generalize it.args = as at hm ha
  clear hi
  have one : ∀ {l : Instr Nat} {m : Src Nat} {n : Nat}, l.mask = some m → s.val e m = some n → n % 2 ^ 32 = full → l.maskAt e s = full := fun h1 h2 h3 => by
    unfold Instr.maskAt; rw [h1]; simp only [Option.bind_some, h2, Option.getD_some]; exact h3
  split at hm <;> first
    | (cases hm; done)
    | exact one rfl rfl (by decide)
    | (simp only [Bool.and_eq_true, Nat.beq_eq] at hm
       simp only [Instr.srcs, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, Term.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at ha
       first
       | (obtain ⟨_, h1, _, h2, rfl, -⟩ := ha; exact one rfl h1 (by first | exact hm | exact hm.1))
       | (obtain ⟨_, -, _, ⟨_, -, _, ⟨_, -, _, ⟨_, h1, _, -, rfl, -⟩, -, rfl⟩, -, rfl⟩, -, h2⟩ := ha; simp at h2; subst_vars; exact one rfl h1 (by simp_all))
       | skip)

theorem meets_mono (u : Threads S) {i i' : Nat} (h : i ≤ i') : i' ≤ (X.all u).length → (W.st u i).meets ≤ (W.st u i').meets := by
  induction h with
  | refl => exact fun _ => le_rfl
  | step _ ih => exact fun hb => (ih (by omega)).trans (Guide.meets_le (W := W.toGuide) (by omega))

/-- **Who halts, and not at its warp's meeting, is at a line that waits.** -/
theorem halts_wait (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) : waitK (lines (W.st u i).pc).2 = true ∧ (lines (W.st u i).pc).1 = none := by
  obtain ⟨l, x, it, k1, k2, k3, hI, hv, m, hm⟩ := W.halts_step h
  obtain ⟨g, i0, hl⟩ : ∃ g i0, lines (W.st u i).pc = (g, i0) := ⟨_, _, rfl⟩
  obtain ⟨l, hc⟩ := next_line (W.next u h.lt)
  obtain rfl := (W.coded u _ _ hc).1
  have hr : (W.st u i).pc < tlen + 2 := by
    have := (List.getElem?_eq_some_iff.1 hc).1
    rw [show (S.prog.env u).code.length = _ from (X.setup u.1).length u.2] at this
    split at this <;> omega
  have h1 := List.all_eq_true.1 wait_lines _ (List.mem_range.2 hr)
  rw [Bool.and_eq_true] at h1
  have hw : waitK (lines (W.st u i).pc).2 = true := by
    by_contra hw
    refine hno ?_
    unfold Valid at hv
    rw [hc] at hv
    rw [hl] at h1 hw hv
    obtain ⟨st, h4, h3⟩ := Option.bind_eq_some_iff.1 hm
    rcases post_of_step hv with ⟨-, told, pick, hst⟩ | ⟨-, h5, -⟩
    · obtain ⟨hk, sm, v, h5⟩ := no_wait h1.1 (by simpa using hw) hst (List.mem_of_getElem? h4) (List.mem_of_getElem? h3) h.blocks
      have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨k2, by rw [Item.stop, ← hI.pc, hl]; exact hk⟩
      have hf := Item.mask_full ((x.1.stops_eq (W.tag_ok u k1)).2.2 it hs) hI
      rw [← hI.pc, hl] at hf
      rw [hf, (X.setup u.1).peers u.2] at h5
      exact ⟨sm, v, h5.trans (by rw [env_meet (k := ⟨S, u.1⟩) (t := u.2)])⟩
    · rw [h5] at h4; simp at h4
  refine ⟨hw, ?_⟩
  have h2 := h1.2
  rw [hw] at h2; simpa using h2

/-- Who halts at a step where its warp meets has arrived there. -/
theorem halts_arrived (h : X.Halts u i j a) {l : Nat} {x : Tag × Spot} {it : Item} (H : W.Stands u i l x it) :
    ∃ e j s v, X.H.ev e = .own u (u, i) j (.acc ⟨[meetOf u (W.st u i).meets], .rmw s .rendezvousArrive none v⟩) := by
  obtain ⟨-, -, -, -, -, -, -, hv, m, hm⟩ := W.halts_step h
  have hb := h.blocks
  obtain ⟨pre, r0, y, ord, agree, b1, b2, -, -, ins', ⟨-, p, q, rest, rfl, -⟩ | ⟨-, rfl⟩⟩ := H.record h.lt
  · have hj : pre.length < j := by
      by_contra hc
      rw [b1] at hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h2 | rfl
      · rw [List.getElem?_append_left h2] at hm
        rcases b2 with rfl | ⟨c, rfl⟩
        · cases h2
        · obtain rfl : j = 0 := by simpa using h2
          rcases m with _ | m <;> simp at hm
      · rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hm
        rcases m with _ | _ | m <;> simp [met] at hm
        subst hm; cases hb
    obtain ⟨e, he⟩ := h.before (j' := pre.length) (m := 1) hj (by rw [Guide.own_rec h.lt, b1, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
    exact ⟨e, _, _, _, he⟩
  · exfalso
    rw [b1] at hm
    rcases b2 with rfl | ⟨c, rfl⟩ <;> rcases j with _ | _ | _ | j <;> rcases m with _ | m <;> simp [missed] at hm

/-- A step whose line names lanes is one of its leg's meetings. -/
theorem halts_stop (h : X.Halts u i j a) (hm : (lines (W.st u i).pc).2.mask.isSome) : ∃ l x it, W.Stands u i l x it := by
  obtain ⟨l, x, it, k1, k2, k3, hI, -⟩ := W.halts_step h
  have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨k2, by rw [Item.stop, ← hI.pc]; exact hm⟩
  subst k3
  exact ⟨l, x, it, k1, hs, rfl, hI, (x.1.site_at (W.tag_ok u k1) hs).1, W.count u k1 (W.stops_lt u k1 it hs).le h.lt.le (W.paid_at h)⟩

/-- Who halts at its warp's meeting is at one of its leg's. -/
theorem halts_met (h : X.Halts u i j a) (hat : W.AtMeet u i a) : ∃ l x it, W.Stands u i l x it := by
  obtain ⟨sm, v, rfl⟩ := hat
  obtain ⟨-, -, -, -, -, -, -, hv, m, hm⟩ := W.halts_step h
  obtain ⟨pre, y, ord, told, post, h1, -⟩ := MegaMoeEightGpus.Crew.meet_word (K := ⟨S, u.1⟩) (t := u.2) hv hm (List.mem_singleton_self _)
  have hM : Warp.MeetR ((X.all u)[i]'h.lt) (meetOf u (W.st u i).meets) { site := (W.st u i).pc, arg := y } told.ins := ⟨pre.length, 0, by
    rw [h1, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; simp [syncEvs, meetEv]; exact env_meet (k := ⟨S, u.1⟩) (t := u.2) _ _⟩
  obtain ⟨l, x, hx, it, a1, a2, a3, -, -, a4, a5⟩ := W.meets_in u h.lt (W.paid_at h) hM
  exact ⟨l, x, it, hx, a1, a2, a3, a4, a5⟩

/-- **Who halts at its warp's meeting waits for a mate that has not come**: one that halts elsewhere, or at an earlier meeting. -/
theorem mate_lacks (st : X.Stops κ) (h : X.Halts u i j a) (hat : W.AtMeet u i a) :
    ∃ v, Mate u v ∧ ∀ e r j s x, X.H.ev e ≠ .own v r j (.acc ⟨[meetOf u (W.st u i).meets], .rmw s .rendezvousArrive none x⟩) := by
  classical
  obtain ⟨sm, v, rfl⟩ := hat
  have hC : X.H.Counted (meetOf u (W.st u i).meets) := MegaMoeEightGpus.Crew.meet_counted (K := ⟨S, u.1⟩) X.later X.he u.2.1.val (u.2.2.val / 32) full _
  let A := (Exec.Counted.finite X.he (meetOf u (W.st u i).meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ X.H.Arrival (meetOf u (W.st u i).meets) a := fun a => by simp [A]
  haveI : (sid S).Lone (meetOf u (W.st u i).meets) := Launches.lone nofun
  have hlt := h.lacks st hC hA
  by_contra hcon
  push Not at hcon
  have h768 : S.launches[u.1].ℓ.nthreads = 768 := (X.setup u.1).nthreads
  let lane (q : Fin 32) : Threads S := ⟨u.1, u.2.1, ⟨u.2.2.val / 32 * 32 + q.val, by have := q.isLt; have := u.2.2.isLt; omega⟩⟩
  have hl : ∀ q, Mate u (lane q) := fun q => ⟨rfl, rfl, by change (u.2.2.val / 32 * 32 + q.val) / 32 = u.2.2.val / 32; have := q.isLt; omega⟩
  choose ev r j s v he using fun q => hcon (lane q) (hl q)
  have hinj : Function.Injective ev := fun q q' hq => by
    have h1 := he q
    rw [hq, he q'] at h1
    have := (Event.own.inj h1).1
    have := congrArg (fun t : Thread ⟨S, u.1⟩ => t.2.val) (eq_of_heq (Sigma.mk.inj this).2)
    dsimp [lane] at this
    exact Fin.ext (by omega)
  have h1 : Finset.univ.image ev ⊆ A := fun e hm => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm
    exact (hA _).2 ⟨_, _, _, _, _, he q⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem _root_.Lachesis.MegaMhc.Mate.word {u v : Threads S} (m : Mate u v) (n : Nat) : meetOf v n = meetOf u n :=
  Prod.ext (congrArg (fun κ => some κ.val) m.launch) (by dsimp only [meetOf]; rw [m.cta, m.warp])
theorem _root_.Lachesis.MegaMhc.Mate.trans {u v w : Threads S} (m : Mate u v) (m' : Mate v w) : Mate u w := ⟨m'.1.trans m.1, m'.2.trans m.2, m'.3.trans m.3⟩

/-- A thread that has left has come to its exit. -/
theorem left_leg {v : Threads S} (hL : X.Left v) : ∃ n l x o, W.tag v l = some x ∧ x.1 = .exit ∧ o < x.1.log.len ∧ n = W.base v l + o ∧ n < (X.all v).length ∧ X.Here v n := by
  obtain ⟨e, n, q, he⟩ := hL
  obtain ⟨l, y, h1, it, h2, rfl, hI⟩ := W.of_event v he
  have hlt : W.base v l + it.o < (X.all v).length := Guide.lt_of he
  obtain ⟨cfg, f, hf⟩ := (W.route_ok v).checked (W.route_some v h1)
  refine ⟨_, l, y, it.o, h1, ?_, ((walk_o hf).2 it h2).2, rfl, hlt, Run.here he⟩
  have hx : (lines (W.st v (W.base v l + it.o)).pc).2 = .exit := by
    obtain ⟨rec, k, hr, hz⟩ := X.own_pos he
    obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hz
    rw [List.getElem?_eq_getElem hlt] at hr; cases hr
    have := (W.next v hlt).exit_line (Run.no_cancel X.hosted v) (Run.exit_free X.hosted v) (List.mem_of_getElem? h3) (List.mem_of_getElem? h4)
    rw [← (W.coded v _ _ this).1]
  rw [hI.pc] at hx
  exact exit_only (W.tag_ok v h1) h2 hx

/-- And it has been at all its warp's meetings. -/
theorem left_all {v : Threads S} (hL : X.Left v) (m : Mate u v) {l : Nat} {x : Tag × Spot} {it : Item} (H : W.Stands u i l x it) :
    ∃ n < (X.all v).length, X.Here v n ∧ (W.st u i).meets < (W.st v n).meets := by
  obtain ⟨n, J, y, o, h1, hy, ho, rfl, hlt, hh⟩ := W.left_leg hL
  refine ⟨_, hlt, hh, ?_⟩
  have hc := W.count v h1 (o := o) ho.le hlt.le (W.paid v _ hlt.le hh)
  rw [H.meets, hc]
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right ..)
  exact Who.past_exit (W.who_mate m) (W.fits v) H.tag (List.getElem?_eq_some_iff.1 H.site).1 h1 hy

/-- **Who halts at its warp's meeting has a mate that halts elsewhere**, before that meeting. -/
theorem behind (st : X.Stops κ) : ∀ (n : Nat) {u : Threads S} {i j : Nat} {a : Access Loc Empty .thread}, u.1 = κ → X.Halts u i j a → W.AtMeet u i a → (W.st u i).meets = n →
    ∃ v i' j' a', Mate u v ∧ X.Halts v i' j' a' ∧ ¬W.AtMeet v i' a' ∧ ((W.st v i').meets < n ∨ (W.st v i').meets = n ∧ (lines (W.st v i').pc).2.mask = none) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u i j a hu h hat hn
  obtain ⟨l, x, it, H⟩ := W.halts_met h hat
  obtain ⟨v, m, no⟩ := W.mate_lacks st h hat
  have low : ∀ {i'}, i' ≤ (X.all v).length → X.Here v i' → (W.st v i').meets ≤ n := fun {i'} h1 h2 => by
    by_contra hc
    obtain ⟨_, _, _, e, r, s, y, he⟩ := Guide.attended (W := W.toGuide) st.fine h1 h2 (W.paid v i' h1 h2) (n := n) (by omega)
    exact no _ _ _ _ _ (by rw [hn, ← m.word]; exact he)
  rcases st.stands v (m.launch.trans hu) with hL | ⟨i', j', a', h'⟩
  · obtain ⟨n', h1, h2, h3⟩ := W.left_all hL m H
    have := low h1.le h2; omega
  have hle := low h'.lt.le h'.here
  have hne : (∃ l x it, W.Stands v i' l x it) → (W.st v i').meets < n := fun ⟨l, x, it, H'⟩ => by
    refine Nat.lt_of_le_of_ne hle fun he => ?_
    obtain ⟨e, r, s, y, hev⟩ := W.halts_arrived h' H'
    exact no _ _ _ _ _ (by rw [hn, ← he, ← m.word]; exact hev)
  by_cases hat' : W.AtMeet v i' a'
  · obtain ⟨v', i'', j'', a'', m', h1, h2, h3⟩ := ih _ (hne (W.halts_met h' hat')) (m.launch.trans hu) h' hat' rfl
    have := hne (W.halts_met h' hat')
    exact ⟨v', i'', j'', a'', m.trans m', h1, h2, .inl (by omega)⟩
  · refine ⟨v, i', j', a', m, h', hat', ?_⟩
    rcases Nat.lt_or_eq_of_le hle with h1 | h1
    · exact .inl h1
    · refine .inr ⟨h1, ?_⟩
      cases hk : (lines (W.st v i').pc).2.mask with
      | none => rfl
      | some y => have := hne (W.halts_stop h' (by rw [hk]; rfl)); omega
end Ways
end Lachesis.MegaMhc
