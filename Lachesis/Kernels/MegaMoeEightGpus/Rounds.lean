import Kernels.MegaMoeEightGpus.Odd
import Kernels.MegaMoeEightGpus.Open
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The rounds of a pair's barrier -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The record's stages: the rendezvous and what follows it, or a failed meeting. -/
theorem meet_two {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) :
    (∃ l2, (l2 = [] ∨ l2 = [[.fail]]) ∧ r.own = syncEvs e s (i.maskAt e s) x ord told ++ (rest ++ l2)) ∨ r.own = [[meetEv e s (i.maskAt e s) x told.ins], [.fail]] := by
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  rw [← h1]
  cases MeetOk s told.ins && ok <;> cases so
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl ⟨[[.fail]], .inr rfl, by simp [StepOut.fail]⟩
  · exact .inl ⟨[], .inl rfl, by simp⟩

theorem meet_unit {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) : r.unit = [] := by
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  rw [← h1]; cases MeetOk s told.ins && ok <;> cases so <;> rfl

/-- What a meeting line records besides its meeting: nothing where its lanes disagreed. -/
theorem meet_stages {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) {j n : Nat} {b : Access Loc Empty .thread}
    (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) : b.fp = [e.meet (i.maskAt e s) s.meets] ∨ 2 ≤ j ∧ (rest[j - 2]?).bind (·[n]?) = some (.acc b) := by
  rcases meet_two h with ⟨l2, hl, h1⟩ | h1 <;> rw [h1] at hb
  · rcases j with _ | _ | j
    · left
      simp only [syncEvs, List.cons_append, List.getElem?_cons_zero, Option.bind_some, meetEv] at hb
      rcases n with _ | _ | n <;> simp at hb
      subst hb; rfl
    · left
      rcases n with _ | n <;> simp [syncEvs] at hb
      subst hb; rfl
    · right
      refine ⟨by omega, ?_⟩
      simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hb
      rw [show j + 1 + 1 - 2 = j by omega]
      rw [List.getElem?_append] at hb
      split at hb
      · exact hb
      · exfalso
        rcases hl with rfl | rfl
        · simp at hb
        · generalize j - rest.length = q at hb
          rcases q with _ | m <;> rcases n with _ | n <;> first | (cases hb; done) | (simp at hb; done)
  · rcases j with _ | _ | j <;> rcases n with _ | n <;> first | (cases hb; done) | (simp [meetEv] at hb; done)

theorem own_forms : ((List.range len).all fun p => !Odd.own (line p).2 || match line p with | (none, .bar _ _ .sync) | (none, .cluArrive _) | (none, .cluWait) => true | _ => false) = true := by decide +kernel

/-- What a barrier's line gives its meeting besides. -/
theorem own_step {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') (hv : Valid e s r s') (h : Odd.own (line s.pc).2 = true) : ∃ x told pick rest so ok, meetStep e s (line s.pc).2 x false told pick rest so ok = some (r, s') ∧
    ((∃ b n id c vn, line s.pc = (none, .bar b n .sync) ∧ s.barId e b = some id ∧ s.val e n = some vn ∧ e.barCount (vn % 2 ^ 32) true = some c ∧ rest = [[.acc ⟨[e.bar id], .rmw (.strong (.relaxed, .release) .cta) (.bar (vn % 2 ^ 32, none) 0 c (weight e)) none (told.own 2)⟩], [.acc ⟨[e.bar id], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]]) ∨
      (∃ o, line s.pc = (none, .cluArrive o) ∧ s.clu % 2 = 0 ∧ rest = [[.acc ⟨[e.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none (told.own 2)⟩]]) ∨
      (line s.pc = (none, .cluWait) ∧ s.clu % 2 = 1 ∧ rest = [[.acc ⟨[e.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) (told.own 2)⟩]])) := by
  have hf := List.all_eq_true.1 own_forms _ (List.mem_range.2 N.lt)
  rw [h, Bool.not_true, Bool.false_or] at hf
  split at hf
  · rename_i b n hl
    obtain ⟨told, pick, hs⟩ := N.step_of hl hv
    have hsy : ((BarForm.sync : BarForm Nat) != BarForm.arrive) = true := by decide
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.bind_some, hsy] at hs
    obtain ⟨id, h1, vn, h2, c, h3, hs⟩ := hs
    rw [hl]
    exact ⟨_, told, pick, _, _, _, hs, .inl ⟨b, n, id, c, vn, rfl, h1, h2, h3, rfl⟩⟩
  · rename_i o hl
    obtain ⟨told, pick, hs⟩ := N.step_of hl hv
    simp only [Instr.step] at hs
    replace hs := bind_iff.1 hs; obtain ⟨_, h1, hs⟩ := hs
    rw [hl]
    exact ⟨_, told, pick, _, _, _, hs, .inr (.inl ⟨o, rfl, guard_iff.1 h1, rfl⟩)⟩
  · rename_i hl
    obtain ⟨told, pick, hs⟩ := N.step_of hl hv
    simp only [Instr.step] at hs
    replace hs := bind_iff.1 hs; obtain ⟨_, h1, hs⟩ := hs
    rw [hl]
    exact ⟨_, told, pick, _, _, _, hs, .inr (.inr ⟨rfl, guard_iff.1 h1, rfl⟩)⟩
  · cases hf

namespace World

/-- An access at a barrier's word of the launch's is of a barrier's line. -/
theorem odd_line {e : W.E} {l : Front.Loc} (hl : W.H.In e (k.own l)) (ho : ¬Odd.NM (k.own l)) (hm : ∀ c w μ m, l ≠ .meet c w μ m) (hi : ¬W.H.IsInit e) (hme : W.H.IsMemOp e) :
    ∃ (t : Thread k) (i j n : Nat) (rc : Rec) (b : Access Loc Empty .thread), (W.runs t)[i]? = some rc ∧ W.H.ev e = .own t (t, i) j (.acc b) ∧ (rc.own[j]?).bind (·[n]?) = some (.acc b) ∧ k.own l ∈ b.fp ∧ Odd.own (line (W.pc t i)).2 = true := by
  have foot : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k t) (W.st t i) rc (W.st t (i + 1)) → Odd.own (line (W.pc t i)).2 = false → ∃ μ, Paired.Fp' Odd.NM (env k t) μ (W.st t i) rc := fun {t i rc} hr hv h => by
    refine Odd.foot W.set hv fun g i0 hc => ?_
    rw [(W.nx hr).fetch] at hc
    rw [show line (W.pc t i) = _ from Option.some.inj hc] at h; exact h
  have hm : ∀ (t : Thread k) μ n, k.own l ∉ [(env k t).meet μ n] := fun t μ n h => by
    rw [env_meet] at h; exact hm _ _ _ _ (Prod.mk.inj (List.mem_singleton.1 h)).2
  rcases mine hl (by rintro i b rfl; exact ho trivial) with ⟨v, h⟩ | ⟨t, -, ⟨i, j, x, hev, hlx⟩ | ⟨i0, b, n0, x0, hev, hlb, h0⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  · obtain ⟨i', n, rc, h1, hr, hx⟩ := own_pos hev
    cases h1
    cases x with
    | acc b =>
      have hl' : k.own l ∈ b.fp := hlx
      refine ⟨t, i, j, n, rc, b, hr, hev, hx, hl', ?_⟩
      by_contra hw
      obtain ⟨μ, -, pre, sync, post, h1, h2, h3, h4⟩ := foot hr (valid_of_ev hev (by simp) hr) (Bool.eq_false_iff.2 hw)
      obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hx
      have h5 := List.mem_of_getElem? h5
      have h6 := List.mem_of_getElem? h6
      have bes : ∀ {sy la}, Paired.Beside' Odd.NM (env k t) μ (W.st t i) sy la (.acc b) → False := fun h => by
        rcases h with h | ⟨-, -, h, -⟩
        · exact ho (h _ hl')
        · rw [h] at hl'; exact hm _ _ _ hl'
      rw [h1] at h5
      rcases List.mem_append.1 h5 with h5 | h5
      · rcases List.mem_append.1 h5 with h5 | h5
        · exact bes (h3 st h5 _ h6)
        · rcases h2 with rfl | ⟨x, ord, told, rfl⟩
          · cases h5
          · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at h5
            rcases h5 with rfl | rfl
            · simp only [List.mem_cons, reduceCtorEq, Ev.acc.injEq, List.not_mem_nil, or_false, false_or] at h6
              subst h6; exact hm _ _ _ hl'
            · simp only [List.mem_singleton, Ev.acc.injEq] at h6
              subst h6; exact hm _ _ _ hl'
      · exact bes (h4 st h5 _ h6)
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hme
  · exfalso
    obtain ⟨t, n, u, j, rc, b0, x, hr, h1, h2, h3, h4, -⟩ := unit_pos hev (.inl ⟨_, hlb⟩)
    have hl' : k.own l ∈ b0.fp := h4 ▸ hlb
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
    have hv : Valid (env k t) (W.st t n) rc (W.st t (n + 1)) := by
      have N := W.nx hr
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h8; simp at h8
    by_cases hw : Odd.own (line (W.pc t n)).2 = true
    · -- a barrier's line starts nothing
      have hu : rc.unit = [] := by
        obtain ⟨_, _, _, _, _, _, h, -⟩ := own_step (W.nx hr) hv hw
        exact meet_unit h
      rw [hu] at h8; simp at h8
    · obtain ⟨μ, h5, -⟩ := foot hr hv (Bool.eq_false_iff.2 hw)
      exact ho (h5 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) _ hl')

/-- Whoever has an event at a place of the launch's is its thread. -/
theorem owner {u : k.Th} {r : k.Th × Nat} {e : W.E} {j : Nat} {y : Ev Loc} (h : W.H.ev e = .own u r j y) {l : Front.Loc} (hl : k.own l ∈ y.fp) : ∃ t : Thread k, u = k.th t := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨i, n, -, -, h4⟩ := Prog.own_name h2 h
  exact Crew.whose W.later h4 hl

/-- **An arrival at a round, or a wait there**: of a thread of the pair, at one of the four lines, in the round of the thread's own count. -/
theorem round_acc {t : Thread k} {r : k.Th × Nat} {e : W.E} {j L n : Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t r j (.acc b)) (hl : k.own (.cround L n) ∈ b.fp) :
    ∃ (i : Nat) (rc : Rec), r = (k.th t, i) ∧ (W.runs t)[i]? = some rc ∧ j = 2 ∧ rc.own[2]? = some [.acc b] ∧ L = ld t.1 ∧ n = (W.st t i).clu / 2 ∧ ((∃ o v, line (W.pc t i) = (none, .cluArrive o) ∧ (W.st t i).clu % 2 = 0 ∧ b = ⟨[k.own (.cround L n)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v⟩) ∨
      ∃ v, line (W.pc t i) = (none, .cluWait) ∧ (W.st t i).clu % 2 = 1 ∧ b = ⟨[k.own (.cround L n)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) := by
  have hin : W.H.In e (k.own (.cround L n)) := (in_own h).2 hl
  obtain ⟨t', i, j', q, rc, b', hr, h1, h2, -, h3⟩ := odd_line (W := W) hin (fun h => h) (fun _ _ _ _ h => by cases h) (not_init_own h) (by unfold Exec.IsMemOp Exec.Reads Exec.Writes; simp only [Exec.acc?, h]; obtain ⟨fp, op⟩ := b; cases op <;> simp [Op.reads, Op.writes, Op.mapR])
  rw [h] at h1; cases h1
  have N := W.nx hr
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨x, told, pick, rest, so, ok, h4, h5⟩ := own_step N hv h3
  rcases meet_stages h4 h2 with h6 | ⟨h6, h7⟩
  · rw [h6, env_meet] at hl; cases List.mem_singleton.1 hl
  have hrd : ∀ m, (env k t).round m = k.own (.cround (ld t.1) m) := fun m => by
    rw [env_round, W.set.clu (W.set.cta t)]
  have one : ∀ {b0 : Access Loc Empty .thread}, rest = [[.acc b0]] → j = 2 ∧ q = 0 ∧ b = b0 ∧ rc.own[2]? = some [.acc b0] := fun {b0} hrs => by
    rw [hrs] at h7
    have h8 : j - 2 = 0 := by rcases hj : j - 2 with _ | m <;> [rfl; (rw [hj] at h7; simp at h7)]
    rw [h8] at h7
    simp only [List.getElem?_cons_zero, Option.bind_some] at h7
    have h9 : q = 0 := by rcases q with _ | q <;> [rfl; simp at h7]
    subst h9
    have hb : b = b0 := by simp at h7; exact h7.symm
    subst hb
    have hj : j = 2 := by omega
    subst hj
    refine ⟨rfl, rfl, rfl, ?_⟩
    obtain ⟨st, h10, h11⟩ := Option.bind_eq_some_iff.1 h2
    rw [h10]
    rcases meet_two h4 with ⟨l2, -, h12⟩ | h12
    · rw [h12, hrs] at h10; simpa [syncEvs] using h10.symm
    · exfalso; rw [h12] at h10; simp at h10
  rcases h5 with ⟨_, _, id, _, _, _, _, _, _, h5⟩ | ⟨o, hl', hc, h5⟩ | ⟨hl', hc, h5⟩
  · exfalso
    rw [h5] at h7
    obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 h7
    have h8 := List.mem_of_getElem? h8
    have h9 := List.mem_of_getElem? h9
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h8
    rcases h8 with rfl | rfl <;> (simp only [List.mem_singleton, Ev.acc.injEq] at h9; subst h9; have hl := hl; rw [show _ = _ from env_bar t id] at hl; cases List.mem_singleton.1 hl)
  · obtain ⟨rfl, rfl, hb, h8⟩ := one h5
    rw [hrd] at hb h8
    have hl2 := hl
    rw [hb] at hl2
    obtain ⟨e1, e2⟩ := Front.Loc.cround.inj (Prod.mk.inj (List.mem_singleton.1 hl2)).2
    refine ⟨i, rc, rfl, hr, rfl, hb ▸ h8, e1, e2, .inl ⟨o, told.own 2, hl', hc, ?_⟩⟩
    rw [hb, e1, e2]
  · obtain ⟨rfl, rfl, hb, h8⟩ := one h5
    rw [hrd, W.set.cluSize] at hb h8
    have hl2 := hl
    rw [hb] at hl2
    obtain ⟨e1, e2⟩ := Front.Loc.cround.inj (Prod.mk.inj (List.mem_singleton.1 hl2)).2
    refine ⟨i, rc, rfl, hr, rfl, hb ▸ h8, e1, e2, .inr ⟨told.own 2, hl', hc, ?_⟩⟩
    rw [hb, e1, e2]

/-- A thread before line 279 never was past it. -/
theorem before242 {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.pc t i < 279 → ∀ j ≤ i, skip (env k t) ≤ j → W.pc t j < 279 := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro _ h j hj _; obtain rfl : j = 0 := by omega
            exact h
  | succ i ih =>
    intro hi h j hj hs
    rcases Nat.lt_or_ge j (i + 1) with h1 | h1
    · refine ih (by omega) ?_ j (by omega) hs
      by_contra h2
      have hl := T.lt_text (i := i) (by omega) (by omega)
      have h3 := List.all_eq_true.1 firsts_after _ (List.mem_range.2 hl)
      rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq, Bool.and_eq_true] at h3
      have h4 := (h3.resolve_left (by change ¬W.pc t i < 279; omega)).2
      rcases T.goes (i := i) (by omega) with h5 | ⟨h5, -⟩
      · have h6 := T.code.cases; change W.pc t (i + 1) = _ at h5; omega
      · have := List.all_eq_true.1 h4 _ h5
        rw [ble_dec, decide_eq_true_eq] at this
        change 279 ≤ W.pc t (i + 1) at this; omega
    · obtain rfl : j = i + 1 := by omega
      exact h

theorem weigh_mono {st : Nat → State} {w : List (Nat × Int)} (h0 : ∀ x ∈ w, 0 ≤ x.2) {i j : Nat} (h : i ≤ j) : weigh st w i ≤ weigh st w j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · rw [weigh_succ]
      have h2 := ih (by omega)
      have h3 : ∀ {w : List (Nat × Int)} {p}, (∀ x ∈ w, 0 ≤ x.2) → 0 ≤ wt w p := by
        intro w p
        induction w with
        | nil => intro _; exact le_rfl
        | cons x w ih =>
          intro h
          obtain ⟨K, a⟩ := x
          have h4 := h _ (List.mem_cons_self ..)
          have h5 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
          simp only [wt]
          cases Nat.beq K p <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      have := h3 (p := (st j).pc) h0; omega

theorem arr_only : ((List.range len).all fun p => match line p with | (_, .cluArrive _) => Nat.beq p 118 || Nat.beq p 277 | (_, .cluWait) => Nat.beq p 119 || Nat.beq p 278 | _ => true) = true := by decide +kernel

/-- **An arrival at a round** is at line 118 or 277, once a thread. -/
theorem round_arr {t : Thread k} {r : k.Th × Nat} {e : W.E} {j L n : Nat} {sm : Strength (Rd × Wr)} {v : Val} (h : W.H.ev e = .own t r j (.acc ⟨[k.own (.cround L n)], .rmw sm .rendezvousArrive none v⟩)) :
    ∃ (i : Nat) (rc : Rec), r = (k.th t, i) ∧ (W.runs t)[i]? = some rc ∧ j = 2 ∧ (∃ y, rc.own[2]? = some [y]) ∧ L = ld t.1 ∧ ((n = 0 ∧ W.pc t i = 118 ∧ sm = .strong (.relaxed, .relaxed) .cluster) ∨ (n = 1 ∧ W.pc t i = 277 ∧ sm = .strong (.relaxed, .release) .cluster)) ∧ weigh (W.st t) clus i = 2 * n := by
  obtain ⟨i, rc, rfl, hr, rfl, h1, h2, h3, ⟨o, v', h4, h5, h6⟩ | ⟨v', -, -, h6⟩⟩ := round_acc h (List.mem_singleton_self _)
  swap
  · cases h6
  have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have hp : W.Past t i := past_of h
  have hpc : W.pc t i = 118 ∨ W.pc t i = 277 := by
    have h7 := List.all_eq_true.1 arr_only _ (List.mem_range.2 ((W.way t).pc_lt hi))
    rw [show line (W.st t i).pc = _ from h4] at h7
    simpa [Nat.beq_eq] using h7
  have hc : W.Clean t i := (dawn_good hi.le hp fun j hj hs => before242 hi.le (by rcases hpc with h | h <;> rw [h] <;> decide) j (by omega) hs).1
  have h7 := clu_at hi.le hc
  have h8 : ∀ {a}, tab [(0, 119, 0), (119, 120, 1), (120, 278, 2), (278, 279, 3)] (W.st t i).pc = some a → weigh (W.st t) clus i = a := fun h => (W.way t).pot clu_pot hi.le (by rcases hpc with h | h <;> rw [show (W.st t i).pc = _ from h] <;> decide) h
  cases h6
  refine ⟨i, rc, rfl, hr, rfl, ⟨_, h1⟩, h2, ?_, by rw [← h7, h3]; omega⟩
  rcases hpc with hpc | hpc
  · have h9 := h8 (a := 0) (by rw [show (W.st t i).pc = 118 from hpc]; decide)
    refine .inl ⟨by rw [h3]; omega, hpc, ?_⟩
    rw [hpc, show line 118 = (none, .cluArrive .relaxed) from rfl] at h4; cases h4; rfl
  · have h9 := h8 (a := 2) (by rw [show (W.st t i).pc = 277 from hpc]; decide)
    refine .inr ⟨by rw [h3]; omega, hpc, ?_⟩
    rw [hpc, show line 277 = (none, .cluArrive .release) from rfl] at h4; cases h4; rfl

theorem round_counted (W : World k C) (L n : Nat) : W.H.Counted (k.own (.cround L n)) := by
  refine ⟨fun w hw hl => ?_, fun e hl hi => ?_⟩
  · obtain ⟨l', v, hw⟩ := hw
    simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hl
    subst hl
    have h0 : k.prog.init (k.own (.cround L n)) = .arrived 0 := by
      change ((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ = _
      rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
    simp [Exec.wv, hw, W.he.initial_value hw, h0, Exec.acc?]
  · rcases mine hl with ⟨v, h⟩ | ⟨t, -, ⟨i, j, y, hev, hy⟩ | ⟨i0, b, n0, x0, hev, hlb, h0⟩⟩
    · exact absurd ⟨_, v, h⟩ hi
    · cases y with
      | acc b =>
        obtain ⟨i, rc, h1, -, rfl, -, -, -, ⟨o, v, -, -, rfl⟩ | ⟨v, -, -, rfl⟩⟩ := round_acc hev hy
        · exact .inl ⟨t, _, _, _, v, hev⟩
        · exact .inr (.inr ⟨t, _, _, _, 1024, v, hev⟩)
      | meet l o ins => exact .inr (.inl ⟨t, _, j, o, ins, by rw [hev, ← List.mem_singleton.1 hy]⟩)
      | _ => cases hy
    · exfalso
      have hm : W.H.IsMemOp e := by unfold Exec.IsMemOp Exec.Reads Exec.Writes; simp only [Exec.acc?, hev]; obtain ⟨fp, op⟩ := b; cases op <;> simp [Op.reads, Op.writes]
      obtain ⟨t, i, j, q, rc, b', -, h, -⟩ := odd_line (W := W) hl (fun h => h) (fun _ _ _ _ h => by cases h) hi hm
      rw [hev] at h; cases h

/-- An arrival at a counted word, up to the one that a wait there reads. -/
theorem _root_.Lachesis.MegaMoeEightGpus.Counted.hear {I : Ids} {E : Type} {G : Exec I E} (ha : G.Admitted) {l : I.Loc} [I.Lone l] (hC : G.Counted l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) {a b z : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hra : G.Arrival l a) (hz : G.Arrival l z) (hrf : G.rf z l b) (hco : a = z ∨ G.co a z) :
    G.Before a b ∧ (G.rel a → G.acq b → G.MorallyStrong a b → G.Sync a b) := by
  have hd : G.Before z b := .single (.inr (.inr ⟨l, hrf⟩))
  refine ⟨hco.elim (fun h => h ▸ hd) fun h => .trans (Warp.arrive_before ha hC hA a ((hA a).2 hra) z ((hA z).2 hz) h) hd, fun hr hq hms => ?_⟩
  have hfp : G.CountedFp [l] A := Exec.CountedFp.of_word ha (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
    obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
    exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hne : a ≠ b := by rintro rfl; obtain ⟨_, _, _, _, _, he⟩ := hra; rw [he] at hb; cases hb
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun _ => hC.one (ha.wf.rf_wf _ _ _ hrf).2.2.2, hz'⟩
  have hobs : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 hra) z ((hA z).2 hz) hco) hhop
  exact Exec.Sync.of_obs (.inr ⟨hobs, hms⟩) hr (Exec.heads_own hb rfl (by simp [Op.query])) hq hms hne

/-- **At a returned wait of a round, every thread of the pair has come to it.** -/
theorem round_all {b : W.E} {t u : Thread k} {j L n : Nat} {s : Strength Rd} {v : Val} {r1 : k.Th × Nat} (hb : W.H.ev b = .own t r1 j (.acc ⟨[k.own (.cround L n)], .read s (.wait (.reached 1024)) v⟩)) (hu : ld u.1 = L) :
    ∃ (a : W.E) (i' : Nat) (sm : Strength (Rd × Wr)) (v' : Val), W.H.ev a = .own u (u, i') 2 (.acc ⟨[k.own (.cround L n)], .rmw sm .rendezvousArrive none v'⟩) ∧ W.H.Before a b ∧ (W.H.rel a → W.H.acq b → W.H.MorallyStrong a b → W.H.Sync a b) := by
  classical
  have hC := round_counted W L n
  let A := (Exec.Counted.finite W.he (k.own (.cround L n))).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (k.own (.cround L n)) a := by simp [A]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source W.ha hA (by decide) hb
  let S := insert z (A.filter (W.H.co · z))
  have hz0 : z ∉ A.filter (W.H.co · z) := fun h => W.ha.wf.co_irrefl z (Finset.mem_filter.1 h).2
  have hS : 1024 ≤ S.card := by unfold S; rwa [Finset.card_insert_of_notMem hz0]
  have hco : ∀ a ∈ S, a ∈ A ∧ (a = z ∨ W.H.co a z) := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact ⟨hz, .inl rfl⟩
    · exact ⟨(Finset.mem_filter.1 h).1, .inr (Finset.mem_filter.1 h).2⟩
  have what : ∀ a ∈ S, ∃ (u : Thread k) (i' : Nat) (v' : Val) (sm : Strength (Rd × Wr)) (rc : Rec), W.H.ev a = .own u (u, i') 2 (.acc ⟨[k.own (.cround L n)], .rmw sm .rendezvousArrive none v'⟩) ∧ (W.runs u)[i']? = some rc ∧ (∃ y, rc.own[2]? = some [y]) ∧ L = ld u.1 ∧
      (n = 0 ∧ W.pc u i' = 118 ∨ n = 1 ∧ W.pc u i' = 277) ∧ weigh (W.st u) clus i' = 2 * n := fun a ha => by
    obtain ⟨u, r1, k2, s', v', he⟩ := (hA a).1 (hco a ha).1
    obtain ⟨u, rfl⟩ : ∃ t : Thread k, u = k.th t := owner he (List.mem_singleton_self _)
    obtain ⟨i', rc, rfl, hr, rfl, h1, h2, h3, h4⟩ := round_arr he
    exact ⟨u, i', v', s', rc, he, hr, h1, h2, h3.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩), h4⟩
  let code (u : Thread k) : Fin 1024 := ⟨u.1.val % 2 * 512 + u.2.val, by have := W.set.tid u; omega⟩
  let R : Fin 1024 → Prop := fun q => ∃ a ∈ S, ∃ (u : Thread k) (i' k2 : Nat) (y : Ev Loc), ld u.1 = L ∧ W.H.ev a = .own u (u, i') k2 y ∧ code u = q
  have cinj {u u' : Thread k} (h1 : ld u.1 = L) (h2 : ld u'.1 = L) (h : code u = code u') : u = u' := by
    have h3 := congrArg Fin.val h
    have := W.set.tid u; have := W.set.tid u'
    simp only [code] at h3
    unfold ld at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hR : 1024 ≤ (Finset.univ.filter R).card := by
    refine hS.trans ?_
    refine Finset.card_le_card_of_forall_subsingleton (fun a q => ∃ (u : Thread k) (i' k2 : Nat) (y : Ev Loc), ld u.1 = L ∧ W.H.ev a = .own u (u, i') k2 y ∧ code u = q) ?_ ?_
    · intro a ha
      obtain ⟨u, i', v', sm, rc, h1, -, -, h2, -⟩ := what a ha
      exact ⟨code u, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, u, i', _, _, h2.symm, h1, rfl⟩, u, i', _, _, h2.symm, h1, rfl⟩
    · rintro q - a ⟨ha, u, j1, _, _, hu, he, hq⟩ a' ⟨ha', u', j2, _, _, hu', he', hq'⟩
      obtain rfl := cinj hu hu' (hq.trans hq'.symm)
      obtain ⟨u1, i1, v1, s1, rc1, h1, h2, ⟨y1, h3⟩, -, h4, h5⟩ := what a ha
      obtain ⟨u2, i2, v2, s2, rc2, h1', h2', ⟨y2, h3'⟩, -, h4', h5'⟩ := what a' ha'
      rw [he] at h1; cases h1
      rw [he'] at h1'; cases h1'
      have same : j1 = j2 := by
        have step : ∀ {i1 i2 : Nat}, i1 < i2 → i2 < (W.runs u).length → (n = 0 ∧ W.pc u i1 = 118 ∨ n = 1 ∧ W.pc u i1 = 277) → weigh (W.st u) clus i1 = 2 * n → weigh (W.st u) clus i2 = 2 * n → False := fun {i1 i2} hlt _ hp e1 e2 => by
          have := weigh_mono (st := W.st u) (w := clus) (by decide) (i := i1 + 1) (j := i2) hlt
          rw [weigh_succ, e1, e2] at this
          have h9 : wt clus (W.st u i1).pc = 1 := by
            rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [show (W.st u i1).pc = _ from h] <;> decide
          omega
        rcases Nat.lt_trichotomy j1 j2 with h | h | h
        · exact (step h (List.getElem?_eq_some_iff.1 h2').1 h4 h5 h5').elim
        · exact h
        · exact (step h (List.getElem?_eq_some_iff.1 h2).1 h4' h5' h5).elim
      subst same
      exact own_one h2 h3 he he'
  have hall : R (code u) := by
    have h := Finset.eq_univ_of_card (Finset.univ.filter R) (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin 1024).le.trans hR))
    have : code u ∈ Finset.univ.filter R := by rw [h]; exact Finset.mem_univ _
    exact (Finset.mem_filter.1 this).2
  obtain ⟨a, haS, u', i', k2, y, hu', hev, hcode⟩ := hall
  obtain rfl := cinj hu' hu hcode
  obtain ⟨u2, i2, v2, sm, rc, h2, -⟩ := what a haS
  rw [h2] at hev; cases hev
  obtain ⟨h5, h6⟩ := Counted.hear W.ha hC hA hb ⟨_, _, _, _, _, h2⟩ ((hA z).1 hz) hrf (hco a haS).2
  exact ⟨a, _, sm, v2, h2, h5, h6⟩
end World
end Lachesis.MegaMoeEightGpus
