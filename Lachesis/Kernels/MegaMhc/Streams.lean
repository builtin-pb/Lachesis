import Kernels.MegaMhc.Adders
import Kernels.MegaMhc.Stopped
import Kernels.MegaMoeEightGpus.OrderCause

/-! # One launch after another

A launch waits for every earlier one, at its start or, for one still in flight, at its `griddepcontrol.wait`, before it counts or registers. So each thread of a launch before has ended (`Ways.ended`), with all of its additions made (`Ways.left_there`), and all that it did comes in causality before what this launch does past that wait (`Ways.after`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- Which wait for other launches a line is. -/
def awaits : Instr Nat → Option AsyncWait
  | .asyncWait .start => some .start
  | .asyncWait .grid => some .grid
  | _ => none
set_option maxRecDepth 100000 in
theorem awaits_wait : (Tag.wait.log.items.any fun it => it.on.isNone && decide (awaits (lines it.pc).2 = some .start)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem awaits_first : ((List.range 5).all fun w => [true, false].all fun el => (Tag.first w el).log.items.any fun it => it.on.isNone && decide (awaits (lines it.pc).2 = some .grid)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exits_only : (Tag.all.all fun t => t.log.items.all fun it => match (lines it.pc).2 with | .exit => decide (t = .exit) | _ => true) = true := by decide +kernel

/-- Every line that counts is before the thread's last turn is over. -/
theorem Who.Told.turn {u : Who} {a : Spot} {j o : Nat} {c : Which} (h : u.Told a j o c) : 2 ≤ j ∧ j < 7 + u.turns := by
  cases h with
  | toNorm s h hw | toMix s h hw => unfold turns; simp only [hw]; norm_num; omega
  | _ => omega

/-- An exit is made by the line that exits. -/
theorem exit_line {e : Env Nat Loc} (hn : e.NoCancel) {s u : State} (h : Next e s ⟨[[.exit]], []⟩ u) : ∃ g, e.code[s.pc]? = some (g, .exit) := by
  rcases h with v | h
  · unfold Valid at v
    split at v
    · rename_i g i hl
      obtain ⟨_, _, v⟩ := v
      by_cases he : i = .exit
      · exact ⟨g, he ▸ hl⟩
      · have := step_common (fun a mb cm e => hn g a mb cm (e ▸ List.mem_of_getElem? hl)) he v [.exit] (by simp) .exit (by simp)
        simp at this
    · exact v.elim
  · exfalso
    generalize hr : (⟨[[.exit]], []⟩ : StepOut Loc) = r at h
    cases h with
    | error => simp [StepOut.fail] at hr
    | unset _ _ _ d _ =>
      have := congrArg (fun r : StepOut Loc => r.own.getLast?) hr
      simp [StepOut.fail] at this

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The step at which a thread is past its waits for other launches. -/
noncomputable def Ways.clear (u : Threads S) : Nat := W.base u (2 - (W.who u).skip)

theorem Ways.waits {u v : Threads S} (hv : v.1.val < u.1.val) {e : X.E} {i k : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) (hi : W.clear u ≤ i) :
    ∃ w i' d, X.H.ev w = .own u (u, i') 0 (.asyncWait d) ∧ (d = .start ∨ d = .grid) ∧ X.H.WaitsFor w v ∧ i' < i := by
  have hs : (W.who u).skip = 0 := by unfold Who.skip; rw [W.isLate, ite_eq_left (by simp; omega)]
  have hi : W.base u 2 ≤ i := by unfold Ways.clear at hi; rwa [hs] at hi
  have hh := Run.here he
  obtain ⟨r, -, hr, -⟩ := Run.own_pos he
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  -- a wait's event
  have wait : ∀ {j : Nat} {x : Tag × Spot} {d : AsyncWait}, j < 2 → W.tag u j = some x → (x.1.log.items.any fun it => it.on.isNone && decide (awaits (lines it.pc).2 = some d)) = true → ∃ w i', X.H.ev w = .own u (u, i') 0 (.asyncWait d) ∧ i' < i := by
    intro j x d hj hx h
    obtain ⟨it, hit, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u hx)
    have h1 := ((walk_o hf).2 it hit).2
    have h2 := W.base_next u hx
    have h3 : W.base u (j + 1) ≤ W.base u 2 := Route.base_mono _ hj
    have h4 : W.base u j + it.o < i := by change it.o < x.1.log.len at h1; omega
    have h5 : W.base u j + it.o < (X.all u).length := by omega
    have I := (W.leg u hx (m := it.o) (by omega) (W.paid u _ h5.le (hh.mono h4.le))).item it hit le_rfl h5
    have A := I.at_ (W.coded u) ((W.tape u).next (List.getElem?_eq_getElem h5)) h.1
    have h6 := h.2
    generalize (lines it.pc).2 = l at A h6
    unfold awaits at h6
    split at h6 <;> cases h6
    all_goals
      have R := A.asyncWait
      obtain ⟨w, hw⟩ := hh _ h4 0 0 (.asyncWait _) (by unfold ownAt; rw [List.getElem?_eq_getElem h5, R]; rfl)
      exact ⟨w, _, hw, h4⟩
  have t0 : W.tag u 0 = some (.wait, (W.who u).start) := by unfold Guide.tag; rw [hs]; rfl
  have t1 : W.tag u 1 = some (.first (min (W.who u).w 4) (if (W.who u).w < 3 then (W.who u).el else true), (W.who u).start) := by unfold Guide.tag; rw [hs]; rfl
  rcases (X.hosted.before u.1).1 _ hv with h | h
  · obtain ⟨w, i', hw, lt⟩ := wait (by omega) t0 awaits_wait
    refine ⟨w, i', _, hw, .inl rfl, ⟨u, by simp [Exec.thOf, hw], .inl ⟨⟨_, _, _, hw⟩, ?_⟩⟩, lt⟩
    change X.H.launchOf v ∈ S.host.prereqs (X.H.launchOf u)
    rw [X.launch, X.launch]; exact h
  · obtain ⟨w, i', hw, lt⟩ := wait (by omega) t1 (List.all_eq_true.1 (List.all_eq_true.1 awaits_first _ (List.mem_range.2 (by omega))) _ (by cases (if (W.who u).w < 3 then (W.who u).el else true) <;> simp))
    refine ⟨w, i', _, hw, .inr rfl, ⟨u, by simp [Exec.thOf, hw], .inr ⟨⟨_, _, _, hw⟩, ?_⟩⟩, lt⟩
    change X.H.launchOf v ∈ S.host.inFlight (X.H.launchOf u)
    rw [X.launch, X.launch]; exact h

theorem Run.no_request {e : X.E} {t : Threads S} {q k r} : X.H.ev e ≠ .own t q k (.issue (.tryCancel r)) := fun h => by
  obtain ⟨name, _, h2⟩ := X.named
  obtain ⟨n, m, rfl, -, hm⟩ := Prog.own_name h2 h
  simp only [ownAt, Option.bind_eq_some_iff] at hm
  obtain ⟨rc, h1, st, h2, h3⟩ := hm
  obtain ⟨z, hz⟩ := X.issues t
  obtain ⟨_, _, -, h4, -⟩ := issues_at hz h1
  exact (h4.noCancel (Run.no_cancel X.hosted t)) st (List.mem_of_getElem? h2) r (List.mem_of_getElem? h3)

/-- **A launch past its waits has every earlier one ended.** -/
theorem Ways.ended {u v : Threads S} (hv : v.1.val < u.1.val) {e : X.E} {i k : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) (hi : W.clear u ≤ i) : X.Left v := by
  obtain ⟨w, i', d, hw, -, h, -⟩ := W.waits hv he hi
  obtain ⟨x, -, ⟨r, q, hx⟩ | ⟨_, _, _, _, hx, -⟩⟩ := X.ha.gridsEnded.1 w v h
  · obtain ⟨name, _, h2⟩ := X.named
    obtain ⟨n, m, rfl, -, -⟩ := Prog.own_name h2 hx
    exact ⟨x, n, q, hx⟩
  · exact (Run.no_request hx).elim

/-- **What a thread that has ended counts, it has counted.** -/
theorem Ways.left_there {u : Threads S} (h : X.Left u) {j : Nat} {a : Spot} {o : Nat} {c : Which} (hc : W.Counting u j a o c) :
    ∃ e, W.Fills u.1.val (c.word (W.who u) a) ((W.who u).seat a c) e ∧ X.From e u (W.base u j + o) := by
  obtain ⟨x, n, q, hx⟩ := h
  obtain ⟨j', y, hy, it, hit, hn, I⟩ := W.of_event u hx
  obtain ⟨r, m, hr, hz⟩ := Run.own_pos hx
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  suffices j < j' by
    obtain ⟨t, ht, -, ho⟩ := hc.within
    have h1 := W.base_next u ht
    have h2 : W.base u (j + 1) ≤ W.base u j' := Route.base_mono _ this
    exact hc.there (by change o < _ at ho; simp only at h1; omega) ((Run.here hx).mono (by simp only at h1; omega))
  have he : y.1 = .exit := by
    have hr := (Run.all_there hx).2.2
    obtain ⟨g, hc⟩ := exit_line (Run.no_cancel X.hosted u) ((W.tape u).next hr)
    have h1 := (W.coded u _ _ hc).1
    rw [I.pc] at h1
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 exits_only _ (Tag.mem_all _ (W.tag_ok u hy))) it hit
    rw [← h1] at h2
    exact of_decide_eq_true h2
  have h1 := (Who.at_of (W.fits u).w hy)
  obtain ⟨t', a'⟩ := y
  dsimp only at he; subst he
  have := hc.told.turn.2
  have h2 : 7 + (W.who u).turns ≤ j' + (W.who u).skip := h1.1
  omega

theorem Run.launchAt {e : X.E} {u : Threads S} (h : X.H.thOf e = some u) (far : ∀ i a, X.H.ev e = .unit i a → ∀ l ∈ a.fp, X.H.space l ≠ .shared) : X.H.launchAt e = u.1.val := by
  rw [← X.launch u]
  unfold Exec.launchAt Exec.launchOf Exec.cluOf Exec.ctaOf
  rw [h]
  cases he : X.H.ev e with
  | unit i a =>
    have : a.fp.find? (X.H.space · = .shared) = none := List.find?_eq_none.2 fun l hl => by simpa using far i a he l hl
    simp only [this, Option.map_none, Option.getD_none]
  | init l v => simp [Exec.thOf, he] at h
  | own => rfl

/-- **What an earlier launch did comes before** what a later one does past its waits. -/
theorem Ways.after {u v : Threads S} (hv : v.1.val < u.1.val) {a b : X.E} (ha : X.H.thOf a = some v) {i : Nat} (hb : X.From b u i) (hi : W.clear u ≤ i) (plain : X.H.Plain b) (gen : X.H.proxy b = .generic) (far : ∀ i a, X.H.ev b = .unit i a → ∀ l ∈ a.fp, X.H.space l ≠ .shared) : a ≠ b ∧ X.H.Cause a b := by
  obtain ⟨i0, k, z, h0⟩ := hb.step
  obtain ⟨w, i', d, hw, hd, h, lt⟩ := W.waits hv h0 hi
  have po : ∀ {e : X.E} {k z}, X.H.ev e = .own u (u, i) k z → X.H.po w e := fun he => Guide.po_of hw he (.inl lt)
  have la : X.H.Later w b := by
    rcases hb with ⟨k, z, h⟩ | ⟨i1, b', z, h, h1⟩
    · exact .inl (po h)
    · exact .inr ⟨i1, by simp [Exec.issueOf, h], po h1⟩
  refine ⟨?_, ?_⟩
  · rintro rfl
    have := ha.symm.trans hb.thread
    cases this; exact Nat.lt_irrefl _ hv
  · refine AfterGrid.visible ⟨v, ha, h⟩ (la.path (Awaits.plain ⟨_, _, _, _, hw, hd⟩) plain).to_reflTransGen ?_ (by simp [gen])
    exact (Run.launchAt (u := u) (by simp [Exec.thOf, hw]) (by simp [hw])).trans (Run.launchAt hb.thread far).symm
end
end Lachesis.MegaMhc
