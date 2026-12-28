import Kernels.Llama4RoutingNext.Host
import Proofs.Kit.Warp.Count
import Proofs.Kit.Warp.Protect
import Proofs.Kit.Phased
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # The CTA barrier's word

Every barrier of the kernel is `bar.sync 0`, so its word is one history of rounds in any runs of the threads, stopped or astray.
-/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {runs : Thread k → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {s z : TState Reg} {r : StepOut Loc}

def plain : Instr Reg → Bool
  | .ld .. | .ldNc .. | .st .. | .alu .. | .unpack .. | .bra .. | .exit | .shfl .. | .elect .. | .atom .. | .fence _ => true
  | _ => false

theorem barrier_lines (h : Setup k d) : ∀ gi ∈ d.body, gi = (none, .bar (.imm 0) (.imm 0) .sync) ∨ plain gi.2 = true := by
  have : ((List.range 2919).map line).all (fun gi => decide (gi = (none, .bar (.imm 0) (.imm 0) .sync)) || plain gi.2) = true := by decide +kernel
  rw [← h.dec.body, List.all_eq_true] at this
  intro gi hg
  simpa using this gi hg

def Away (r : StepOut Loc) : Prop := r.unit = [] ∧ r.isBar = false ∧ ∀ st ∈ r.own, ∀ x ∈ st, ∀ c b, Loc.bar c b ∉ x.fp

private theorem warp_away {i : Instr Reg} {x : Nat} {told : Told} {pick : Pick} {so : Option (TState Reg)}
    (h : meetStep (env k d t) s i x false told pick [] so = some (r, z)) : Away r := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h <;> split at h <;> cases h <;> simp [Away, StepOut.isBar, StepOut.fail, syncEvs, meetEv, Ev.fp, Warp.env_meet]

private theorem no_bar {sp k' n a fps} (h : (k.env d t.1 t.2).elems sp k' n a = some fps) {fp : List Loc} (hf : fp ∈ fps)
    (c : Nat) (b : BarId) : Loc.bar c b ∉ fp := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨_, _, hi⟩ := mapM_mem hs _ hf
  intro h
  obtain ⟨_, _, hl⟩ := mapM_mem hi _ h
  exact (Realizable.Layout.locate hl).not_bar

private theorem no_bar1 {sp al n a fp} (h : (k.env d t.1 t.2).bytes sp al n a = some fp) (c : Nat) (b : BarId) : Loc.bar c b ∉ fp := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, hi⟩ := h
  intro h
  obtain ⟨_, _, hl⟩ := mapM_mem hi _ h
  exact (Realizable.Layout.locate hl).not_bar

private theorem elems_away {sp k' n a fps} {xs : List (Ev Loc)} (h : (k.env d t.1 t.2).elems sp k' n a = some fps) (hx : ∀ x ∈ xs, x.fp ∈ fps) : Away ⟨[xs], []⟩ := by
  refine ⟨rfl, by simp [StepOut.isBar], fun st hs x hm c b => ?_⟩
  obtain rfl := List.mem_singleton.1 hs
  exact no_bar h (hx x hm) c b

private theorem plain_away {i : Instr Reg} {told : Told} {pick : Pick} (hi : plain i)
    (h : Instr.step (env k d t) s told pick i = some (r, z)) : Away r := by
  cases i <;> try cases hi
  case ld | ldNc =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, he, rfl, _⟩ := h
    refine elems_away he fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact List.fst_mem_of_mem_zipIdx hp
  case st =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, he, _, _, rfl, _⟩ := h
    refine elems_away he fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (List.of_mem_zip hp).1
  case atom =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, he, _, _, _, _, rfl, _⟩ := h
    refine ⟨rfl, by simp [StepOut.isBar], ?_⟩
    simp only [List.mem_singleton, forall_eq, Ev.fp]
    exact no_bar1 he
  case shfl =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    exact warp_away h
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    exact warp_away h
  all_goals
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    try cases_type* Exists And
    try subst_vars
    simp [Away, StepOut.isBar, Ev.fp]

theorem step_shape (h : Setup k d) (hv : Valid (env k d t) s r z) :
    Away r ∨ ∃ ins u0 w0 u w, r = barRec (env k d t) s.meets s.pc ins u0 w0 u w := by
  obtain ⟨g, i, hi, hF⟩ := Warp.stepFacts hv
  rcases barrier_lines h (g, i) (List.mem_of_getElem? hi) with hb | hb
  · rw [hb] at hi
    rcases barSync_step hi rfl hv with ⟨ins, u0, w0, u, w, -, hr, rfl⟩ | ⟨ins, -, rfl, -⟩
    · exact .inr ⟨_, _, _, _, _, hr⟩
    · exact .inl ⟨rfl, rfl, by simp [badRec, Ev.fp, Warp.env_meet]⟩
  · unfold Valid at hv
    rw [hi] at hv
    rcases post_of_step hv with ⟨-, _, _, h⟩ | ⟨-, rfl, -⟩
    · exact .inl (plain_away hb h)
    · exact .inl ⟨rfl, rfl, by simp⟩

/-- No step starts a unit. -/
theorem no_unit (h : Setup k d) (hv : Valid (env k d t) s r z) : r.unit = [] := by
  rcases step_shape h hv with ⟨h, -⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact h
  · rfl

theorem no_units (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) :
    ∀ t (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [] := by
  intro t i r hi
  obtain ⟨_, hr⟩ := hr t
  obtain ⟨_, _, hv⟩ := Warp.valid_at hr hi
  exact no_unit h hv

theorem no_line (h : Setup k d) (p : Instr Reg → Bool) (hp : ((List.range 2919).map line).all (fun gi => p gi.2) = true) : ∀ g i, (g, i) ∈ d.body → p i = true := by
  intro g i hg
  rw [h.dec.body] at hg
  exact (List.all_eq_true.1 hp) _ hg

theorem noCancel (h : Setup k d) : ∀ t, ((k.prog d).env t).NoCancel := by
  intro t g a mb cm hm
  have := no_line h (fun i => !(i matches .tryCancel ..)) (by decide +kernel) g _ hm
  simp at this

theorem weight_one (h : Setup k d) (t : Thread k) : weight (env k d t) = 1 := by simp [weight, h.peers t]
theorem cta_size (h : Setup k d) (t : Thread k) : (env k d t).ctaSize = 128 := by
  change 32 * ((k.nthreads + 31) / 32) = 128
  rw [h.nthreads]

/-- An event's place in its record tells it from the others. -/
theorem ev_place (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (he : (k.prog d).Executes runs G) :
    ∃ pl : E → Nat, ∀ e t r k' x, G.ev e = .own t r k' x → ∃ i, r = (t, i) ∧ ownAt runs t i k' (pl e) = some x ∧
      ∀ e' y, G.ev e' = .own t (t, i) k' y → pl e = pl e' → e = e' := by
  obtain ⟨name, hinj, _, hn, -⟩ := id he
  have key : ∀ e t r k' x, G.ev e = .own t r k' x → ∃ i j, r = (t, i) ∧ name e = .own t i k' j ∧ ownAt runs t i k' j = some x := by
    intro e t r k' x hev
    rcases Prog.name_cases hn (no_units h hr) e with ⟨_, _, he⟩ | ⟨t', i, k'', j, x', hname, hx, he⟩
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he; exact ⟨i, j, rfl, hname, hx⟩
  refine ⟨fun e => match name e with | .own _ _ _ j => j | _ => 0, fun e t r k' x hev => ?_⟩
  obtain ⟨i, j, rfl, hne, hx⟩ := key e t r k' x hev
  refine ⟨i, rfl, by simpa [hne] using hx, fun e' y hev' hp => ?_⟩
  obtain ⟨i', j', hi, hne', -⟩ := key e' t _ k' y hev'
  cases hi
  simp only [hne, hne'] at hp
  exact hinj (by rw [hne, hne', hp])

/-- An event at a barrier word is its CTA's barrier record's arrival or wait. -/
theorem bar_events (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (he : (k.prog d).Executes runs G)
    {e : E} {c : Nat} {b : BarId} (hi : ¬G.IsInit e) (hl : G.In e (.bar c b)) :
    ∃ (t : Thread k) (i : Nat) (m p : Nat) (ins : Offers) (u0 w0 u w : Val), t.1.val = c ∧ b = 0 ∧ (runs t)[i]? = some (barRec (env k d t) m p ins u0 w0 u w) ∧
      (G.ev e = .own t (t, i) 2 (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 128 1) none u⟩) ∨
        G.ev e = .own t (t, i) 3 (.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)) := by
  obtain ⟨_, _, _, hn, -⟩ := id he
  rcases Prog.name_cases hn (no_units h hr) e with ⟨_, _, he⟩ | ⟨t, i, k', j, x, hname, hx, he⟩
  · exact absurd ⟨_, _, he⟩ hi
  have hl' : Loc.bar c b ∈ x.fp := by simpa [Exec.In, Exec.fp, he] using hl
  obtain ⟨r, hri, hj⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨s, hs⟩ := hr t
  obtain ⟨s0, s1, hv⟩ := Warp.valid_at hs hri
  obtain ⟨st, hst, hj⟩ := Warp.bind_getElem_mem hj
  rcases step_shape h hv with ha | ⟨ins, u0, w0, u, w, rfl⟩
  · exact (ha.2.2 st (List.mem_of_getElem? hst) x (List.mem_of_getElem? hj) c b hl').elim
  rcases k' with _ | _ | _ | _ | k' <;> simp [barRec] at hst <;> subst hst <;>
    rcases j with _ | _ | j <;> simp at hj <;> subst hj <;>
    simp [Ev.fp, Warp.env_meet, Warp.env_bar] at hl'
  · obtain ⟨rfl, rfl⟩ := hl'
    rw [weight_one h, cta_size h, Warp.env_bar] at he
    exact ⟨t, i, _, _, _, _, _, _, _, rfl, rfl, hri, .inl he⟩
  · obtain ⟨rfl, rfl⟩ := hl'
    exact ⟨t, i, _, _, _, _, _, _, _, rfl, rfl, hri, .inr he⟩

open Classical in
/-- **The barrier's word**, an arrival's round the barriers before it. -/
theorem bar_word (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (he : (k.prog d).Executes runs G) (c : Fin k.nctas) :
    G.BarWord (.bar c 0) c 0 128 (fun _ => 1) (round runs G) := by
  have hct (t : Thread k) : G.cta t = t.1 := by obtain ⟨_, _, _, _, _, hcta, -⟩ := id he; rw [hcta]; rfl
  have arr {t : Thread k} {a : E} (ha : G.Arrives (.bar c 0) 0 128 1 t a) :
      ∃ i m p ins u0 w0 u w, t.1.val = c ∧ (runs t)[i]? = some (barRec (env k d t) m p ins u0 w0 u w) ∧ round runs G a = rnd (runs t) i ∧
        G.ev a = .own t (t, i) 2 (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 128 1) none u⟩) := by
    obtain ⟨-, -, hl, hi⟩ := Exec.BarWord.arr_ev ha
    obtain ⟨r, k', v, hev⟩ := ha
    obtain ⟨t', i, m, p, ins, u0, w0, u, w, ht, -, hri, h2 | h3⟩ := bar_events h hr he hi hl
    · have := hev.symm.trans h2
      simp only [Event.own.injEq] at this
      obtain ⟨rfl, -, -, -⟩ := this
      exact ⟨i, m, p, ins, u0, w0, u, w, ht, hri, by simp [round, h2], h2⟩
    · have := hev.symm.trans h3; simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => Nat.zero_lt_one, ?_⟩
  · rintro a ⟨l, v, ha⟩ hl
    have : Loc.bar c 0 = l := by simpa [Exec.In, Exec.fp, ha] using hl
    subst this
    simp [Exec.wv, ha, he.initial_value ha, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    obtain ⟨t, i, m, p, ins, u0, w0, u, w, ht, -, hri, h2 | h3⟩ := bar_events h hr he hi hl
    · exact ⟨t, (hct t).trans ht, .inl ⟨_, _, _, h2⟩⟩
    · exact ⟨t, (hct t).trans ht, .inr ⟨_, _, _, _, h3⟩⟩
  · refine ⟨(Finset.univ.sup fun t => (runs t).length) + 1, fun t a ha => ?_⟩
    obtain ⟨i, _, _, _, _, _, _, _, -, hri, hrd, -⟩ := arr ha
    have h1 : rnd (runs t) i ≤ i := (List.length_filter_le _ _).trans (by simp)
    have h2 := (List.getElem?_eq_some_iff.1 hri).1
    have h3 : (runs t).length ≤ Finset.univ.sup fun t => (runs t).length := Finset.le_sup (f := fun t => (runs t).length) (Finset.mem_univ t)
    omega
  · intro t a a' ha ha' hrd
    obtain ⟨i, _, _, _, _, _, _, _, -, hri, h1, hev⟩ := arr ha
    obtain ⟨i', _, _, _, _, _, _, _, -, hri', h1', hev'⟩ := arr ha'
    obtain rfl := Phased.bar_unique hri hri' (Phased.launch_bar _ _ _ _ _ _ _ _ _) (Phased.launch_bar _ _ _ _ _ _ _ _ _) (h1.symm.trans (hrd.trans h1'))
    obtain ⟨pl, hp⟩ := ev_place h hr he
    obtain ⟨_, e1, h2, h3⟩ := hp _ _ _ _ _ hev
    obtain ⟨_, e2, h2', -⟩ := hp _ _ _ _ _ hev'
    cases e1; cases e2
    refine h3 _ _ hev' ?_
    have one {j x} (hx : ownAt runs t i 2 j = some x) : j = 0 := by
      simp only [ownAt, hri, barRec, Option.bind_some] at hx
      rcases j with _ | j
      · rfl
      · simp at hx
    rw [one h2, one h2']
  · intro t a ha hpos
    obtain ⟨i, _, _, _, _, _, _, _, htc, hri, h1, hev⟩ := arr ha
    obtain ⟨j, hj, r, hrj, hb, hrd⟩ := Phased.bar_of_lt (rs := runs t) (i := i) (m := rnd (runs t) i - 1) (by omega)
    obtain ⟨s, hs⟩ := hr t
    obtain ⟨s0, s1, hv⟩ := Warp.valid_at hs hrj
    rcases step_shape h hv with ha | ⟨ins, u0, w0, u, w, rfl⟩
    · rw [ha.2.1] at hb; cases hb
    have e2 : ownAt runs t j 2 0 = some (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 128 1) none u⟩) := by
      simp [ownAt, hrj, barRec, weight_one h, cta_size h, Warp.env_bar, htc]
    have e3 : ownAt runs t j 3 0 = some (.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
      simp [ownAt, hrj, barRec, Warp.env_bar, htc]
    obtain ⟨a', ha'⟩ := he.own_event e2
    obtain ⟨b, hb'⟩ := he.own_event e3
    have hv : G.rv a' = u := by simp [Exec.rv, Exec.acc?, ha', Op.rv?]
    refine ⟨a', b, ⟨_, _, _, ha'⟩, ?_, ⟨_, _, _, by rw [hv]; exact hb'⟩, (he.access_order ha' hb' (.inr ⟨rfl, by decide⟩)).1, (he.access_order hb' hev (.inl hj)).1⟩
    rw [h1, show round runs G a' = rnd (runs t) j by simp [round, ha']]; omega
  · have hsum : ∑ _ : Fin k.nthreads, (1 : Nat) = 128 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h.nthreads]; rfl
    refine Eq.trans ?_ hsum
    have mem t := @Finset.mem_filter _ (G.cta · = (c : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (c, q)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => (mem _).2 ⟨Finset.mem_univ _, hct _⟩) (fun t ht => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    have ht := ((mem _).1 ht).2
    rw [hct] at ht
    exact Prod.ext (Fin.ext ht.symm) rfl

/-- The barrier's word is well used in every admitted execution. -/
theorem protect_bar (h : Setup k d) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs G) (ha : G.Admitted) (c : Fin k.nctas) :
    G.Protected (.bar c 0) ((k.prog d).Complete runs) := by
  have hw := bar_word h hr.1 he c
  have reads {e : E} (hi : ¬G.IsInit e) (hl : G.In e (.bar c 0)) : G.Reads e ∧ G.obj e := by
    obtain ⟨_, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hw.acc e hl hi <;>
      simp [Exec.Reads, Exec.obj, Exec.acc?, h, Op.reads, Op.obj, Upd.obj, Cond.obj]
  refine .resource (by rw [he.space]; rfl) (fun _ hi hl => reads hi hl)
    (fun _ _ hi hj hl hm => hw.atomic hl hm hi hj) ?_ ?_
  · intro e hi hl op hop
    obtain ⟨s, hs, hc⟩ := hw.rv_bar ha (reads hi hl).1 hl
    obtain ⟨_, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hw.acc e hl hi <;>
      simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq, Op.mapR] at hop <;>
      subst hop <;> simp [Exec.rv, h, Op.rv?, Exec.acc?] at hs <;> subst hs
    · rcases hc with hc | hc <;> simp [Op.defined, Upd.eval, BarState.arrive, hc]
    · simp [Op.defined, Cond.eval]
  · intro _ e h _ hl _
    obtain ⟨_, hv, _⟩ := hw.wv_bar ha h hl
    rw [hv]
    rfl

end Lachesis.Llama4RoutingNext
