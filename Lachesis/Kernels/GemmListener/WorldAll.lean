import Kernels.GemmListener.WorldEnds

/-! # Every admitted execution is a `World`'s, and so is what is done in a stall -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded}

theorem whole (h : Setup k d) {runs : Thread k → List Rec} (hr : (k.prog d).Issued runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted) :
    ∃ W : World k d E, W.Right ∧ W.runs = runs ∧ W.H = G ∧ ((k.prog d).Complete runs → W.Done) ∧ (∀ t, (runs t).length ≤ bound h (W.sq (World.clu t))) ∧
      (∀ t r, r ∈ runs t → r.fails = false) := by
  have key (t : Thread k) : ∃ s, Issues (env k d t) (env k d t).start (runs t) s ∧ ((k.prog d).Complete runs → Run (env k d t) (env k d t).start (runs t) s ∧ Exited (env k d t) s ∨ ∃ t' i, (k.prog d).Cancels runs t' i ((k.prog d).clu ((k.prog d).cta t))) := by
    by_cases hc : (k.prog d).Complete runs
    · obtain ⟨s, h1, h2⟩ := hc t; exact ⟨s, run_issues h1, fun _ => h2.imp_left (⟨h1, ·⟩)⟩
    · obtain ⟨s, h1⟩ := hr.1 t; exact ⟨s, h1, fun h => (hc h).elim⟩
  choose s h1 h2 using key
  choose st h3 h4 h5 using fun t => (h1 t).along
  have V : View k d runs st G := .whole h h3 h5 hr.2.1 hr.2.2 he ha
  obtain ⟨ans, C⟩ := V.common
  choose sq hv using ends_at V C
  obtain ⟨T, hT⟩ := V.track (a := fun t => ans (World.clu t)) (N := fun t => sq (World.clu t)) fun t => hv _
  have all {t : Thread k} {i j n : Nat} {z : Ev Loc} (h : ownAt runs t i j n = some z) : ∃ e, G.ev e = .own t (t, i) j z := he.own_event h
  refine ⟨V.world T hv, V.right C hv, rfl, rfl, fun hc => ?_, fun t => by rw [← (all_path V C hv all T).2]; exact hT t, fun t => all_fine V C hv all⟩
  have fin (t : Thread k) (hl : (V.world T hv).Live t) : Run (env k d t) (env k d t).start (runs t) (st t (runs t).length) ∧ ∀ r y, ¬Valid (env k d t) (st t (runs t).length) r y := by
    obtain ⟨u, e, r, j, y, hu, hev⟩ := hl
    obtain ⟨hR, hx⟩ := (h2 t hc).resolve_right (not_cancelled V hu hev)
    rw [h4 t]
    exact ⟨hR, Flow.Exited.stuck hx⟩
  exact ⟨he, fun t hl => (finished V C hv all (fin t hl).1 (fin t hl).2).2, fun t hl => (finished (T := T) V C hv all (fin t hl).1 (fin t hl).2).1⟩

/-! ## A stall -/

section
variable {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {b : E}

/-- What a thread waits at is a blocking access of its own. -/
theorem waits_own (he : (k.prog d).Executes runs G) (hb : G.WaitsAt D b) : ∃ (t : Thread k) (i j n : Nat) (r : Rec) (a : Access Loc Empty .thread), G.ev b = .own t (t, i) j (.acc a) ∧ a.op.blocks = true ∧ (runs t)[i]? = some r ∧ (r.own[j]?).bind (·[n]?) = some (.acc a) := by
  obtain ⟨t, q, j, y, hev⟩ := blocks_thread hb.2.1
  obtain ⟨i, n, r, rfl, hr, hz⟩ := he.upTo.own_at hev
  have hw := hb.2.1
  cases y with
  | acc a =>
    refine ⟨t, i, j, n, r, a, hev, ?_, hr, hz⟩
    obtain ⟨fp, op⟩ := a
    cases op with
    | read s u v => cases u <;> first | rfl | (simp [Exec.blocks, acc?, hev, Op.mapR, Op.blocks] at hw)
    | rmw s u b v => rcases b with _ | b <;> [skip; cases b] <;> first | rfl | (simp [Exec.blocks, acc?, hev, Op.mapR, Op.blocks] at hw)
    | _ => simp [Exec.blocks, acc?, hev, Op.mapR, Op.blocks] at hw
  | _ => simp [Exec.blocks, acc?, hev] at hw

/-- No record of no matter waits. -/
theorem Quiet.calm {r : Rec} (h : Quiet k d r) {j n : Nat} {a : Access Loc Empty .thread} (hz : (r.own[j]?).bind (·[n]?) = some (.acc a)) (hw : a.op.blocks = true) : False := by
  obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨-, h | ⟨st1, h, h3⟩⟩ := h
  · rw [h] at h1; simp at h1
  · rw [h] at h1; obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
    have := h3 _ (List.mem_of_getElem? h2)
    unfold QuietEv at this; split at this
    · rename_i heq; cases heq; cases hw
    · rename_i heq; cases heq
    · exact this

variable {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} {ans : Nat → Nat → Nat} {sq : Nat → Nat}

theorem wait_entry (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) (V : View k d runs st H) (C : Common runs st H ans) (hv : ∀ L, Visits (ans L) (sq L)) (he : (k.prog d).Executes runs G) (hp : G.RestrictsTo D H) (hb : G.WaitsAt D b) :
    ∃ (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (j n : Nat) (a : Access Loc Empty .thread), G.ev b = .own t (t, i) j (.acc a) ∧ (V.world T hv).tag t i = some x ∧ (runs t)[i]? = some r ∧ ((V.world T hv).Rcd t i x r ∨ x.act.isMeet = true ∧ (∃ s v, a = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) ∧
      ∃ e j' s v, H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)) ∧ (r.own[j]?).bind (·[n]?) = some (.acc a) ∧ x ∈ (V.world T hv).prog t ∧ Does t x ∧
    (∀ {j' n' : Nat} {y : Ev Loc}, j' < j → (r.own[j']?).bind (·[n']?) = some y → ∃ e, H.ev e = .own t (t, i) j' y) ∧ ∀ x' ∈ (V.world T hv).prog t, Does t x' → x'.lt x → ∃ (i' : Nat) (r' : Rec), i' < i ∧ (V.world T hv).Over t i' x' r' := by
  obtain ⟨t, i, j, n, r, a, hev, hw, hr, hz⟩ := waits_own he hb
  have prior {i' j' n' : Nat} {y : Ev Loc} (hlt : i' < i ∨ i' = i ∧ j' < j) (h : ownAt runs t i' j' n' = some y) : ∃ e, H.ev e = .own t (t, i') j' y := by
    obtain ⟨e, h1⟩ := he.own_event h
    exact ⟨⟨e, hb.2.2 e (he.upTo.order h1 hev hlt)⟩, hp.own_iff.2 h1⟩
  have beside {j' n' : Nat} {y : Ev Loc} (hj : j' < j) (h : (r.own[j']?).bind (·[n']?) = some y) : ∃ e, H.ev e = .own t (t, i) j' y := prior (.inr ⟨rfl, hj⟩) (by simp only [ownAt, hr, Option.bind_some]; exact h)
  -- the entry come to, by what the record is
  suffices h : ∃ x, T.Came t i x ∧ (∃ (e : {e // D e}) (j' : Nat) (y : Ev Loc), H.ev e = .own t (t, i) j' y) ∧ ((V.world T hv).Rcd t i x r ∨ x.act.isMeet = true ∧ (∃ s v, a = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) ∧
      ∃ e j' s v, H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)) by
    obtain ⟨x, hx, ⟨e0, j0, y0, h0⟩, h⟩ := h
    have D0 : (V.world T hv).Do t i x j0 y0 e0 := ⟨mark_iff.2 hx, h0⟩
    obtain ⟨h1, h2⟩ := (V.right C hv).mem D0
    exact ⟨t, i, x, r, j, n, a, hev, mark_iff.2 hx, hr, h, hz, h1, h2, beside, fun x' hx' hd hl => (V.right C hv).past D0 hx' hd hl⟩
  by_cases hlt : i < (T.P t).length
  · cases ht : T.tag t i with
    | none => exact ((rec_quiet V C hv hlt hr ht).calm hz hw).elim
    | some x =>
      have hg : Gone runs H t i := fun i' hi _ _ _ h => prior (.inl hi) h
      obtain ⟨h0, ⟨m, hd⟩, -⟩ := rec_did V C hv ht hr hg
      obtain ⟨hj, z, hz0⟩ := hd.first h0 hz hw
      obtain ⟨e0, h1⟩ := beside hj hz0
      exact ⟨x, .inl ht, ⟨e0, _, _, h1⟩, .inl (to_rcd V C hv ht hr hg)⟩
  · cases hQ : T.Q t with
    | nil =>
      have := (List.getElem?_eq_some_iff.1 hr).1
      rw [T.eq t, hQ, List.append_nil] at this; exact absurd this hlt
    | cons r0 post =>
      have hr0 : (runs t)[(T.P t).length]? = some r0 := by rw [T.eq t, hQ]; simp
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with h | rfl
      · exact (no_halt V C hv hQ fun h1 => prior (.inl h) (by simp only [ownAt, hr0, Option.bind_some]; exact h1)).elim
      cases hr.symm.trans hr0
      rcases Track.halts V hQ with ⟨h, -⟩ | ⟨y, hy, hy0, hys, hbg, arg, ins, hl, hn⟩ | ⟨v, s, w, h, hn, rfl⟩
      · exact (h.calm hz hw).elim
      · have hno := not_over V C.told hy hy0 hys hr hl hn
        rcases hbg.2 with ⟨o, ins, u, v, rest, h⟩ | ⟨o, ins, h⟩
        · have h0 : (r.own[0]?).bind (·[1]?) = some (Ev.acc ⟨[.meet t.1 (wp t) full y.m], .rmw (if y.act.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none u⟩) := by rw [h]; rfl
          have h1 : (r.own[1]?).bind (·[0]?) = some (Ev.acc ⟨[.meet t.1 (wp t) full y.m], .read (if y.act.ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩) := by rw [h]; rfl
          rcases j with _ | _ | j
          · rw [h] at hz; rcases n with _ | _ | n <;> simp at hz; subst hz; cases hw
          · obtain ⟨e0, he0⟩ := beside (Nat.zero_lt_one) h0
            refine ⟨y, hy, ⟨e0, _, _, he0⟩, .inr ⟨hys, ⟨if y.act.ord then .strong .acquire .cta else .weak, v, ?_⟩, e0, _, _, _, he0⟩⟩
            rw [h] at hz; rcases n with _ | n <;> simp at hz
            exact hz.symm
          · obtain ⟨e1, he1⟩ := beside (by omega) h1
            exact (hno (.inl ⟨e1, _, _, _, he1⟩)).elim
        · rw [h] at hz; rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hz
      · rcases j with _ | j <;> rcases n with _ | n <;> simp at hz
        subst hz; cases hw
end

theorem stalled (h : Setup k d) {runs : Thread k → List Rec} (hm : (k.prog d).Met runs) (hs : (k.prog d).Scheduled runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {R : Nat → Prop} (he : (k.prog d).Executes runs G) (hh : G.HangAt D R) (hf : ∀ e t r j, D e → G.ev e ≠ .own t r j .fail)
    (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ ((∀ e, G.thOf e = some t → D e) → (∀ r y, ¬Valid (env k d t) s r y) ∨ ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ (k.prog d).answer r = some (some ((k.prog d).clu ((k.prog d).cta t))))) :
    ∃ W : World k d {e // D e}, W.Right ∧ W.Stall G ∧ ∀ b, G.WaitsAt D b → G.Blocked D W.H b := by
  have hw := hh.whole
  obtain ⟨-, -, -, ⟨e0, he0, hne⟩, H, hp, ha, hb⟩ := id hw
  choose s h1 h2 using hr
  choose st h3 h4 h5 using fun t => (run_issues (h1 t)).along
  have V : View k d runs st H := .stall h h3 h5 (fun t => ⟨_, h1 t⟩) hm hs he hw hf hp ha
  obtain ⟨ans, C⟩ := V.common
  choose sq hv using ends_at V C
  obtain ⟨T, -⟩ := V.track (a := fun t => ans (World.clu t)) (N := fun t => sq (World.clu t)) fun t => hv _
  refine ⟨V.world T hv, V.right C hv, ⟨he, hw, hp, wait_entry T V C hv he hp, fun t hl => ?_, (hw.held e0 he0 hne).imp fun _ h => h.1⟩, fun b h => hb b h trivial⟩
  by_cases hn : ∃ b, G.WaitsAt D b ∧ G.thOf b = some t
  · obtain ⟨b, hb, ht⟩ := hn
    obtain ⟨u, i, j, n, r, a, hev, -⟩ := waits_own he hb
    obtain rfl : u = t := by simpa [thOf, hev] using ht
    exact .inl ⟨b, _, _, _, hb, hev⟩
  right
  have hd := hw.done_if_no_wait (t := t) fun b hb ht => hn ⟨b, hb, ht⟩
  obtain ⟨u, e, r, j, y, hu, hev⟩ := hl
  have hx : ∀ r y, ¬Valid (env k d t) (s t) r y := (h2 t hd).resolve_right fun ⟨e', t', q, n, _, h6, h7⟩ => not_cancelled V hu hev (by
    obtain ⟨i, n', r', rfl, h8, h9⟩ := he.upTo.own_at h6
    exact ⟨t', i, n, n', by simp only [ownAt, h8, Option.bind_some]; exact h9, h7⟩)
  rw [← h4 t] at hx
  refine (finished (T := T) V C hv (fun h => ?_) (by rw [h4 t]; exact h1 t) hx).2
  obtain ⟨e', h6⟩ := he.own_event h
  exact ⟨⟨e', hd e' (by simp [thOf, h6])⟩, hp.own_iff.2 h6⟩

#print axioms whole
#print axioms stalled
end Lachesis.GemmListener
