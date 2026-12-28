import Kernels.MegaMhc.Copied
import Kernels.MegaMhc.Behind

/-! # Who writes each output byte last

A thread that has left has done all of its legs (`Ways.whole_leg`), so a launch that all have left has written each byte of its outputs. `newResidual` is warp 3's copy, `newPre`, `newPost` and `newComb` are Mix's stores, each once; in `y` the last is the ticket's of the byte's task (`Ways.last`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

namespace Who
variable {u : Who}
theorem sched_ticket (h : u.ticks) (hb : ¬u.tasks ≤ 4 * u.b) (n : Nat) : u.sched (u.tickAt n) = u.round n := by
  unfold tickAt
  by_cases h12 : u.w < 12
  · rw [ite_eq_left h12, show 7 + u.turns + 1 + (n + 1) = 7 + u.turns + (n + 2) by omega, sched_tail]
    unfold tail
    rw [ite_eq_right (by unfold ticks at h; omega), ite_eq_left h12, ite_eq_right (by omega)]
    rw [show n + 2 - 1 = n + 1 by omega]
    simp only [gate, hb, ite_false]
  · rw [ite_eq_right h12, Nat.add_zero, sched_tail]
    unfold tail
    rw [ite_eq_right (by unfold ticks at h; omega), ite_eq_right h12]
    simp only [gate, hb, ite_false]

/-- Nothing comes after the exit. -/
theorem exit_last (f : u.Fits) {j l : Nat} {x y : Tag × Spot} (hx : u.sched l = some x) (hy : u.sched j = some y) (he : x.1 = .exit) : j ≤ l := by
  by_contra h
  obtain ⟨n, rfl⟩ : ∃ n, j = l + 1 + n := ⟨j - (l + 1), by omega⟩
  clear h
  induction n generalizing y with
  | zero =>
    obtain ⟨z, h1, h2⟩ := linked f hy
    cases hx.symm.trans h1
    have := h2.next
    rw [he] at this; cases hy' : y.1 <;> rw [hy'] at this <;> cases this
  | succ n ih => obtain ⟨z, h1, -⟩ := linked f hy; exact ih h1

/-- Tickets come to an end. -/
theorem ends (f : u.Fits) (h : u.ticks) (hb : ¬u.tasks ≤ 4 * u.b) {l : Nat} {x : Tag × Spot} (hx : u.sched l = some x) (he : x.1 = .exit) : ∃ n, u.fine n = true ∧ u.good (u.tk n) = false := by
  by_contra hc
  have all : ∀ n, u.fine n = true := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact Bool.and_eq_true_iff.2 ⟨ih, by by_contra h; exact hc ⟨n, ih, by simpa using h⟩⟩
  have h1 := sched_ticket h hb l
  unfold round at h1
  rw [ite_eq_left (all l)] at h1
  have := exit_last f hx h1 he
  unfold tickAt at this; omega
end Who

set_option maxRecDepth 100000 in
private theorem ticket_long : (Tag.all.all fun t => !t.ticket || Nat.blt 5 t.log.len) = true := by decide +kernel

theorem ticket_long_of {t : Tag} (h : t.ok = true) (ht : t.ticket = true) : 5 < t.log.len := by
  have := List.all_eq_true.1 ticket_long _ (Tag.mem_all _ h)
  simpa [ht] using this

section
variable {S : Launches} {X : Run S} {W : Ways X} {e f : X.E} {u v : Threads S} {j : Nat} {x y : Tag × Spot} {it : Item} {κ : Fin S.launches.length} {b : Buf} {o : Nat}

/-- **A thread that has left has done each of its legs.** -/
theorem Ways.whole_leg (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) : ∃ n, W.base v j + y.1.log.len ≤ n ∧ n < (X.all v).length ∧ X.Here v n := by
  obtain ⟨n, l, x, a, h1, h2, -, rfl, h4, h5⟩ := W.left_leg hL
  have h6 : j + (W.who v).skip ≤ l + (W.who v).skip := Who.exit_last (W.fits v) h1 hy h2
  have hjl : j < l := by
    refine lt_of_le_of_ne (by omega) ?_
    rintro rfl
    exact hne (by rw [Option.some.inj (hy.symm.trans h1)]; exact h2)
  have := W.base_next v hy
  have h7 : W.base v (j + 1) ≤ W.base v l := Route.base_mono _ hjl
  exact ⟨_, by omega, h4, h5⟩

/-- **A step writes a byte of a buffer once**, itself or by its copy. -/
theorem Ways.one_write (W : Ways X) (we : X.H.Writes e) (wf : X.H.Writes f) (ie : ¬X.H.IsInit e) (jf : ¬X.H.IsInit f) (hc : b ≠ .counters) (le : X.H.In e (hp ⟨S, κ⟩ b o)) (lf : X.H.In f (hp ⟨S, κ⟩ b o))
    (hs : (∃ u n, X.From e u n ∧ X.From f u n)) : e = f := by
  obtain ⟨v, n, F, F'⟩ := hs
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap ie (.inr we) le
  obtain ⟨rfl, rfl⟩ := U.step.same F
  obtain rfl := U.writes.2 we
  cases p with
  | gl st n a =>
    obtain ⟨g, hg, rfl, hgb, rfl⟩ := H.line_of
    exact U.once hg (hgb ▸ hc) F' le lf
  | save b0 o0 y =>
    have U2 : W.Use f u j x it (.save b0 o0 y) true := ⟨U.tag, U.who, U.item, U.place, F', iff_of_true rfl wf⟩
    obtain ⟨⟨i0, b1, s, e1, e2, e3⟩, -⟩ := U.taken (.inr we) le
    obtain ⟨⟨i1, b2, s', e1', e2', e3'⟩, -⟩ := U2.taken (.inr wf) lf
    obtain ⟨r, hr, ls, ld, v, rfl⟩ := U.record
    obtain ⟨name, hinj, hn⟩ := X.named
    have key : ∀ {e i0 : X.E} {b1 : Access (sid S).Loc X.E .unit} {s : X.E}, X.H.ev e = .unit i0 b1 → b1.op = .copy s → X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkGroup) → name e = .unit u (W.base u j + it.o) 0 1 := by
      intro e i0 b1 s h1 h2 h3
      obtain ⟨u', i', n, j', r', b0, h4, h5, h6, h7, h8⟩ := Prog.unit_name hn h1
      have h9 := hn i0
      rw [h3, h7] at h9
      simp only [Prog.evAt, Option.map_eq_some_iff] at h9
      obtain ⟨z, h9, h10⟩ := h9
      simp only [Event.mapE] at h10
      injection h10 with a1 a2 a3 a4
      subst a1; cases a2
      obtain rfl := Option.some.inj (hr.symm.trans h5)
      rcases n with _ | n <;> [skip; simp [storeRec] at h6]
      rcases j' with _ | _ | j' <;> [skip; exact h4; simp [storeRec] at h6]
      simp only [storeRec, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at h6
      have h11 := congrArg Access.op h8
      rw [← h6, h2] at h11
      cases h11
    exact hinj ((key e1 e2 e3).trans (key e1' e2' e3').symm)
  | _ => rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)

/-- **Each byte of `newResidual`, `newPre`, `newPost`, `newComb` and of the scratch is written once.** -/
theorem Ways.written_once (W : Ways X) (we : X.H.Writes e) (wf : X.H.Writes f) (ie : ¬X.H.IsInit e) (jf : ¬X.H.IsInit f) (hc : b ≠ .counters) (hy : b ≠ .y) (le : X.H.In e (hp ⟨S, κ⟩ b o)) (lf : X.H.In f (hp ⟨S, κ⟩ b o)) : e = f := by
  rcases W.writers ie jf (.inr we) (.inr wf) we wf hc le lf with ⟨v, n, -, F⟩ | ⟨h, -⟩
  · exact W.one_write we wf ie jf hc le lf ⟨v, n, F⟩
  · exact (hy h).elim

/-- **A ticket's store is the last to write its byte of `y`**: any other is a copy, before it. -/
theorem Ways.y_last (W : Ways X) {it : Item} {p : Place} (U : W.Use f u j x it p true) (ht : x.1.ticks = true) (jf : ¬X.H.IsInit f) (we : X.H.Writes e) (ie : ¬X.H.IsInit e) (le : X.H.In e (hp ⟨S, κ⟩ .y o)) (lf : X.H.In f (hp ⟨S, κ⟩ .y o)) :
    e = f ∨ X.H.co e f := by
  have wf := U.writes.1 rfl
  by_cases hne : e = f
  · exact .inl hne
  right
  have same : ∀ {u2 : Threads S} {j2 : Nat} {x2 : Tag × Spot} {it2 : Item} {p2 : Place} {wr2 : Bool}, W.Use f u2 j2 x2 it2 p2 wr2 → x2 = x := by
    intro u2 j2 x2 it2 p2 wr2 U2
    obtain ⟨rfl, h5⟩ := U2.step.same U.step
    obtain ⟨rfl, -⟩ := W.leg_one _ U2.tag U.tag U2.lt U.lt h5
    exact Option.some.inj (U2.tag.symm.trans U.tag)
  rcases W.writers ie jf (.inr we) (.inr wf) we wf (b := .y) nofun le lf with ⟨v, n, -, F⟩ | ⟨-, v, v', i, i', y, y', c, c', q, q', k1, k2, U1, U2, H, H', T⟩
  · exact (hne (W.one_write we wf ie jf (b := .y) nofun le lf ⟨v, n, F⟩)).elim
  obtain rfl := same U2
  cases T with
  | after t t' => rw [ht] at t'; cases t'
  | before t t' => exact X.ha.co_of_cause we wf ⟨_, le, lf⟩ hne (U1.fed U2 (k2.trans k1.symm) H H' nofun t (.inr t') (.inr we) le lf)
  | again t t' _ _ hp =>
    exfalso
    obtain ⟨rfl, rfl, rfl⟩ := U1.sole U2 k1 k2 H H' (.inr t) (.inr t') le lf
    subst hp
    have h7 := List.all_eq_true.1 once_ok _ (Tag.mem_all _ (Who.okay (W.fits _) U1.tag))
    obtain ⟨-, n, g, rfl, -⟩ := H.past (W.fits v) U1.who (.inr t) (by simp)
    have st : ∀ {it : Item}, it.place = some (.gl true n g.term) → it.stores = true := fun h => by unfold Item.stores; rw [h]
    have h8 := List.all_eq_true.1 (List.all_eq_true.1 h7 c (List.mem_filter.2 ⟨U1.item, st U1.place⟩)) c' (List.mem_filter.2 ⟨U2.item, st U2.place⟩)
    simp only [U1.place, U2.place, Place.same, decide_true, Bool.not_true, Bool.false_or] at h8
    refine hne (W.one_write we wf ie jf (b := .y) nofun le lf ⟨v, _, U1.step, ?_⟩)
    rw [Nat.eq_of_beq_eq_true h8]; exact U2.step

/-- Byte `o` of an output of launch `κ` has its last write: in `y` a ticket's. -/
def Ways.Made (W : Ways X) (κ : Fin S.launches.length) (b : Buf) (o : Nat) : Prop :=
  ∃ e u j x it p, W.Use e u j x it p true ∧ (b = .y → x.1.ticks = true) ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, κ⟩ b o)

/-- **The last write of a byte of an output in its launch**: the only one, or a ticket's. -/
theorem Ways.Use.last {p : Place} (U : W.Use e u j x it p true) (hy : b = .y → x.1.ticks = true) (ie : ¬X.H.IsInit e) (le : X.H.In e (hp ⟨S, κ⟩ b o)) (hc : b ≠ .counters) :
    Store X.H κ e (hp ⟨S, κ⟩ b o) ∧ ∀ w, Store X.H κ w (hp ⟨S, κ⟩ b o) → w = e ∨ X.H.co w e := by
  have we := U.writes.1 rfl
  refine ⟨⟨we, le, u, U.thread, ?_⟩, fun w ⟨ww, lw, t, ht, _⟩ => ?_⟩
  · obtain ⟨u', _, _, _, _, _, h1, U', -⟩ := W.heap ie (.inr we) le
    rw [X.launch, ← h1.resolve_left hc, (U.step.same U'.step).1]
  · have iw : ¬X.H.IsInit w := by rintro ⟨_, _, h⟩; simp [Exec.thOf, h] at ht
    by_cases hb : b = .y
    · subst hb; exact W.y_last U (hy rfl) ie ww iw lw le
    · exact .inl (W.written_once ww we iw ie hc hb lw le)
theorem Ways.Made.last (h : W.Made κ b o) (hc : b ≠ .counters) :
    ∃ e u j x it p, W.Use e u j x it p true ∧ (b = .y → x.1.ticks = true) ∧ Store X.H κ e (hp ⟨S, κ⟩ b o) ∧ ∀ w, Store X.H κ w (hp ⟨S, κ⟩ b o) → w = e ∨ X.H.co w e :=
  have ⟨e, u, j, x, it, p, U, hy, ie, le⟩ := h
  ⟨e, u, j, x, it, p, U, hy, U.last hy ie le hc⟩

/-- A store in a leg of a thread that has left. -/
theorem Ways.left_made (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) {n : Nat} {g : Glo} (hg : (true, n, g) ∈ y.1.heap) (hb : g.buf (W.who v) = b) (hc : b ≠ .counters) (ht : b = .y → y.1.ticks = true) {a : Nat} (ha : a < n) (ho : g.off (W.who v) y.2 + a = o) : W.Made v.1 b o := by
  have hc' : g.buf (W.who v) ≠ .counters := hb ▸ hc
  obtain ⟨it, hit, hp⟩ := Tag.heap_item (W.tag_ok v hy) hg (Glo.count_of hc')
  obtain ⟨m, h1, h2, h3⟩ := Ways.whole_leg hL hy hne
  have := Tag.item_lt (W.tag_ok v hy) hit
  obtain ⟨e, U, we, ie, le⟩ := W.laid hy hit hg hp hc' (show W.base v j + it.o < m by omega) h2 h3 ha
  exact ⟨e, v, j, y, it, _, U, ht, ie, by rw [← hb, ← ho]; exact le⟩

/-- A leg of a role's loop. -/
theorem Ways.turn_leg (W : Ways X) (v : Threads S) {i : Nat} (hi : i < (W.who v).turns) : ∃ j, j + (W.who v).skip = 7 + i ∧ W.tag v j = some ((W.who v).turn i) := by
  have := W.skip_le v
  refine ⟨7 + i - (W.who v).skip, by omega, ?_⟩
  change (W.who v).sched (7 + i - (W.who v).skip + (W.who v).skip) = _
  rw [Nat.sub_add_cancel (by omega), Who.sched_turn hi]

/-- **Mix's three outputs.** -/
theorem Ways.new_made (W : Ways X) (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hb : b = .newPre ∨ b = .newPost ∨ b = .newComb) (ho : o < b.bytes (Job.rows ⟨S, κ⟩)) : W.Made κ b o := by
  obtain ⟨t, l, a, ht, hl, ha, hbl, hoo⟩ : ∃ t l a, t < Job.rows ⟨S, κ⟩ ∧ l < 24 ∧ a < 4 ∧ b = (if l < 4 then .newPre else if l < 8 then .newPost else .newComb) ∧
      o = (if l < 4 then 16 * t + 4 * l else if l < 8 then 16 * t + 4 * (l - 4) else 64 * t + 4 * (l - 8)) + a := by
    rcases hb with rfl | rfl | rfl <;> simp only [Buf.bytes] at ho
    · exact ⟨o / 16, o % 16 / 4, o % 4, by omega, by omega, by omega, by rw [ite_eq_left (by omega)], by rw [ite_eq_left (by omega)]; omega⟩
    · exact ⟨o / 16, 4 + o % 16 / 4, o % 4, by omega, by omega, by omega, by rw [ite_eq_right (by omega), ite_eq_left (by omega)], by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
    · exact ⟨o / 64, 8 + o % 64 / 4, o % 4, by omega, by omega, by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)], by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega⟩
  obtain ⟨v, rfl, e2, e3, e4⟩ := W.thread_at κ (b := t / 4 % 148) (w := 16 + t % 4) (l := l) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
  have hr : (W.who v).rows = Job.rows ⟨S, v.1⟩ := W.rows_eq v
  have hit := (W.fits v).iters
  have htok : (W.who v).token (t / 592) = t := by simp only [Who.token, e2, e3]; omega
  have hn : t / 592 < (W.who v).tokens := by unfold Who.tokens; simp only [Who.token, e2, e3] at htok ⊢; omega
  have htu : (W.who v).turns = ((W.who v).iters + 1) * (W.who v).tokens := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hi : ((W.who v).iters + 1) * (t / 592) + (W.who v).iters < (W.who v).turns := by
    rw [htu]
    calc _ < ((W.who v).iters + 1) * (t / 592 + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  obtain ⟨j, -, hy⟩ := W.turn_leg v hi
  obtain ⟨last, e⟩ : ∃ last, (W.who v).turn (((W.who v).iters + 1) * (t / 592) + (W.who v).iters) = (.tokE false last, (W.who v).spell (t / 592) (W.who v).iters) := by
    unfold Who.turn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have d1 : (((W.who v).iters + 1) * (t / 592) + (W.who v).iters) / ((W.who v).iters + 1) = t / 592 := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.lt_succ_self _), Nat.add_zero]
    have d2 : (((W.who v).iters + 1) * (t / 592) + (W.who v).iters) % ((W.who v).iters + 1) = (W.who v).iters := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    dsimp only
    rw [d1, d2, ite_eq_right (by omega), ite_eq_left rfl, decide_eq_false (by omega)]
    exact ⟨_, rfl⟩
  rw [e] at hy
  refine Ways.left_made (h v rfl) hy nofun (g := .new) (n := 4) (by simp [Tag.heap]) (by simp only [Glo.buf, e4]; exact hbl.symm) (by rcases hb with rfl | rfl | rfl <;> simp) (by rcases hb with rfl | rfl | rfl <;> simp) ha ?_
  simp only [Glo.off, Who.spell, e4, htok]; exact hoo.symm

private theorem box_digits {q r s t : Nat} (hq : q < 4) (hr : r < 64) (hs : s < 64) (ht : t < 2) : (8192 * q + 128 * r + 2 * s + t) / 2 % 64 = s ∧ (8192 * q + 128 * r + 2 * s + t) / 128 % 64 = r ∧ (8192 * q + 128 * r + 2 * s + t) / 8192 % 4 = q ∧ (8192 * q + 128 * r + 2 * s + t) % 2 = t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **The residual's output.** -/
theorem Ways.residual_made (W : Ways X) (h : ∀ u : Threads S, u.1 = κ → X.Left u) (ho : o < Buf.newResidual.bytes (Job.rows ⟨S, κ⟩)) : W.Made κ .newResidual o := by
  simp only [Buf.bytes] at ho
  obtain ⟨d, hd⟩ : ∃ d, d = 20 * (o / 40960 / 64) + o % 10240 / 512 := ⟨_, rfl⟩
  obtain ⟨v, rfl, e2, e3, e4⟩ := W.maker_there (κ := κ) ⟨d % 148, lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) (X.setup κ).nctas.symm⟩ (w := 3) (by omega)
  have e2 : (W.who v).b = d % 148 := (W.isB v).trans e2
  have hs : d / 148 < (W.who v).splits := by unfold Who.splits Who.tiles; rw [W.rows_eq, e2]; omega
  have htu : (W.who v).turns = (W.who v).splits := by unfold Who.turns; simp [e3]
  obtain ⟨j, hj, hy⟩ := W.turn_leg v (show d / 148 < _ by omega)
  have hy1 := W.turn_of hy hj (by omega) (by omega)
  rw [e3, e4] at hy1
  have h6 := List.all_eq_true.1 saves_all _ (Tag.mem_all _ (W.tag_ok v hy))
  rw [hy1] at h6
  obtain ⟨it, hit, h7⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h6 true (by decide)) (o % 512 / 128) (List.mem_range.2 (by omega)))
  change it ∈ (turnTag 3 true (W.who v).half _ _).log.items at hit
  rw [← hy1] at hit
  split at h7 <;> [skip; cases h7]
  rename_i b1 o0 k' z1 hp1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq, ite_true, Nat.blt_eq] at h7
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩ := h7
  obtain ⟨m, h1, h2, h3⟩ := Ways.whole_leg (h v rfl) hy (by rw [hy1]; exact nofun)
  have := Tag.item_lt (W.tag_ok v hy) hit
  have hz : ((W.who v).turn (d / 148)).2.d = d := by
    have : ((W.who v).turn (d / 148)).2 = (W.who v).split (d / 148) := by unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e3]
    rw [this]; simp only [Who.split]; omega
  obtain ⟨e', i0, U', we, ie, le, k⟩ := W.laid_copy hy hit hp1 (by omega) (h3.mono (by omega)) (a := 8192 * (o / 10240 % 4) + 128 * (o / 40960 % 64) + 2 * (o % 128 / 2) + o % 2) (o := o) (by change _ < 32768; omega) (by
    simp only [Box.coords, ite_true, at_newResidual, at_residual]
    have a1 : d / 20 = o / 40960 / 64 := by omega
    have a2 : d % 20 = o % 10240 / 512 := by omega
    have a3 : o / 40960 < Job.rows ⟨S, v.1⟩ := by omega
    obtain ⟨q, hq⟩ : ∃ q, q = o / 10240 % 4 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = o / 40960 % 64 := ⟨_, rfl⟩
    obtain ⟨s, hs'⟩ : ∃ s, s = o % 128 / 2 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = o % 2 := ⟨_, rfl⟩
    rw [hz, a1, a2, ← hq, ← hr, ← hs', ← ht]
    obtain ⟨b1, b2, b3, b4⟩ := box_digits (q := q) (r := r) (s := s) (t := t) (by omega) (by omega) (by omega) (by omega)
    rw [b1, b2, b3, b4, ite_eq_left ⟨by omega, by omega, by omega⟩]
    congr 1; omega)
  exact ⟨e', v, j, _, it, _, U', nofun, ie, le⟩

/-- A warp of Norm that has left has heard each ticket up to the first that is no task. -/
theorem Ways.left_hears (W : Ways X) (hL : X.Left v) (ht : (W.who v).ticks) (hb : ¬(W.who v).tasks ≤ 4 * (W.who v).b) {n : Nat} (hf : (W.who v).fine n = true) :
    W.Hears v n ∧ ∃ j, j + (W.who v).skip = (W.who v).tickAt n ∧ W.tag v j = some (if (W.who v).good ((W.who v).tk n) then .tick ((W.who v).task ((W.who v).tk n) % 3) ((W.who v).pair ((W.who v).tk n)) else .tickEnd (decide ((W.who v).l = 0)), { (W.who v).done with tk := (W.who v).tk n }) := by
  have hs := W.skip_le v
  have h1 := Who.sched_ticket ht hb n
  unfold Who.round at h1
  rw [ite_eq_left hf] at h1
  obtain ⟨j, hj⟩ : ∃ j, j + (W.who v).skip = (W.who v).tickAt n := ⟨(W.who v).tickAt n - (W.who v).skip, by unfold Who.tickAt; omega⟩
  have hy := h1
  rw [← hj] at hy
  change W.tag v j = _ at hy
  refine ⟨?_, j, hj, hy⟩
  generalize hx : (if (W.who v).good ((W.who v).tk n) then Tag.tick ((W.who v).task ((W.who v).tk n) % 3) ((W.who v).pair ((W.who v).tk n)) else .tickEnd (decide ((W.who v).l = 0))) = t at hy
  have htt : t.ticket = true := by rw [← hx]; split <;> rfl
  obtain ⟨m, h2, h3, h4⟩ := Ways.whole_leg hL hy (by rintro h; dsimp only at h; rw [h] at htt; cases htt)
  have h5 := List.all_eq_true.1 ticket_long _ (Tag.mem_all _ (W.tag_ok v hy))
  simp only [htt, Bool.not_true, Bool.false_or, Nat.blt_eq] at h5
  exact ⟨m, j, _, h3.le, h4, hy, htt, hj, by dsimp only at h2 ⊢; cases t.draws <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega⟩

/-- **Every task is done**: in a launch that all have left, a warp of its block drew its ticket, for all its lanes. -/
theorem Ways.task_warp (W : Ways X) (h : ∀ u : Threads S, u.1 = κ → X.Left u) {T : Nat} (hT : T < 3 * ((Job.rows ⟨S, κ⟩ + 1) / 2)) :
    ∃ w j k, 2 ≤ w ∧ w < 24 ∧ ∀ v : Threads S, v.1 = κ → (W.who v).b = T / 4 % 148 → (W.who v).w = w → (W.who v).task k = T ∧ W.tag v j = some (.tick (T % 3) ((W.who v).pair k), { (W.who v).done with tk := k }) := by
  obtain ⟨v0, rfl, a2, a3, a4⟩ := W.thread_at κ (b := T / 4 % 148) (w := 20) (l := 0) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
  have hr0 : (W.who v0).rows = Job.rows ⟨S, v0.1⟩ := W.rows_eq v0
  have hR := (W.fits v0).rows
  have ht0 : (W.who v0).ticks := by unfold Who.ticks; omega
  have hT4 := Nat.mod_le (T / 4) 148
  have hT5 : T = 592 * (T / 592) + 4 * (T / 4 % 148) + T % 4 := by omega
  have hb0 : ¬(W.who v0).tasks ≤ 4 * (W.who v0).b := by unfold Who.tasks; rw [hr0, a2]; omega
  obtain ⟨n0, l0, x0, o0, b1, b2, -⟩ := W.left_leg (h v0 rfl)
  obtain ⟨N, c1, c2⟩ := Who.ends (W.fits v0) ht0 hb0 (show (W.who v0).sched (l0 + (W.who v0).skip) = some x0 from b1) b2
  obtain ⟨u0, d0, m0, -, -, c3⟩ := W.ticket (W.left_hears (h v0 rfl) ht0 hb0 c1).1
  have few := W.draws_few v0.1 v0.2.1
  obtain ⟨k, hk⟩ : ∃ k, k = 4 * (T / 592) + T % 4 := ⟨_, rfl⟩
  have hkN : k < (W.who v0).tk N := by
    unfold Who.good Who.task Who.tasks at c2
    rw [decide_eq_false_iff_not, hr0, a2] at c2
    generalize (W.who v0).tk N = z at c2 c3 ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at c2
    generalize T / 4 % 148 = y at c2 hT5 hT4
    omega
  obtain ⟨u, n, d, e1, e2, D, e3⟩ := W.ticket_all v0.1 v0.2.1 (hkN.trans c3)
  obtain ⟨t1, t2, t3⟩ := D.lane
  have hbu : (W.who u).b = T / 4 % 148 := by rw [W.isB, e2, ← W.isB, a2]
  have hru : (W.who u).rows = Job.rows ⟨S, v0.1⟩ := by rw [W.rows_eq, e1]
  have task : ∀ w : Who, w.b = T / 4 % 148 → w.task k = T := fun w hw => by unfold Who.task; rw [hw]; omega
  have hbt : ¬(W.who u).tasks ≤ 4 * (W.who u).b := by unfold Who.tasks; rw [hru, hbu]; omega
  obtain ⟨u', d', m, D', e4, -⟩ := W.ticket (W.left_hears (h u e1) t1 hbt t3).1
  obtain rfl := D.mate D' m
  obtain rfl := W.draw_two D D'
  have hkn : (W.who u).tk n = k := by rw [e3] at e4; injection e4 with e4; exact e4.symm
  have hju := W.skip_le u
  refine ⟨(W.who u).w, (W.who u).tickAt n - (W.who u).skip, k, by unfold Who.ticks at t1; omega, (W.fits u).w, fun v g1 g2 g3 => ?_⟩
  have g2 : (W.who v).b = (W.who u).b := g2.trans hbu.symm
  have mv : Mate u v := ⟨g1.trans e1.symm, by rw [← W.isB, ← W.isB, g2], by have := W.isW u; have := W.isW v; omega⟩
  have M := W.who_mate mv
  have htv : (W.who v).ticks := by have := t1; unfold Who.ticks at this ⊢; rw [g3]; exact this
  have hrv : (W.who v).rows = Job.rows ⟨S, v0.1⟩ := by rw [W.rows_eq, g1]
  have hfv : (W.who v).fine n = true := by
    have : ∀ n, (W.who v).fine n = (W.who u).fine n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Who.fine, ih, Who.good, Who.task, Who.tasks, M.tk, M.b, hrv, hru]
    rw [this]; exact t3
  obtain ⟨-, j, hj0, hj⟩ := W.left_hears (h v g1) htv (by unfold Who.tasks; rw [hrv, g2, hbu]; omega) hfv
  have hat : (W.who v).tickAt n = (W.who u).tickAt n := by
    unfold Who.tickAt Who.turns Who.splits Who.tiles
    rw [g3, g2, hrv, hru]
    unfold Who.ticks at t1
    simp only [show ¬((W.who u).w = 0 ∨ (W.who u).w = 1) by omega, show ¬(W.who u).w = 2 by omega, show ¬(W.who u).w = 3 by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hsk : (W.who v).skip = (W.who u).skip := by unfold Who.skip; rw [M.late]
  rw [M.tk, hkn, task _ (g2.trans hbu)] at hj
  have hg : (W.who v).good k = true := by unfold Who.good Who.tasks; rw [task _ (g2.trans hbu), hrv, decide_eq_true_eq]; exact hT
  rw [ite_eq_left hg] at hj
  exact ⟨task _ (g2.trans hbu), by rw [← hat, ← hsk, ← hj0, Nat.add_sub_cancel]; exact hj⟩

/-- **The hidden states' output**, whose last write is the ticket's of the byte's task. -/
theorem Ways.y_made (W : Ways X) (h : ∀ u : Threads S, u.1 = κ → X.Left u) (ho : o < Buf.y.bytes (Job.rows ⟨S, κ⟩)) : W.Made κ .y o := by
  simp only [Buf.bytes] at ho
  have parts : ∀ c < 5120, ∃ r < 3, ∃ m < partLen r, partAt r + 256 * m ≤ c ∧ c < partAt r + 256 * m + 256 ∧ partAt r % 256 = 0 := fun c hc => by
    by_cases h1 : c < 1536
    · exact ⟨0, by omega, c / 256, by simp only [partLen]; norm_num; omega, by simp only [partAt]; norm_num; omega, by simp only [partAt]; norm_num; omega, rfl⟩
    by_cases h2 : c < 3328
    · exact ⟨1, by omega, (c - 1536) / 256, by simp only [partLen]; norm_num; omega, by simp only [partAt]; norm_num; omega, by simp only [partAt]; norm_num; omega, rfl⟩
    · exact ⟨2, by omega, (c - 3328) / 256, by simp only [partLen]; norm_num; omega, by simp only [partAt]; norm_num; omega, by simp only [partAt]; norm_num; omega, rfl⟩
  obtain ⟨r, hr, m, hm, p1, p2, p3⟩ := parts (o % 10240 / 2) (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = o / 20480 := ⟨_, rfl⟩
  obtain ⟨w, j, k, -, hw, H⟩ := W.task_warp h (T := 3 * p + r) (by omega)
  obtain ⟨v, rfl, e0, e3, e1⟩ := W.thread_at κ (b := (3 * p + r) / 4 % 148) (w := w) (l := o % 512 / 16) (Nat.mod_lt _ (by omega)) hw (by omega)
  obtain ⟨e2, hy⟩ := H v rfl e0 e3
  have e3 : (3 * p + r) % 3 = r := by omega
  have e4 : (3 * p + r) / 3 = p := by omega
  have hrv : (W.who v).rows = Job.rows ⟨S, v.1⟩ := W.rows_eq v
  rw [e3] at hy
  have hmem : (true, 16, Glo.out (partAt r) m (decide (o / 10240 % 2 = 1))) ∈ (Tag.tick r ((W.who v).pair k)).heap := by
    have hpair : o / 10240 % 2 = 1 → (W.who v).pair k % 2 = 0 := fun hz => by
      unfold Who.pair; rw [e2, e4, hrv, ite_eq_left (by omega)]; (repeat' split) <;> rfl
    by_cases hz : o / 10240 % 2 = 1
    · simp only [Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, hz, decide_true, hpair hz, ite_true]
      exact .inr ⟨m, hm, .inr (.inr (.inl rfl))⟩
    · simp only [Tag.heap, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, hz, decide_false]
      exact .inr ⟨m, hm, .inr (.inl rfl)⟩
  refine Ways.left_made (h v rfl) hy nofun hmem rfl nofun (fun _ => rfl) (a := o % 16) (by omega) ?_
  simp only [Glo.off, pairOf, e1, e2, e4, decide_eq_true_eq]
  split <;> omega

/-- **Every byte of the five outputs has its last write in its launch**, once all have left: in `y` a ticket's, elsewhere the only one. -/
theorem Ways.outputs (W : Ways X) (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hb : b = .newResidual ∨ b = .y ∨ b = .newPre ∨ b = .newPost ∨ b = .newComb) (ho : o < b.bytes (Job.rows ⟨S, κ⟩)) :
    ∃ e u j x it p, W.Use e u j x it p true ∧ (b = .y → x.1.ticks = true) ∧ Store X.H κ e (hp ⟨S, κ⟩ b o) ∧ ∀ w, Store X.H κ w (hp ⟨S, κ⟩ b o) → w = e ∨ X.H.co w e := by
  refine Ways.Made.last ?_ (by rcases hb with rfl | rfl | rfl | rfl | rfl <;> nofun)
  rcases hb with rfl | rfl | hb
  · exact W.residual_made h ho
  · exact W.y_made h ho
  · exact W.new_made h hb ho
end
end Lachesis.MegaMhc
