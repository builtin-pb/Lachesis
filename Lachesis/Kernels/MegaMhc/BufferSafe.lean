import Kernels.MegaMhc.Pasts

/-! # Nothing races at a byte of a buffer

What a split stored is before what is done past the poll that hears of it (`Ways.Use.fed`); two tickets that reach a byte of `y` are one step of one thread, or the thread's own in order. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- **A buffer has one address in a launch.** -/
theorem buf_address {S : Launches} (X : Run S) (κ : Fin S.launches.length) (b : Buf) : ∃ s, ∀ (o : Nat) (fp : List (Option Nat × Front.Loc)), fp.head? = some (gl ⟨S, κ⟩ b o) → (sid S).host.address fp = some s := by
  refine ⟨((S.launches[κ.val]).ℓ.allocs[buffers.idxOf b]?).elim (((S.launches[κ.val]).multi[buffers.idxOf b - (S.launches[κ.val]).ℓ.allocs.length]?).elim 0 (·.1)) (·.base), fun o fp h => ?_⟩
  unfold HostProgram.address
  rw [h]
  change some ((match (some κ.val).bind (S.launches[·]?) with
    | some g => (((none, .heap (g.memory (buffers.idxOf b)) o) : Loc), (g.ℓ.allocs[buffers.idxOf b]?).elim ((g.multi[buffers.idxOf b - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base))
    | none => ((some κ.val, .heap (buffers.idxOf b) o), 0)).2) = _
  rw [Option.bind_some, List.getElem?_eq_getElem κ.isLt]

section
variable {S : Launches} {X : Run S} {W : Ways X} {e f : X.E} {u u' : Threads S} {j j' : Nat} {x x' : Tag × Spot} {it it' : Item} {p p' : Place} {wr wr' : Bool} {κ : Fin S.launches.length} {b : Buf} {o : Nat}

theorem glw_head {k : Job} {b : Buf} {o w : Nat} (h : 0 < w) : (glw k b o w).head? = some (gl k b o) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [glw, List.range_succ_eq_map]

/-- What a step loads or stores in a buffer is the thread's own, generic, and named at the buffer's address. -/
theorem Ways.Use.direct {n : Nat} {g : Glo} (U : W.Use e u j x it (.gl wr n g.term) wr') (hg : (wr, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) :
    (∃ z, X.H.ev e = .own u (u, W.base u j + it.o) 0 z) ∧ X.H.proxy e = .generic ∧ X.H.tcgen05 e = false ∧ X.H.issueOf e = none ∧ ∃ s, (∀ (o : Nat) (fp : List (Option Nat × Front.Loc)), fp.head? = some (gl ⟨S, u.1⟩ (g.buf (W.who u)) o) → (sid S).host.address fp = some s) ∧ X.H.address e = some s := by
  obtain ⟨w, i, V, v, -, h⟩ := U.word hg hc
  have h0 : 0 < w := by
    rw [Exec.In, Exec.fp_own h] at hl
    obtain ⟨l0, h8, -⟩ := List.mem_map.1 hl
    obtain ⟨q, h9, -⟩ := List.mem_map.1 h8
    have := List.mem_range.1 h9; omega
  obtain ⟨s, hs⟩ := buf_address X u.1 (g.buf (W.who u))
  refine ⟨⟨_, h⟩, by cases wr <;> exact proxy_own h (by simp), by cases wr <;> simp [Exec.tcgen05, h], by simp [Exec.issueOf, h], s, hs, ?_⟩
  rw [Exec.address_own h]
  exact hs _ _ (glw_head h0)

/-- And what a copy takes to one is a unit's, at the same address. -/
theorem Ways.Use.taken {b0 : Buf} {o0 : Nat} {y : Box} (U : W.Use e u j x it (.save b0 o0 y) true) (hm : X.H.IsMemOp e) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) :
    (∃ i0 b' s, X.H.ev e = .unit i0 b' ∧ b'.op = .copy s ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkGroup)) ∧ ∀ s, (∀ (o : Nat) (fp : List (Option Nat × Front.Loc)), fp.head? = some (gl ⟨S, u.1⟩ b0 o) → (sid S).host.address fp = some s) → X.H.address e = some s := by
  obtain ⟨i0, b', h1, h2, D⟩ := U.unit rfl hm hl (by
    intro l' h hp'
    obtain ⟨_, e', h3, _, _⟩ := hp'.apart
    obtain ⟨o', c, h4⟩ : ∃ c o', l' = (c, o') := ⟨_, _, rfl⟩
    subst h4
    cases e'
    rw [Launches.byte_own h3] at h
    cases h)
  have hw := U.writes.1 rfl
  obtain ⟨s, h3⟩ : ∃ s, b'.op = .copy s := by
    rcases D with ⟨v, h3⟩ | h3
    · simp [Exec.Writes, Exec.acc?, h1, h3] at hw; cases hw
    · exact h3
  refine ⟨⟨i0, b', s, h1, h3, h2⟩, fun a ha => ?_⟩
  obtain ⟨r, hr, ls, ld, v, rfl⟩ := U.record
  obtain ⟨u2, i, n, j2, r', b1, z', name, g1, g2, g3, g4, g5, -⟩ := Run.unit_pos h1
  rw [h2] at g3
  injection g3 with g3 g6
  subst g3; cases g6
  obtain rfl := Option.some.inj (hr.symm.trans g1)
  injection g5 with g5 g6
  have hb1 : b1.fp = ld := by
    obtain ⟨us, g7, g8⟩ := Option.bind_eq_some_iff.1 g2
    have g7 := List.mem_of_getElem? g7
    simp only [storeRec, List.mem_singleton] at g7; subst g7
    have g8 := List.mem_of_getElem? g8
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g8
    rcases g8 with rfl | rfl
    · rw [h3] at g6; simp [Op.mapR] at g6
    · rfl
  rw [Exec.address_unit h1, g5, hb1]
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have K := W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h2))
  have A := (K.item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) U.bare
  have key : ∀ l ∈ ld, ∃ g, l = gl ⟨S, u.1⟩ b0 g := by
    intro l hl
    have hp := U.place
    have := place_hits (X.setup u.1) (W.nums U.tag U.who) A (wr := true) (l := l) (.inr ⟨_, List.mem_singleton_self _, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), hl, rfl⟩) (p := .save b0 o0 y) (by unfold Item.place at hp; simpa [U.bare] using hp)
    obtain ⟨_, -, g, -, ⟨h, -⟩ | ⟨-, h⟩⟩ := this
    · cases h
    · exact ⟨g, h⟩
  cases ld with
  | nil =>
    rw [Exec.In, Exec.fp_unit h1, g5, hb1] at hl
    cases hl
  | cons l ld => obtain ⟨g, rfl⟩ := key l (List.mem_cons_self ..); exact ha g _ rfl

/-- **Before a leg does anything to a buffer that its launch writes, its poll has read zero.** -/
theorem Ways.Use.polled {n : Nat} {g : Glo} (U : W.Use e u j x it (.gl wr n g.term) wr') (hg : (wr, n, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) {c : Which} (ha : x.1.asks = some c) :
    ∃ it0 q, W.Asks u j x it0 c ∧ it0.o < it.o ∧ W.Asked u (W.base u j + it0.o) (c.word (W.who u) x.2) q ∧ X.H.BasePath q e := by
  have h1 := of_decide_eq_true (List.all_eq_true.1 asks_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag)))
  rw [ha] at h1
  obtain ⟨it0, h2, h3⟩ : ∃ it0 ∈ x.1.log.items, it0.asked = some (4, (Glo.count c).term, some (Glo.count c).term, true, true) := by
    have : (4, (Glo.count c).term, some (Glo.count c).term, true, true) ∈ x.1.log.items.filterMap Item.asked := by rw [h1]; simp
    simpa using List.mem_filterMap.1 this
  have A : W.Asks u j x it0 c := ⟨U.tag, ha, h2, h3⟩
  have h4 := List.all_eq_true.1 asks_first x.1 (Tag.mem_all _ (W.tag_ok u U.tag))
  rw [ha] at h4
  have h5 := List.all_eq_true.1 h4 it0 h2
  rw [h3] at h5
  have h6 := List.all_eq_true.1 h5 it U.item
  rw [U.place] at h6
  dsimp only at h6
  rw [Glo.count_of hc, Bool.false_or, Nat.blt_eq] at h6
  obtain ⟨⟨z, h7⟩, -, h8, -⟩ := U.direct hg hc hl
  obtain ⟨q, hq⟩ := A.asked h7 (by omega)
  exact ⟨it0, q, A, h6, hq, Run.path hq h7 (.inl (by omega)) (.inl (by unfold Ways.Asked at hq; simp [Exec.tcgen05, hq])) (.inl h8)⟩

theorem _root_.Lachesis.MegaMhc.HeapUse.line_of {u : Who} {rows : Nat} {n : Nat} {a : Term} (H : HeapUse u rows x (.gl wr n a) wr' b o) : ∃ g, (wr, n, g) ∈ x.1.heap ∧ a = g.term ∧ g.buf u = b ∧ wr = wr' := by
  rcases H with @⟨n, g, v, hg, hp, hv, hb, ho⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨-, hp, -, -, -⟩
  · cases hp; exact ⟨g, hg, rfl, hb.symm, rfl⟩
  all_goals cases hp

/-- **What a split stored is before what is done past the poll that hears of it.** -/
theorem Ways.Use.fed (U : W.Use e u j x it p true) (U' : W.Use f u' j' x' it' p' wr') (hκ : u'.1 = u.1) (H : HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p true b o) (H' : HeapUse (W.who u') (Job.rows ⟨S, u'.1⟩) x' p' wr' b o)
    (hc : b ≠ .counters) (hx : x.1.ticks = false) (hw : wr' = false ∨ x'.1.ticks = true) (hm : X.H.IsMemOp e) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) (hl' : X.H.In f (hp ⟨S, κ⟩ b o)) :
    X.H.Cause e f := by
  have hb := H.written.resolve_left hc
  obtain ⟨P, n, g, rfl, hg, hgb⟩ := H'.past (W.fits u') U'.who hw (by tauto)
  have hc' : g.buf (W.who u') ≠ .counters := hgb ▸ hc
  have hR : Job.rows ⟨S, u.1⟩ = Job.rows ⟨S, u'.1⟩ := by rw [hκ]
  have ht : (W.who u).tiles = (W.who u').tiles := by unfold Who.tiles; rw [W.rows_eq, W.rows_eq, hR]
  obtain ⟨s, hj, hs, h⟩ := P.tile (W.fits u) (W.fits u') ht (H.what (W.fits u) U.who hc) hx
  obtain ⟨⟨z, e1⟩, pf, cf, if0, a, ha, haf⟩ := U'.direct hg hc' hl'
  rw [hgb, hκ] at ha
  rcases h with ⟨h1, h2, h3, h4, n', g', rfl, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨it0, q, A, -, hq, h7⟩ := U'.polled hg hc' hl' h1
    obtain ⟨g1, hg1, e2, hb1, -⟩ := H.line_of
    have U2 := U
    rw [e2] at U2
    obtain ⟨⟨z', e3⟩, pe, ce, -, a', ha', hae⟩ := U2.direct hg1 (hb1 ▸ hc) hl
    rw [hb1] at ha'
    refine X.ha.base_cause ((A.mixed hq hκ.symm h2 h3 U.tag hj hs U.item U.place h6 e3 ce h4).trans h7) pe pf ?_
    rw [hae, haf, ← ha' 0 [gl ⟨S, u.1⟩ b 0] rfl, ← ha 0 [gl ⟨S, u.1⟩ b 0] rfl]
  · obtain ⟨it0, q, A, -, hq, h7⟩ := U'.polled hg hc' hl' h1
    rcases h4 with ⟨n', g', rfl, h5, h6⟩ | ⟨h5, b0, o0, y, rfl⟩
    · obtain ⟨g1, hg1, e2, hb1, -⟩ := H.line_of
      have U2 := U
      rw [e2] at U2
      obtain ⟨⟨z', e3⟩, pe, ce, -, a', ha', hae⟩ := U2.direct hg1 (hb1 ▸ hc) hl
      rw [hb1] at ha'
      refine X.ha.base_cause ((A.normed hq hκ.symm h2 U.tag hj hs U.item U.place h6 e3 ce h3).trans h7) pe pf ?_
      rw [hae, haf, ← ha' 0 [gl ⟨S, u.1⟩ b 0] rfl, ← ha 0 [gl ⟨S, u.1⟩ b 0] rfl]
    · obtain rfl : b = b0 := by
        rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> cases hp
        rfl
      obtain ⟨⟨i0, b', v, e3, e4, e5⟩, h8⟩ := U.taken hm hl
      obtain ⟨B, t, E, h9⟩ := A.copied hq hκ.symm h2 h5 U.tag hj hs U.item U.place (e := e) (by simp [Exec.issueOf, e3]) e5 (by simp [Exec.obj, Exec.acc?, e3, e4]; rfl) h3
      exact .inl (ProxyPreserved.cross (fun h => by rw [h, e1] at e3; cases e3) E.1.reach (.inr (.inr (.inr ⟨B, E.1, .inr E.2⟩))) (.inl pf) (h9.trans h7) ((h8 a ha).trans haf.symm))

/-- Two tickets that reach a byte of `y` are one thread's, at one leg. -/
theorem Ways.Use.sole (U : W.Use e u j x it p wr) (U' : W.Use f u' j' x' it' p' wr') (h1 : u.1 = κ) (h2 : u'.1 = κ) (H : HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p wr .y o) (H' : HeapUse (W.who u') (Job.rows ⟨S, u'.1⟩) x' p' wr' .y o)
    (hw : wr = false ∨ x.1.ticks = true) (hw' : wr' = false ∨ x'.1.ticks = true) (hl : X.H.In e (hp ⟨S, κ⟩ .y o)) (hl' : X.H.In f (hp ⟨S, κ⟩ .y o)) : u = u' ∧ j = j' ∧ x = x' := by
  obtain ⟨P, n, g, rfl, hg, hgb⟩ := H.past (W.fits u) U.who hw (by simp)
  obtain ⟨P', n', g', rfl, hg', hgb'⟩ := H'.past (W.fits u') U'.who hw' (by simp)
  have ask : ∀ {u : Threads S} {x : Tag × Spot}, Past (W.who u) x .y o → x.1.asks = some .ofNorm := by
    intro u x P
    cases P with
    | squares _ _ hb | products _ _ _ hb | preSquares _ _ _ hb => cases hb
    | y _ _ _ _ ha => exact ha
  obtain ⟨it0, q, A, -, hq, -⟩ := U.polled hg (hgb ▸ nofun) hl (ask P)
  obtain ⟨it1, q', A', -, hq', -⟩ := U'.polled hg' (hgb' ▸ nofun) hl' (ask P')
  have here : ∀ {u : Threads S} {i m : Nat} {q : X.E}, W.Asked u i m q → i ≤ (X.all u).length ∧ X.Here u i := by
    intro u i m q h
    unfold Ways.Asked at h
    obtain ⟨r, -, hr, -⟩ := Run.own_pos h
    exact ⟨(List.getElem?_eq_some_iff.1 hr).1.le, Run.here h⟩
  obtain ⟨h3, h4⟩ := here hq
  obtain ⟨h3', h4'⟩ := here hq'
  obtain ⟨h5, h6⟩ := P.task (W.fits u) (W.fits u') P'
  obtain ⟨h7, h8⟩ := task_one (W.fits u) (W.fits u') (A.small h3 h4) (A'.small h3' h4') h5
  obtain ⟨n, h9, h10, h11, -⟩ := A.hears h3 h4
  obtain ⟨n', h9', h10', h11', -⟩ := A'.hears h3' h4'
  rw [W.isB, W.isB] at h7
  rw [W.isL, W.isL] at h6
  obtain ⟨M, rfl⟩ := W.ticket_one h9 h9' (h2.trans h1.symm) h7.symm (by rw [← h10, ← h10', h8])
  obtain rfl : u = u' := by
    have := M.warp
    obtain ⟨κ1, b1, t1⟩ := u
    obtain ⟨κ2, b2, t2⟩ := u'
    dsimp only at *
    subst h1 h2
    obtain rfl := Fin.ext h7
    obtain rfl : t1 = t2 := Fin.ext (by omega)
    rfl
  obtain rfl : j = j' := by omega
  exact ⟨rfl, rfl, Option.some.inj (U.tag.symm.trans U'.tag)⟩

/-- **Two accesses of a byte of `y` past their polls** are of one thread and in order, if one writes. -/
theorem Ways.Use.ordered (U : W.Use e u j x it p true) (U' : W.Use f u' j' x' it' p' wr') (h1 : u.1 = κ) (h2 : u'.1 = κ) (H : HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p true .y o) (H' : HeapUse (W.who u') (Job.rows ⟨S, u'.1⟩) x' p' wr' .y o)
    (hw : x.1.ticks = true) (hw' : wr' = false ∨ x'.1.ticks = true) (hl : X.H.In e (hp ⟨S, κ⟩ .y o)) (hl' : X.H.In f (hp ⟨S, κ⟩ .y o)) (hne : e ≠ f) : X.H.Cause e f ∨ X.H.Cause f e := by
  obtain ⟨rfl, rfl, rfl⟩ := U.sole U' h1 h2 H H' (.inr hw) hw' hl hl'
  obtain ⟨-, n, g, rfl, hg, hgb⟩ := H.past (W.fits u) U.who (.inr hw) (by simp)
  obtain ⟨-, n', g', rfl, hg', hgb'⟩ := H'.past (W.fits u) U'.who hw' (by simp)
  have hc : g.buf (W.who u) ≠ .counters := hgb ▸ nofun
  have hc' : g'.buf (W.who u) ≠ .counters := hgb' ▸ nofun
  obtain ⟨⟨z, e1⟩, pe, ce, -, a, ha, hae⟩ := U.direct hg hc hl
  obtain ⟨⟨z', e2⟩, pf, cf, -, a', ha', haf⟩ := U'.direct hg' hc' hl'
  rw [hgb] at ha
  rw [hgb'] at ha'
  have ad : X.H.address e = X.H.address f := by rw [hae, haf, ← ha 0 [gl ⟨S, u.1⟩ .y 0] rfl, ← ha' 0 [gl ⟨S, u.1⟩ .y 0] rfl]
  rcases Nat.lt_trichotomy it.o it'.o with h | h | h
  · exact .inl (X.ha.base_cause (Run.path e1 e2 (.inl (by omega)) (.inl ce) (.inl cf)) pe pf ad)
  · exfalso
    have F := U'.step
    rw [← h] at F
    refine hne (U.once hg hc F hl hl')
  · exact .inr (X.ha.base_cause (Run.path e2 e1 (.inl (by omega)) (.inl cf) (.inl ce)) pf pe ad.symm)

theorem ticks_y {u : Who} (f : u.Fits) {rows j : Nat} {x : Tag × Spot} (a : u.At j x) {p : Place} {b : Buf} {o : Nat} (H : HeapUse u rows x p true b o) (hc : b ≠ .counters) (h : x.1.ticks = true) : b = .y := by
  cases H.what f a hc with
  | out _ _ _ _ _ hb => exact hb
  | square _ _ hx | product _ _ _ _ hx | preSquare _ _ _ hx | new _ _ hx | copy _ _ _ _ hx => rw [h] at hx; cases hx

variable (W)
include W
/-- **Two accesses of a byte of a buffer**, one of which writes, do not race. -/
theorem Ways.buffer_race (hc : b ≠ .counters) : ¬X.H.RaceAt (hp ⟨S, κ⟩ b o : Loc) := by
  rintro ⟨e, f, we, mf, ie, if_, le, lf, su, at_, h1, h2, -⟩
  have hne := Exec.ne_of_conflict we ie su at_
  obtain ⟨u, j, x, it, p, wr, k3, U, H⟩ := W.heap ie (.inr we) le
  obtain ⟨u', j', x', it', p', wr', k4, U', H'⟩ := W.heap if_ mf lf
  obtain rfl := U.writes.2 we
  have k1 := k3.resolve_left hc
  have k2 := k4.resolve_left hc
  clear k3 k4
  by_cases wf : X.H.Writes f
  · obtain rfl := U'.writes.2 wf
    rcases W.writers ie if_ (.inr we) mf we wf hc le lf with ⟨v, n, -, F, F'⟩ | ⟨rfl, v, v', i, i', y, y', c, c', q, q', k1, k2, U, U', H, H', T⟩
    · obtain ⟨rfl, rfl⟩ := U.step.same F
      have F2 := F'
      cases hp' : p with
      | gl st n a =>
        subst hp'
        obtain ⟨g, hg, rfl, hgb, rfl⟩ := H.line_of
        exact hne (U.once hg (hgb ▸ hc) F' le lf)
      | save b0 o0 y =>
        subst hp'
        have U2 : W.Use f u j x it (.save b0 o0 y) true := ⟨U.tag, U.who, U.item, U.place, F', iff_of_true rfl wf⟩
        obtain ⟨⟨i0, b1, s, e1, e2, e3⟩, -⟩ := U.taken (.inr we) le
        obtain ⟨⟨i1, b2, s', e1', e2', e3'⟩, -⟩ := U2.taken mf lf
        obtain ⟨r, hr, ls, ld, v, rfl⟩ := U.record
        obtain rfl := (Run.own_one u hr rfl e3 e3').1
        have := su ⟨i0, by simp [Exec.issueOf, e1], by simp [Exec.issueOf, e1']⟩
        simp [Exec.operand?, Exec.acc?, e1', e2', Op.operand?] at this
      | _ => subst hp'; rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)
    · cases T with
      | after t t' => exact h2 (U'.fed U (k1.trans k2.symm) H' H nofun t' (.inr t) mf lf le)
      | before t t' => exact h1 (U.fed U' (k2.trans k1.symm) H H' nofun t (.inr t') (.inr we) le lf)
      | again t t' => rcases U.ordered U' k1 k2 H H' t (.inr t') le lf hne with h | h; exacts [h1 h, h2 h]
  · obtain rfl : wr' = false := by cases wr'; exacts [rfl, (wf (U'.writes.1 rfl)).elim]
    cases t : x.1.ticks with
    | false => exact h1 (U.fed U' (k2.trans k1.symm) H H' hc t (.inl rfl) (.inr we) le lf)
    | true =>
      obtain rfl := ticks_y (W.fits u) U.who H hc t
      rcases U.ordered U' k1 k2 H H' t (.inl rfl) le lf hne with h | h; exacts [h1 h, h2 h]

/-- Whatever place of the memory an access names is a byte of a launch's buffer. -/
theorem Ways.heap_place {y : Option Nat} {i o : Nat} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e ((y, .heap i o) : Loc)) : ∃ (κ : Fin S.launches.length) (b : Buf), ((y, .heap i o) : Loc) = hp ⟨S, κ⟩ b o := by
  obtain ⟨u, j, x, it, p, wr, U, h⟩ := W.touches hi hm
  obtain ⟨l', h1, h2⟩ := h _ hl
  rcases h2.kind with ⟨l0, rfl, h3, h4, -⟩ | ⟨o', rfl⟩ | ⟨b', o', rfl⟩ | ⟨q, j', rfl⟩
  · rw [Launches.byte_own h3] at h1; exact (h3 i o (congrArg Prod.snd h1)).elim
  · rw [byte_sm (k := ⟨S, u.1⟩)] at h1; simp [sm] at h1
  · rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem] at h1
    refine ⟨u.1, b', ?_⟩
    have : o' = o := by simp [hp] at h1; exact h1.2.2
    subst this; exact h1.symm
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h1; simp at h1

end
end Lachesis.MegaMhc
