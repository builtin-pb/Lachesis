import Kernels.MegaMhc.Bars
import Kernels.MegaMhc.Muster
import Kernels.MegaMhc.Cross
import Kernels.MegaMhc.Records
import Kernels.MegaMhc.Shared
import Kernels.MegaMhc.Ranks
import Kernels.MegaMhc.Begin
import Proofs.Kit.Warp.Protect
import Kernels.MegaMoeEightGpus.WordM

/-! # The words of the machine are safe

Each use of a warp's meeting, of a named barrier or of an mbarrier reads the object that is there, so nothing overwrites one unread; and what it finds is a state in which its operation is defined. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

/-! ## Nothing takes a barrier's word for data -/

theorem put_low {b : Buf} {o u n : Nat} (hu : u < 2 ^ n) (hn : 7 ≤ n) : put b o u < o + 2 ^ n := by
  have h1 : (o + u) / 128 % b.mix * 16 < 2 ^ 7 := by
    have : 0 < b.mix ∧ b.mix ≤ 8 := by cases b <;> decide
    have := Nat.mod_lt ((o + u) / 128) this.1
    omega
  exact Nat.add_lt_add_left (Nat.xor_lt_two_pow hu (h1.trans_le (Nat.pow_le_pow_right (by decide) hn))) o
set_option maxRecDepth 100000 in
private theorem word_marks : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm _ 8 _ .none) => it.mark.elim false fun m => (match m.k with | .cp _ => false | _ => true) | _ => true) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem lane_ways : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm _ _ _ (.row a)) => Nat.blt a 8 | some (.sm _ _ _ (.comb a)) => Nat.blt a 4 | _ => true) = true := by decide +kernel

variable {S : Launches} {X : Run S}

namespace Run
theorem own_space {κ : Fin S.launches.length} {p : Front.Loc} : X.H.space ((some κ.val, p) : Loc) = S.launches[κ].d.V.spaceOf p := by
  rw [X.he.space]
  change ((some κ.val).bind (S.launches[·]?)).elim Space.global (fun g => g.d.V.spaceOf p) = _
  rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl

/-- An access is on behalf of the block of its thread. -/
theorem origin (X : Run S) {e : X.E} {u : Threads S} (h : X.H.thOf e = some u) : X.H.originCta e = (u.1.val, u.2.1.val) := by
  rw [← Guide.cta_of (X := X) u]
  cases he : X.H.ev e with
  | init => simp [thOf, he] at h
  | own v r k x => obtain rfl : v = u := by simpa [thOf, he] using h
                   simp [Exec.originCta, Exec.ctaOf, he, thOf]
  | unit i b =>
    obtain ⟨v, _, _, _, _, _, _, _, _, _, h4, -⟩ := Run.unit_pos he
    obtain rfl : v = u := by simpa [thOf, he, h4] using h
    simp [Exec.originCta, Exec.ctaOf, he, h4, thOf]

/-- **The words of a warp's meetings.** -/
theorem safe_meet (X : Run S) (κ : Fin S.launches.length) (c w μ n : Nat) {done : Prop} : X.H.Protected ((some κ.val, .meet c w μ n) : Loc) done := by
  have lone : (sid S).Lone ((some κ.val, .meet c w μ n) : Loc) := Launches.lone nofun
  have hC := MegaMoeEightGpus.Crew.meet_counted (K := ⟨S, κ⟩) X.later X.he c w μ n
  exact .resource (by rw [X.own_space]; rfl) hC.reads hC.atomic (fun _ hl _ h => hC.defined X.he X.ha hl h) fun _ _ hw _ hl _ => hC.owed X.he X.ha hw hl
end Run

namespace Ways
variable (W : Ways X)

/-- **What is read past the slots**: a barrier's word, or the base of Tensor Memory. -/
theorem Use.past_slots {W : Ways X} {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {o : Nat} (U : W.Use e u j x it p false) (D : SharedUse (W.who u) x.1 p false o) (ho : 226304 ≤ o) :
    (o < 226584 ∧ ∃ a, p = .sm a 8 (o - o % 8) .none) ∨ 226584 ≤ o ∧ (∃ r i, x.1 = .go r i) ∧ p = .sm false 4 226584 .none := by
  have f := W.fits u
  have L : laneRow (W.who u).w (W.who u).l < 64 := by have := f.w; have := f.l; unfold laneRow; omega
  cases D with
  | barrier hp hb => exact .inl ⟨hb.2, hp.resolve_right fun h => by cases h.1⟩
  | newResidual _ hk _ _ hv h => rw [h] at ho; have := ho.trans_lt (put_low (n := 15) hv (by decide)); omega
  | y _ hk _ _ hv h => rw [h] at ho; have := ho.trans_lt (put_low (n := 13) hv (by decide)); omega
  | mul _ hk _ _ hm h => rw [h] at ho; have := ho.trans_lt (put_low (n := 14) (by omega) (by decide)); omega
  | row _ hk hp hv h | rowX _ hk hp hv h =>
    subst hp
    have hc := List.all_eq_true.1 (List.all_eq_true.1 lane_ways x.1 (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
    rw [U.place, Nat.blt_eq] at hc
    have q1 := Nat.xor_lt_two_pow (n := 3) (show (W.who u).l / 4 < 2 ^ 3 by have := f.l; omega) hc
    simp only [Rel.at] at h; omega
  | comb _ hk hp _ hv h =>
    have q1 := Nat.xor_lt_two_pow (n := 2) (show (W.who u).l / 8 < 2 ^ 2 by have := f.l; omega) hk.2
    simp only [Rel.at] at h; omega
  | prePost _ hb _ _ _ hv h => rcases hb with rfl | rfl <;> simp only [Rel.at, Buf.slots] at h <;> omega
  | drain _ _ _ _ hv h | lane _ _ _ _ hv h => have := f.l; simp only [Rel.at] at h; omega
  | getBase ht hp _ _ h => exact .inr ⟨by omega, ⟨_, _, ht⟩, hp⟩
  | residual _ _ _ h | x _ _ _ h | fn _ _ _ h | coef _ _ _ h | sum _ _ _ h | setBase _ _ h | setTicket _ _ h | ticket _ _ h => cases h

include W in
/-- **Nothing takes a barrier's word for data.** -/
theorem asks {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {c o : Nat} (ho : 226304 ≤ o ∧ o < 226584) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) : X.H.Writes e ∨ X.H.Reads e ∧ X.H.obj e = true := by
  by_cases hw : X.H.Writes e
  · exact .inl hw
  refine .inr ⟨hm.resolve_right hw, ?_⟩
  obtain ⟨t, j, x, it, p, wr, rfl, U, D⟩ := W.shared hi hm hl
  have hwr : wr = false := by cases wr <;> first | rfl | exact (hw (U.writes.1 rfl)).elim
  have hb : ∃ a, p = .sm a 8 (o - o % 8) .none := by
    subst hwr
    exact ((U.past_slots D ho.1).resolve_right fun h => by omega).2
  obtain ⟨a, rfl⟩ := hb
  have hc := List.all_eq_true.1 (List.all_eq_true.1 word_marks x.1 (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
  rw [U.place] at hc
  cases hk : it.mark with
  | none => rw [hk] at hc; cases hc
  | some m =>
    rw [hk] at hc
    have hok := W.tag_ok _ U.tag
    have hmem := (Tag.mark_mem hok).2 ⟨it, U.item, hk⟩
    have M : W.Marks ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o) m := ⟨j, x, U.tag, hmem, by rw [Item.mark_o hk (Tag.mark_in hok hmem).2]⟩
    rcases U.step with ⟨k, z, h⟩ | ⟨i0, b, z, h, h'⟩
    · obtain ⟨r, n, hr, h3⟩ := Run.own_pos h
      have R := W.mark_rec _ M hr (Run.here h)
      obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
      have h4 := List.mem_of_getElem? h4
      have h5 := List.mem_of_getElem? h5
      obtain ⟨o0, x0, k'⟩ := m
      cases k' <;> simp only [Mark.Rec, reduceCtorEq, Option.elim, Bool.false_eq_true] at R hc
      · obtain ⟨_, rfl⟩ := R; simp at h4; subst h4; simp at h5; subst h5; exact (hw (by simp [Exec.Writes, acc?, h, Op.writes])).elim
      · obtain ⟨_, rfl⟩ := R; simp at h4; subst h4; simp at h5; subst h5; exact (hw (by simp [Exec.Writes, acc?, h, Op.writes])).elim
      · obtain ⟨_, rfl⟩ := R; simp at h4; subst h4; simp at h5; subst h5; simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, h] at hm
      · obtain ⟨_, _, rfl⟩ := R; simp at h4; rcases h4 with rfl | rfl <;> simp at h5 <;> subst h5 <;> simp [Exec.obj, acc?, h, Op.obj, Cond.obj]
    · obtain ⟨u', i', n, jj, r, b0, z', name, hr, h2, h3, -, h6, -⟩ := Run.unit_pos h
      rw [h'] at h3
      injection h3 with h3 h7
      cases h3; cases h7
      have R := W.mark_rec _ M hr (Run.here h')
      obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
      have h4 := List.mem_of_getElem? h4
      have h5 := List.mem_of_getElem? h5
      obtain ⟨o0, x0, k'⟩ := m
      cases k' <;> simp only [Mark.Rec, reduceCtorEq, Option.elim, Bool.false_eq_true] at R hc
      · obtain ⟨_, rfl⟩ := R; simp at h4
      · obtain ⟨_, rfl⟩ := R; simp at h4
      · obtain ⟨_, rfl⟩ := R; simp at h4; subst h4; simp at h5; subst h5
        injection h6 with h6 h9
        rcases b with ⟨fp, op⟩
        cases op <;> simp [Op.mapR, Access.signal] at h9
        exact (hw (by simp [Exec.Writes, acc?, h, Op.writes])).elim
      · obtain ⟨_, _, rfl⟩ := R; simp at h4

include W in
/-- **The words of a block's barriers for a group of warps.** -/
theorem safe_group (κ : Fin S.launches.length) (c : Nat) {b : BarId} (hb : b.val ≠ 0) {done : Prop} : X.H.Protected (barOf κ c b) done := by
  have R := W.bar_rules
  have mode {a : X.E} (hi : ¬X.H.IsInit a) (hl : X.H.In a (barOf κ c b)) : X.H.Reads a ∧ X.H.obj a = true ∧ X.H.fp a = [barOf κ c b] := by
    have lone : (sid S).Lone (barOf κ c b) := Launches.lone nofun
    rcases W.bar_event hb hl hi with ⟨_, _, _, _, _, -, -, -, -, D⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, D⟩ <;>
      exact ⟨by simp [Exec.Reads, acc?, D, Op.reads], by simp [Exec.obj, acc?, D, Op.obj, Upd.obj, Cond.obj], by rw [fp_own D]; simp [Ev.fp, lone.byte]⟩
  have st {a : X.E} (hi : ¬X.H.IsInit a) (hl : X.H.In a (barOf κ c b)) : ∃ m T, X.H.rv a = (Mode.bar 128 128).state m T := by
    obtain ⟨z0, hz⟩ := W.bar_word (w := ⟨κ, c, b⟩) ⟨a, (W.bar_event hb hl hi).imp_left fun ⟨n, p, h⟩ => ⟨n, p, h⟩⟩
    obtain ⟨h1, h2, h3⟩ := mode hi hl
    have hr : Plan.Reading X.H z0 a := ⟨h1, hi, .inl h2, (W.bar_event hb hl hi).elim (fun h => hz.arr a h) fun h => hz.wait a h⟩
    obtain ⟨s, hs⟩ := hz.source R X.ha hr (R.earlier X.ha _)
    have ih : (W.barP).EarlierGood X.H a := fun _ _ => R.good X.ha _
    obtain ⟨m, T, hh⟩ := ih.history R X.ha hz hr hs
    exact ⟨m, T, hh.read X.ha hz hr hs⟩
  refine .resource (by rw [X.own_space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩) (fun {a} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · rcases W.bar_event hb hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, D⟩
    · exact ((R.good X.ha a).arr h).defined op hop
    · obtain ⟨m, T, hs⟩ := st hi hl
      simp [Exec.rv, acc?, D, Op.mapR, Op.rv?] at hs
      subst hs
      simp [acc?, D, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state]
  · rcases W.bar_event hb hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, D⟩
    · obtain ⟨m', T, hh⟩ := ((R.good X.ha a).arr h).history
      rw [hh.value]; rfl
    · simp [Exec.Writes, acc?, D, Op.writes] at hw

include W in
/-- **The word of a block's own barrier.** -/
theorem safe_block (κ : Fin S.launches.length) {c : Nat} (hc : c < 148) {done : Prop} : X.H.Protected ((some κ.val, .bar c 0) : Loc) done := by
  classical
  have lone : (sid S).Lone ((some κ.val, .bar c 0) : Loc) := Launches.lone nofun
  have hw := W.word κ c hc
  refine .resource (by rw [X.own_space]; rfl) (fun {e} hm hi hl => ?_) (fun ha hb hi hj hl hl' => ?_) (fun {e} hi hl op hop => ?_) fun _ a hw' hi hl _ => ?_
  · obtain ⟨u, i, -, -, -, ⟨v, h⟩ | ⟨p, v, h⟩⟩ := W.bar_ev hl hi <;> simp [Exec.Reads, Exec.obj, acc?, h, Guide.comes, Guide.stays, Op.reads, Op.obj, Upd.obj, Cond.obj]
  · exact hw.atomic hl hl' hi hj
  · obtain ⟨t, ht, ha | ⟨p, hb⟩⟩ := hw.acc _ hl hi
    · obtain ⟨s, h1, -, h3, h4, -⟩ := hw.inv X.ha _ _ ha
      obtain ⟨r, k, v, h⟩ := ha
      simp only [Exec.rv, acc?, h, Op.rv?] at h1
      simp only [acc?, h, Option.mem_def, Option.some.injEq] at hop
      subst hop
      have h1 : v = .bar s := h1
      subst h1
      have : (s.arrive (0, none) 0 768 1).isSome = true := by unfold BarState.arrive; rw [ite_eq_left h4]; rfl
      simpa [Op.defined, Op.mapR, Upd.eval] using this
    · obtain ⟨hr, hl', -⟩ := BarWord.wait_ev hb
      obtain ⟨s, h1, -⟩ := hw.rv_bar X.ha hr hl'
      obtain ⟨r, k, v, h⟩ := hb
      simp only [Exec.rv, acc?, h, Op.rv?] at h1
      simp only [acc?, h, Option.mem_def, Option.some.injEq] at hop
      subst hop
      have h1 : v = .bar s := h1
      subst h1; rfl
  · obtain ⟨s, h, -⟩ := hw.wv_bar X.ha hw' hl
    rw [h]; rfl

/-- **The bytes of a block's mbarriers.** -/
theorem safe_word (B : W.Begun) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : 226304 ≤ o ∧ o < 226584) {done : Prop} : X.H.Protected (sm ⟨S, κ⟩ c o) done := by
  obtain ⟨hs, hh⟩ := X.sm_place κ c o
  have near : ∀ {e : X.E}, ¬X.H.Remote e (sm ⟨S, κ⟩ c o) := fun {e} hr => by
    obtain ⟨t, rfl, -, h2⟩ := X.at_sm hr.not_init hr.1 hr.2.1
    exact hr.2.2.2 ((X.origin h2).trans hh.symm)
  have sp : X.H.space (sm ⟨S, κ⟩ c o) ≠ .local := by rw [hs]; decide
  have start : ∀ {w : X.E}, X.H.IsInit w → X.H.In w (sm ⟨S, κ⟩ c o) → X.H.wv w = .leftover := by
    rintro w ⟨l, v, h⟩ hl
    obtain rfl : sm ⟨S, κ⟩ c o = l := by simpa [Exec.In, Exec.fp, h] using hl
    rw [show X.H.wv w = v by simp [Exec.wv, h], X.he.initial_value h]; exact Setup.init_sm (k := ⟨S, κ⟩) c o
  have uses : ∀ {e : X.E}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e (sm ⟨S, κ⟩ c o) → ∃ u i m, u.1 = κ ∧ u.2.1.val = c ∧ W.Marks u i m ∧ m.a - 1024 ≤ o ∧ o < m.a - 1024 + 8 ∧ Uses X u i m e :=
    fun hi hm hl => W.touch hi ((W.asks hi hm ho hl).imp_right fun h => ⟨h.1, .inl h.2⟩) ho hl
  have fresh : ∀ {u i m} {e : X.E}, m.k.inits = true → Uses X u i m e → ∃ t r k fp c, X.H.ev e = .own t r k (.acc ⟨fp, .fresh c⟩) := by
    rintro u i ⟨o', x', k'⟩ e hk (h | ⟨_, _, h1, -⟩)
    · cases k' <;> first | (cases hk; done) | (obtain ⟨_, h⟩ := h; exact ⟨_, _, _, _, _, h⟩)
    · rw [h1] at hk; cases hk
  by_cases h : ∃ e u i m, ¬X.H.IsInit e ∧ X.H.In e (sm ⟨S, κ⟩ c o) ∧ u.1 = κ ∧ u.2.1.val = c ∧ W.Marks u i m ∧ m.a - 1024 ≤ o ∧ o < m.a - 1024 + 8 ∧ Uses X u i m e ∧ m.k.inits = false
  · obtain ⟨e0, u, i, m, i0, l0, rfl, rfl, c3, c4, c5, c6, hk⟩ := h
    obtain ⟨_, _, _, h0⟩ := c6.root
    obtain ⟨z, in_z, Z⟩ := W.begun_at c3 hk h0
    have hz : X.H.In z (sm ⟨S, u.1⟩ u.2.1.val o) := (in_z _).2 (by have := (c6.is hk).1; unfold Exec.In at l0; rwa [this] at l0)
    refine Z.guarded B.rules X.ha (l := sm ⟨S, u.1⟩ u.2.1.val o) ?_ hz rfl (fun {e} hi hm hl => ?_) (fun h1 h2 => by rw [start h1 h2]; rfl) sp fun _ _ h => (near h).elim
    · have hiz : ¬X.H.IsInit z := fun h => by have := Z.value; rw [start h hz] at this; cases this
      obtain ⟨_, _, m1, -, -, -, -, -, d6⟩ := uses hiz (.inr Z.writes) hz
      exact fresh (Bool.eq_true_of_not_eq_false fun hk => Z.fresh (d6.reads hk)) d6
    · obtain ⟨u1, i1, m1, d1, d2, d3, d4, d5, d6⟩ := uses hi hm hl
      cases hk1 : m1.k.inits with
      | true =>
        left
        obtain ⟨_, _, _, _, _, h2⟩ := fresh hk1 d6
        have wa : X.H.Writes e := by simp [Exec.Writes, Exec.acc?, h2, Op.writes]
        rcases Z.cover e wa ⟨_, hl, hz⟩ (B.rules.earlier X.ha e) with h1 | h1 | h1
        · exact (hi h1.1).elim
        · exact h1
        · have := B.rules.good X.ha e
          obtain ⟨n, p, u2, i2, m2, -, -, -, h4, h5, -, -, h6⟩ := h1
          have := Uses.reads (by cases hh : m2.k <;> rw [hh] at h5 <;> first | rfl | cases h5) (.inl h6)
          simp [Exec.Reads, Exec.acc?, h2, Op.reads] at this
      | false =>
        right
        have hx : m1.a = m.a := word_one (W.marks_word _ d3) (W.marks_word _ c3) ⟨d4, d5⟩ ⟨c4, c5⟩
        obtain ⟨e1, e2, e3, e4⟩ := d6.is hk1
        refine ⟨d6.reads hk1, e2, fun l => by rw [in_z, Exec.In, e1, wd_eq d1 d2 hx], ?_⟩
        obtain ⟨o', x', k'⟩ := m1
        rcases d6 with h | ⟨b, v, h1, h⟩
        · cases k' <;> first | (cases hk1; done) | skip
          · obtain ⟨_, h⟩ := h; exact .inl (by simp [Exec.Writes, acc?, h, Op.writes])
          · obtain ⟨_, _, _, h⟩ := h; exact .inl (by simp [Exec.Writes, acc?, h, Op.writes, Access.signal])
          · obtain ⟨_, _, _, h⟩ := h; exact .inl (by simp [Exec.Writes, acc?, h, Op.writes, Access.signal])
          · obtain ⟨_, h⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, _, _, _, h⟩)
        · exact .inr (.inr ⟨_, _, _, _, _, _, _, h⟩)
  · have all : ∀ {e : X.E}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e (sm ⟨S, κ⟩ c o) → ∃ t r k fp c, X.H.ev e = .own t r k (.acc ⟨fp, .fresh c⟩) := fun {e} hi hm hl => by
      obtain ⟨u, i, m, c1, c2, c3, c4, c5, c6⟩ := uses hi hm hl
      refine fresh (Bool.eq_true_of_not_eq_false fun hk => h ⟨e, u, i, m, hi, hl, c1, c2, c3, c4, c5, c6, hk⟩) c6
    have wo : ∀ {e : X.E}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e (sm ⟨S, κ⟩ c o) → ¬X.H.Reads e ∧ X.H.Writes e := fun hi hm hl => by
      obtain ⟨_, _, _, _, _, h⟩ := all hi hm hl
      simp [Exec.Reads, Exec.Writes, acc?, h, Op.reads, Op.writes]
    have one : ∀ {a b : X.E}, ¬X.H.IsInit a → ¬X.H.IsInit b → X.H.IsMemOp a → X.H.IsMemOp b → X.H.In a (sm ⟨S, κ⟩ c o) → X.H.In b (sm ⟨S, κ⟩ c o) → a = b := fun {a b} ia ib ma mb la lb => by
      obtain ⟨u, i, m, c1, c2, c3, c4, c5, c6⟩ := uses ia ma la
      obtain ⟨u', i', m', d1, d2, d3, d4, d5, d6⟩ := uses ib mb lb
      have hk : m.k.inits = true := Bool.eq_true_of_not_eq_false fun hk => h ⟨a, u, i, m, ia, la, c1, c2, c3, c4, c5, c6, hk⟩
      have hk' : m'.k.inits = true := Bool.eq_true_of_not_eq_false fun hk => h ⟨b, u', i', m', ib, lb, d1, d2, d3, d4, d5, d6, hk⟩
      have hx : m.a = m'.a := word_one (W.marks_word u c3) (W.marks_word u' d3) ⟨c4, c5⟩ ⟨d4, d5⟩
      obtain ⟨-, e2, e3, -, -⟩ := W.made c3 hk
      obtain ⟨-, g2, g3, -, g5⟩ := W.made d3 hk'
      obtain rfl : u = u' := W.maker_one (c1.trans d1.symm) (c2.trans d2.symm) (by rw [e2, g2, hx]) e3 g3
      obtain rfl := g5 c3 hk hx
      obtain rfl := W.marks_one u c3 d3
      rcases c6 with c6 | ⟨_, _, c6, -⟩
      · rcases d6 with d6 | ⟨_, _, d6, -⟩
        · exact W.does_one u c3 c6 d6
        · rw [d6] at hk; cases hk
      · rw [c6] at hk; cases hk
    refine ⟨fun {a b} hne ha hb ia ib la lb _ => ?_, fun h1 h2 _ h3 => ((wo h2 (.inl h1) h3).1 h1).elim, fun _ {e} hi hm hl op hop => ?_, fun {a b} hco _ ho' hb ib la lb => ?_, fun _ _ _ _ _ _ => sp, fun _ _ h => (near h).elim, fun _ _ a ha hi hl _ => ?_⟩
    · exact (hne (one ia ib (.inr ha) hb la lb)).elim
    · obtain ⟨_, _, _, _, _, h⟩ := all hi hm hl
      simp only [acc?, h, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
    · have wa := (X.ha.wf.co_wf _ _ hco).1
      by_cases ia : X.H.IsInit a
      · rw [start ia la] at ho'; cases ho'
      · obtain rfl := one ia ib (.inr wa) (.inr hb.1) la lb; exact X.ha.wf.co_irrefl _ hco
    · obtain ⟨_, _, _, _, _, h⟩ := all hi (.inr ha) hl
      simp only [Exec.wv, h, acc?, Option.some.injEq]; rfl
end Ways
end Lachesis.MegaMhc
