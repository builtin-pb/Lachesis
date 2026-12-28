import Kernels.MegaMhc.Sources

/-! # What a ticket finds in `y`

The elected lane of warp 3 copies each split's columns of `y` before it tells Norm: so a byte of `y` that a ticket reads has been copied, and the copy is before the read (`Ways.y_read`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat}
include h
/-- The record of a store of a box. -/
theorem save_rec (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {b : Buf} {o : Nat} {x : Box} (hp : place i as = some (.save b o x)) :
    ∃ ls v, r = storeRec ls (((List.range b.box).filterMap (b.at k.rows (x.coords t.1.val d))).map (gl k b)) v := by
  unfold place at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2
  · split at hp <;> cases hp
  · cases hp
  · cases hp
  · next hs =>
    split at hp
    · obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at h2
      split at h2
      · obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2; cases h3
      · cases h2
    · next x1 x2 a D cs _ =>
      obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨rfl, hb⟩ := tileOf_eq h1
      dsimp only at h2
      split at h2
      · next hc =>
        obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have hcs : x.terms = cs := by simpa using List.find?_some hx
        have hx := List.mem_of_find?_eq_some hx
        rw [List.map_cons, List.map_cons, show (Term.lit D).eval ρ = 1024 + (D - 1024) by change D = _; omega] at A
        obtain ⟨g1, g2, g3⟩ := coords_ok (T := k.rows) (List.mem_of_getElem? hb) hx (h.cta t) n.split.2.1
        rw [← hcs, Box.eval n.block n.split.1 n.split.2.2.1 n.split.2.2.2 (h.cta t) n.split.2.1 hx] at A
        obtain ⟨v, e⟩ := At.store h hb A hc.2.1 hc.2.2 g1 g2 g3
        exact ⟨_, v, e⟩
      · cases h2
    · dsimp only at hp
      split at hp
      · obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.1 hp; obtain ⟨_, -, h2⟩ := Option.map_eq_some_iff.1 h2; cases h2
      · cases hp
    · split at hp
      · obtain ⟨_, -, h2⟩ := Option.map_eq_some_iff.1 hp; cases h2
      · cases hp
    · split at hp
      · obtain ⟨_, -, h2⟩ := Option.map_eq_some_iff.1 hp; cases h2
      · cases hp
    all_goals cases hp
end

set_option maxRecDepth 100000 in
theorem saves_all : (Tag.all.all fun t => match t with
    | .coef true last _ => [true, false].all fun z0 => (List.range 4).all fun k => t.log.items.any fun it => match it.place with
      | some (.save b _ (.big k' z)) => decide (b = if z0 then .newResidual else .y) && Nat.beq k' k && z == z0 && Nat.blt it.o (if last then 301 else 333)
      | _ => false
    | _ => true) = true := by decide +kernel

section
variable {S : Launches} {X : Run S} {W : Ways X} {e f : X.E} {u v : Threads S} {j j' : Nat} {x y : Tag × Spot} {it it' : Item} {p : Place} {wr : Bool} {κ : Fin S.launches.length} {b : Buf} {o : Nat}

theorem _root_.Lachesis.MegaMhc.HeapUse.off_of {u : Who} {rows n : Nat} {a : Term} {wr' : Bool} (H : HeapUse u rows x (.gl wr n a) wr' b o) : ∃ g v, (wr, n, g) ∈ x.1.heap ∧ v < n ∧ g.buf u = b ∧ o = g.off u x.2 + v := by
  rcases H with @⟨n, g, v, hg, hp, hv, hb, ho⟩ | ⟨-, -, hp, -, -, -, -⟩ | ⟨-, hp, -, -, -⟩ | ⟨-, hp, -, -, -⟩
  · cases hp; exact ⟨g, v, hg, hv, hb.symm, ho⟩
  all_goals cases hp

/-- A copy that its thread is past is in the execution, with each of its bytes. -/
theorem Ways.laid_copy (hy : W.tag v j = some y) (hit : it ∈ y.1.log.items) {o0 : Nat} {z : Box} (hp : it.place = some (.save b o0 z)) (hi : W.base v j + it.o < (X.all v).length) (hh : X.Here v (W.base v j + it.o + 1))
    {a : Nat} (ha : a < b.box) (ho : b.at (Job.rows ⟨S, v.1⟩) (z.coords v.2.1.val y.2.d) a = some o) :
    ∃ e i0, W.Use e v j y it (.save b o0 z) true ∧ X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (MegaMhc.hp ⟨S, v.1⟩ b o) ∧ X.H.ev i0 = .own v (v, W.base v j + it.o) 0 (.issue .bulkGroup) := by
  have hr := List.getElem?_eq_getElem hi
  generalize (X.all v)[W.base v j + it.o] = rec at hr
  have hbare : it.on = none := by unfold Item.place at hp; cases h : it.on with | none => rfl | some => simp [h] at hp
  have K := W.leg v hy (m := it.o) (by omega) (W.paid v _ hi.le (hh.mono (by omega)))
  have Ac := (K.item it hit le_rfl hi).at_ (W.coded v) ((W.tape v).next hr) hbare
  have hwho := Who.at_of (W.fits v).w hy
  obtain ⟨ls, val, hrec⟩ := save_rec (X.setup v.1) (W.nums hy hwho) Ac (by unfold Item.place at hp; simpa [hbare] using hp)
  have hz : ownAt X.all v (W.base v j + it.o) 0 0 = some (.issue .bulkGroup) := by unfold ownAt; rw [hr, hrec]; rfl
  obtain ⟨i0, hi0⟩ := hh _ (Nat.lt_succ_self _) 0 0 _ hz
  obtain ⟨e', i2, b2, k1, k2, nm, k3⟩ := X.units hi0 hr (u := 0) (j' := 1) (b0 := _) (by rw [hrec]; rfl) hz
  have hin : X.H.In e' (MegaMhc.hp ⟨S, v.1⟩ b o) := by
    have k4 := congrArg Access.fp k3
    dsimp only at k4
    rw [Exec.In, Exec.fp_unit k1, k4]
    exact List.mem_map.2 ⟨gl ⟨S, v.1⟩ b o, List.mem_map.2 ⟨o, List.mem_filterMap.2 ⟨a, List.mem_range.2 ha, ho⟩, rfl⟩, byte_gl (k := ⟨S, v.1⟩) _ _ (X.setup v.1).mem⟩
  have hwr : X.H.Writes e' := by
    have := congrArg (fun a : Access MegaMhc.Loc _ .unit => a.op.writes) k3
    simp only [Exec.Writes, Exec.acc?, k1]
    obtain ⟨fp, op⟩ := b2
    cases op <;> simp_all [Op.writes, Op.mapR]
  exact ⟨e', i2, ⟨hy, hwho, hit, hp, .inr ⟨_, _, _, k1, k2⟩, iff_of_true rfl hwr⟩, hwr, (by rintro ⟨_, _, h⟩; rw [k1] at h; cases h), hin, k2⟩

/-- **Each byte of `y` that a ticket touches was copied there.** -/
theorem Ways.Use.copy (U : W.Use f u j x it p wr) (H : HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p wr .y o) (hw : wr = false ∨ x.1.ticks = true) (hl : X.H.In f (hp ⟨S, u.1⟩ .y o)) :
    ∃ e v j' y it' o0 a i0, v.1 = u.1 ∧ W.Use e v j' y it' (.save .y o0 a) true ∧ y.1.ticks = false ∧ X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, u.1⟩ .y o) ∧ X.H.ev i0 = .own v (v, W.base v j' + it'.o) 0 (.issue .bulkGroup) := by
  obtain ⟨P, n, g, rfl, hg, hgb⟩ := H.past (W.fits u) U.who hw (by simp)
  have hc : g.buf (W.who u) ≠ .counters := hgb ▸ nofun
  have hlt : o < Buf.y.bytes (Job.rows ⟨S, u.1⟩) := by
    obtain ⟨g1, v, hg1, hv, hb, ho⟩ := H.off_of
    have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg1).2
    rw [hb, W.rows_eq] at this; omega
  have hlt : o < 10240 * Job.rows ⟨S, u.1⟩ := by simp only [Buf.bytes] at hlt; omega
  cases P with
  | squares _ _ hb | products _ _ _ hb | preSquares _ _ _ hb => cases hb
  | y m e v z ha hx hb ht hm hz hv ho =>
  have h1 : ∀ r < 3, ∀ m < partLen r, partAt r + 256 * m + 256 ≤ 5120 := by decide
  have h2 := h1 _ (Nat.mod_lt _ (by omega)) _ hm
  have hL := (W.fits u).l
  have hT : o / 10240 / 64 = pairOf (W.who u) x.2 / 32 := by omega
  have hrow : o / 10240 < Job.rows ⟨S, u.1⟩ := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = 20 * (o / 10240 / 64) + o % 10240 / 512 := ⟨_, rfl⟩
  obtain ⟨it0, q, A, -, hq, -⟩ := U.polled hg hc hl ha
  obtain ⟨v1, e1, e2, e3, e4⟩ := W.maker_there (κ := u.1) ⟨d % 148, lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) (X.setup u.1).nctas.symm⟩ (w := 3) (by omega)
  have e2 : (W.who v1).b = d % 148 := (W.isB v1).trans e2
  have htl : (W.who v1).tiles = (W.who u).tiles := by unfold Who.tiles; rw [W.rows_eq, W.rows_eq, e1]
  have hs : d / 148 < (W.who v1).splits := by unfold Who.splits; rw [htl, e2]; omega
  have htu : (W.who v1).turns = (W.who v1).splits := by unfold Who.turns; simp [e3]
  have hsk := W.skip_le v1
  obtain ⟨j', hj⟩ : ∃ j', j' + (W.who v1).skip = 7 + d / 148 := ⟨7 + d / 148 - (W.who v1).skip, by omega⟩
  have hy : W.tag v1 j' = some ((W.who v1).turn (d / 148)) := by change (W.who v1).sched (j' + (W.who v1).skip) = _; rw [hj, Who.sched_turn (by omega)]
  obtain ⟨r, i1, hy1, h5, -⟩ := A.split hq e1 e3 e4 hy hj hs (by rw [e2]; omega)
  have h6 := List.all_eq_true.1 saves_all _ (Tag.mem_all _ (W.tag_ok v1 hy))
  rw [hy1] at h6
  obtain ⟨it', hit, h7⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h6 false (by decide)) (o % 512 / 128) (List.mem_range.2 (by omega)))
  rw [← hy1] at hit
  split at h7 <;> [skip; cases h7]
  rename_i b1 o0 k' z1 hp1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq, Bool.false_eq_true, ite_false, Nat.blt_eq] at h7
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h8⟩ := h7
  obtain ⟨r1, -, hr1, -⟩ := Run.own_pos h5
  have hlen := (List.getElem?_eq_some_iff.1 hr1).1
  have h8 : it'.o < if d / 148 + 1 = (W.who v1).splits then 301 else 333 := by simpa using h8
  have hi : W.base v1 j' + it'.o < (X.all v1).length := by omega
  have hh := (Run.here h5).mono (show W.base v1 j' + it'.o + 1 ≤ _ by omega)
  have hz : ((W.who v1).turn (d / 148)).2.d = d := by
    have : ((W.who v1).turn (d / 148)).2 = (W.who v1).split (d / 148) := by unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e3]
    rw [this]; simp only [Who.split]; omega
  obtain ⟨e', i0, U', we, ie, le, k⟩ := W.laid_copy hy hit hp1 hi hh (a := 128 * (o / 10240 % 64) + 2 * (o % 128 / 2) + o % 2) (o := o) (by change _ < 8192; omega) (by
    simp only [Box.coords, Bool.false_eq_true, ite_false, at_y, at_x]
    rw [hz, e1, ite_eq_left (by omega)]
    congr 1; omega)
  exact ⟨e', v1, j', _, it', _, _, i0, e1, U', by rw [hy1]; rfl, we, ie, e1 ▸ le, k⟩

/-- What touches `y` past a poll does so after the copy of each byte. -/
theorem Ways.Use.copied (U : W.Use f u j x it p wr) (H : HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p wr .y o) (hw : wr = false ∨ x.1.ticks = true) (hl : X.H.In f (hp ⟨S, u.1⟩ .y o)) :
    ∃ e v j' y it' o0 a, v.1 = u.1 ∧ W.Use e v j' y it' (.save .y o0 a) true ∧ y.1.ticks = false ∧ X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, u.1⟩ .y o) ∧ X.H.Cause e f := by
  obtain ⟨e, v, j', y, it', o0, a, i0, hv, U', ty, we, ie, le, hi0⟩ := U.copy H hw hl
  refine ⟨e, v, j', y, it', o0, a, hv, U', ty, we, ie, le, ?_⟩
  obtain ⟨u2, j2, x2, it2, p2, wr2, h3, U2, H2⟩ := W.heap ie (.inr we) le
  obtain ⟨rfl, h5⟩ := U2.step.same U'.step
  obtain ⟨rfl, -⟩ := W.leg_one _ U2.tag U'.tag U2.lt U'.lt h5
  obtain rfl := Option.some.inj (U2.tag.symm.trans U'.tag)
  obtain rfl := U2.writes.2 we
  exact U2.fed U hv.symm H2 H nofun ty hw (.inr we) le hl

/-- What reads a buffer that the launch writes, not a counter, is a line's load past its leg's poll. -/
theorem Ways.reader (W : Ways X) (rf : X.H.Reads f) (jf : ¬X.H.IsInit f) (hb : b = .scratch ∨ b = .newPre ∨ b = .newPost ∨ b = .newComb ∨ b = .newResidual ∨ b = .y) (lf : X.H.In f (hp ⟨S, κ⟩ b o)) :
    ¬X.H.Writes f ∧ ∃ u j x it n g, u.1 = κ ∧ W.Use f u j x it (.gl false n (Glo.term g)) false ∧ HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x (.gl false n g.term) false b o ∧ Past (W.who u) x b o := by
  have hc : b ≠ .counters := by rintro rfl; simp at hb
  obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap jf (.inl rf) lf
  obtain rfl := h1.resolve_left hc
  cases wr with
  | false =>
    obtain ⟨P, n, g, rfl, -⟩ := H.past (W.fits u) U.who (.inl rfl) hb
    exact ⟨(fun h => nomatch U.writes.2 h), u, j, x, it, n, g, rfl, U, H, P⟩
  | true =>
    exfalso
    cases p with
    | gl st n a =>
      obtain ⟨g, hg, rfl, hgb, rfl⟩ := H.line_of
      obtain ⟨_, _, _, _, -, h2⟩ := U.word hg (hgb ▸ hc)
      simp [Exec.Reads, Exec.acc?, h2, Op.reads, Op.rv?] at rf
    | save b0 o0 y =>
      obtain ⟨⟨i0, b', s, h1, h2, -⟩, -⟩ := U.taken (.inl rf) lf
      simp [Exec.Reads, Exec.acc?, h1, h2, Op.reads, Op.rv?] at rf
    | _ => rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)

/-- **What a ticket reads of `y`** has been copied there, by a copy before the read. -/
theorem Ways.y_read (W : Ways X) (rf : X.H.Reads f) (jf : ¬X.H.IsInit f) (lf : X.H.In f (hp ⟨S, κ⟩ .y o)) :
    ¬X.H.Writes f ∧ ∃ e, X.H.Writes e ∧ ¬X.H.IsInit e ∧ X.H.In e (hp ⟨S, κ⟩ .y o) ∧ (∃ i a s, X.H.ev e = .unit i a ∧ a.op = .copy s) ∧ X.H.Cause e f := by
  obtain ⟨nw, u, j, x, it, n, g, rfl, U, H, -⟩ := W.reader rf jf (by simp) lf
  obtain ⟨e, v, j', y, it', o0, a, -, U', -, we, ie, le, hc⟩ := U.copied H (.inl rfl) lf
  obtain ⟨⟨i0, b', s, h1, h2, -⟩, -⟩ := U'.taken (.inr we) le
  exact ⟨nw, e, we, ie, le, ⟨_, _, _, h1, h2⟩, hc⟩

/-- **The source of what a ticket reads of `y`**: a copy, or what a ticket wrote; never what was there before. -/
theorem Ways.y_source (W : Ways X) (h : X.H.rf e (hp ⟨S, κ⟩ .y o) f) : ¬X.H.IsInit e := by
  obtain ⟨we, rf, le, lf⟩ := X.ha.wf.rf_wf _ _ _ h
  obtain ⟨nw, e', we', ie', le', -, hc⟩ := W.y_read rf rf.not_init lf
  intro i
  have hne : e ≠ e' := fun h => ie' (h ▸ i)
  exact X.ha.co_cycle (X.ha.co_of_cause_rf h we' le' hne.symm (fun h => nw (h ▸ we')) hc) (X.ha.wf.co_init _ _ i we' ⟨_, le, le'⟩ hne)

/-- An input's byte that is read is one of its. -/
theorem at_bytes {rows d : Nat} {b : Buf} {t : Tag} {a : Box} (hb : Brings t b a) {c v o : Nat} (h : b.at rows (a.coords c d) v = some o) (hv : v < b.box) : o < b.bytes rows := by
  have key : (b = .residual ∧ ∃ k, a = .big k true) ∨ (b = .x ∧ ∃ k, a = .big k false) ∨ (b = .fn ∧ ∃ k h, a = .wt k h) ∨ ((b = .pre ∨ b = .post ∨ b = .comb) ∧ ∃ c0, a.coords c d = [0, c0]) := by
    cases hb with
    | residual => exact .inl ⟨rfl, _, rfl⟩
    | x => exact .inr (.inl ⟨rfl, _, rfl⟩)
    | fn => exact .inr (.inr (.inl ⟨rfl, _, _, rfl⟩))
    | first hb | next hb => exact .inr (.inr (.inr ⟨hb, _, rfl⟩))
  rcases key with ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, k, h1, rfl⟩ | ⟨rfl | rfl | rfl, c0, e⟩
  all_goals
    first | rw [e] at h | simp only [Box.coords, Bool.false_eq_true, ite_false, ite_true] at h
    simp only [at_x, at_residual, at_fn, at_pre, at_post, at_comb] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    simp only [Buf.bytes, Buf.box] at hv ⊢
    omega

/-- **What is read of global memory has been given or written**: given that what warp 3 copies to `y` are numbers, each read of a byte of a buffer can only find a number. -/
theorem Ways.global_fed (W : Ways X) (hy : ∀ e κ o, X.H.Writes e → ¬X.H.IsInit e → X.H.In e (hp ⟨S, κ⟩ .y o) → (∃ i a s, X.H.ev e = .unit i a ∧ a.op = .copy s) → ∃ n, X.H.wv e = .num n) (y : Option Nat) (i o : Nat) :
    X.H.FedAt ((y, .heap i o) : Loc) := by
  intro r w rr ir hob lr ww lw
  obtain ⟨κ, b, h⟩ := W.heap_place ir (.inl rr) lr
  rw [h] at lr lw ⊢
  by_cases hc : b = .counters
  · subst hc
    have hm : ∃ m < 32768, ((none, .heap 0 o) : Loc) ∈ cntw S m := by
      obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap ir (.inl rr) lr
      obtain ⟨m, v, -, hv, rfl, c, rfl⟩ := H.counts U.who
      obtain ⟨g, v', hg, hv', hb, ho⟩ := H.off_of
      have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg).2
      rw [hb] at this
      exact ⟨m, by simp only [Buf.bytes] at this; omega, mem_cntw.2 ⟨v, hv, rfl⟩⟩
    obtain ⟨m, hm, hl⟩ := hm
    by_cases hi : X.H.IsInit w
    · obtain ⟨l', v, he⟩ := id hi
      obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := lw; simpa [Exec.fp, he, eq_comm] using this
      obtain ⟨q, hq, e⟩ := mem_cntw.1 hl
      have hv := X.he.initial_value he
      simp only [Prod.mk.injEq, Front.Loc.heap.injEq, true_and] at e
      rw [show S.prog.init (hp ⟨S, κ⟩ .counters o) = .num 0 from (X.setup κ).init_counters (by omega)] at hv
      exact .inl ⟨0, by simp [Exec.wv, he, ← hv]⟩
    · have ha := W.mem_adders.2 (W.count_write hi ww hl lw)
      have T := W.count_tally hm
      exact .inl ⟨_, (T.adds w ha).value ((T.reader w ha).value T X.ha)⟩
  by_cases hin : b ∈ inputs
  · have hi : X.H.IsInit w := by
      by_contra hi
      exact W.unwritten hi (.inr ww) lw (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) ww
    obtain ⟨l', v, he⟩ := id hi
    obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := lw; simpa [Exec.fp, he, eq_comm] using this
    have hv := X.he.initial_value he
    have ho : o < b.bytes (Job.rows ⟨S, κ⟩) := by
      obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap ir (.inl rr) lr
      obtain rfl := h1.resolve_left hc
      rcases H with @⟨n, g, v, hg, hp, hv, rfl, ho⟩ | ⟨-, -, -, -, rfl, hv, ho⟩ | ⟨hb, -, -, hv, ho⟩ | ⟨-, -, hw, -, -⟩
      · have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg).2
        rw [W.rows_eq] at this; omega
      · change o < 12; split_ifs at ho <;> omega
      · exact at_bytes hb ho hv
      · subst hw; exact (W.unwritten ir (.inl rr) lr (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) (U.writes.1 rfl)).elim
    rw [show S.prog.init (hp ⟨S, κ⟩ b o) = _ from (X.setup κ).init_input hin ho] at hv
    exact .inl ⟨_, by simp only [Exec.wv, he]; exact hv⟩
  have hb : b = .scratch ∨ b = .newPre ∨ b = .newPost ∨ b = .newComb ∨ b = .newResidual ∨ b = .y := by cases b <;> simp_all [inputs]
  obtain ⟨-, u, j, x, it, n, g, -, -, -, P⟩ := W.reader rr ir hb lr
  have hid : ∀ {e}, X.H.Writes e → ¬X.H.IsInit e → X.H.In e (hp ⟨S, κ⟩ b o) → ¬X.H.Writes r → X.H.Cause e r → X.H.IsInit w → ∃ x, X.H.Writes x ∧ X.H.In x (hp ⟨S, κ⟩ b o) ∧ X.H.co w x ∧ x ≠ r ∧ X.H.Cause x r :=
    fun we ie le nw c hi => ⟨_, we, le, X.ha.wf.co_init _ _ hi we ⟨_, lw, le⟩ (fun h => ie (h ▸ hi)), (fun h => nw (h ▸ we)), c⟩
  have hby : b = .scratch ∨ b = .y := by cases P with
    | squares _ _ hb | products _ _ _ hb | preSquares _ _ _ hb => exact .inl hb
    | y _ _ _ _ _ _ hb => exact .inr hb
  rcases hby with rfl | rfl
  · obtain ⟨nw, e, we, ie, le, hV, hc⟩ := W.scratch_read rr ir lr
    by_cases hi : X.H.IsInit w
    · exact .inr (.inr (hid we ie le nw hc hi))
    · rw [W.scratch_once ww we hi ie lw le]; exact .inl hV
  · obtain ⟨nw, e, we, ie, le, -, hc⟩ := W.y_read rr ir lr
    by_cases hi : X.H.IsInit w
    · exact .inr (.inr (hid we ie le nw hc hi))
    · left
      obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap hi (.inr ww) lw
      obtain rfl := U.writes.2 ww
      cases p with
      | gl st n a =>
        obtain ⟨g, hg, rfl, hgb, rfl⟩ := H.line_of
        obtain ⟨_, _, _, _, -, h2⟩ := U.word hg (hgb ▸ nofun)
        exact ⟨_, by simp [Exec.wv, Exec.acc?, h2]; rfl⟩
      | save b0 o0 y =>
        obtain ⟨⟨i0, b', s, h1, h2, -⟩, -⟩ := U.taken (.inr ww) lw
        exact hy w κ o ww hi lw ⟨_, _, _, h1, h2⟩
      | _ => rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)
end
end Lachesis.MegaMhc
