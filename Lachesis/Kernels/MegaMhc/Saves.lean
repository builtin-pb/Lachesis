import Kernels.MegaMhc.SplitRuns

/-! # What warp 3 saves

Warp 3 copies the new residuals and X1 of a split to their buffers: each byte is that of the number which a lane of Post stored (`Ways.residual_saved`, `Ways.x1_saved`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat}
include h
/-- **What a copy to a buffer records**: it reads where the box holds the bytes that the buffer has, and writes them in the same order. -/
theorem save_full (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {b : Buf} {o : Nat} {x : Box} (hp : place i as = some (.save b o x)) :
    ∃ v, r = storeRec (((List.range b.box).filter fun u => (b.at k.rows (x.coords t.1.val d) u).isSome).map fun u => MegaMhc.sm k t.1 (put b o u)) (((List.range b.box).filterMap (b.at k.rows (x.coords t.1.val d))).map (gl k b)) v := by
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
        exact ⟨v, e⟩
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

/-- An index of what a filter keeps, from one of its values. -/
theorem at_filter {α β : Type} (f : α → Option β) : ∀ (L : List α) (i : Nat) (o : β), (L.filterMap f)[i]? = some o → ∃ v, (L.filter fun u => (f u).isSome)[i]? = some v ∧ f v = some o
  | [], _, _, h => by simp at h
  | a :: L, i, o, h => by
    cases hf : f a with
    | none => rw [List.filterMap_cons_none hf] at h; rw [List.filter_cons_of_neg (by simp [hf])]; exact at_filter f L i o h
    | some b =>
      rw [List.filterMap_cons_some hf] at h; rw [List.filter_cons_of_pos (by simp [hf])]
      cases i with
      | zero => simp at h; subst h; exact ⟨a, rfl, hf⟩
      | succ i => simp at h ⊢; exact at_filter f L i o h

set_option maxRecDepth 100000 in
/-- Where in shared memory a leg copies a box from. -/
private theorem takes_ok : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.save b o y) => sharedOk t (.save b o y) | _ => true) = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- A leg's stores for each of the lane's two rows: the new residuals and X1. -/
private theorem outs_ok : (Tag.all.all fun t => match t with
    | .postK g _ _ k => (List.range 4).all fun c => (List.range 2).all fun b => t.log.storesAt (10 * c + (8 + b)) (131072 + 8192 * k + 1024 * b) (.row (2 * c + g)) && (List.range 4).all fun r => t.log.storesAt (10 * c + (4 * b + r)) (32768 * k + 8192 * r + 1024 * b) (.row (2 * c + g))
    | _ => true) = true := by decide +kernel

namespace Ways
theorem rowBlock_add {C M : Nat} (h : M < 8192) : rowBlock (8192 * C + M) = rowBlock (8192 * C) := by
  unfold rowBlock
  by_cases hc : C < 16
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
/-- The digits of such an offset. -/
theorem digits_at {C R Y m : Nat} (hR : R < 64) (hY : Y < 8) (hm : m < 16) : (8192 * C + (128 * R + (16 * Y + m))) / 8192 = C ∧ (8192 * C + (128 * R + (16 * Y + m))) % 8192 / 128 % 64 = R ∧ (8192 * C + (128 * R + (16 * Y + m))) % 128 / 16 = Y ∧ (8192 * C + (128 * R + (16 * Y + m))) % 16 = m := by
  refine ⟨by omega, ?_, by omega, by omega⟩
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 128 * R + (16 * Y + m) < 8192)]; omega
/-- Where shared memory has byte `z` of position `h` of row `R`, of stream `r` in the box at `o'`: whose word it is, and in which place. -/
theorem saved_at {b : Buf} (h8 : b.mix = 8) {o' R h r n z : Nat} (hR : R < 64) (hh : h < 256) (hz : z < 2) (hr : r < 4) (ho : n = r ∧ o' = 32768 * (h / 64) ∨ n = 4 ∧ r = 0 ∧ o' = 131072 + 8192 * (h / 64)) :
    ∃ O < 163840, put b o' (128 * (64 * r + R) + (2 * (h % 64) + z)) = O ∧ rowBlock O = h / 64 ∧ rowPlace true O = .sm true 4 (o' + 8192 * r + 1024 * (R % 16 / 8)) (.row (2 * turnAt h + h / 8 % 2)) ∧ laneFor O = (4 * (h / 8 % 2) + 4 + R / 16, laneAt (R % 16) h) ∧
      o' + 8192 * r + 1024 * (R % 16 / 8) + (Rel.row (2 * turnAt h + h / 8 % 2)).at (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h) + (2 * (h % 2) + z) = O ∧ (o' + 8192 * r + 1024 * (R % 16 / 8) + (Rel.row (2 * turnAt h + h / 8 % 2)).at (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)) % 4 = 0 := by
  have e8 : R / 8 % 2 = R % 16 / 8 := by omega
  have e4 : (4 * (h / 8 % 2) + 4 + R / 16) % 4 = R / 16 := by omega
  have e2 : 2 * (h % 8) = 4 * (h / 2 % 4) + 2 * (h % 2) := by omega
  have e7 : 128 * R = 1024 * (R % 16 / 8) + 128 * (16 * (R / 16) + R % 8) := by omega
  obtain ⟨C, hC, hC20⟩ : ∃ C, o' + 8192 * r = 8192 * C ∧ C < 20 := by rcases ho with ⟨-, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact ⟨_, (Nat.mul_div_cancel' (by omega)).symm, by omega⟩
  have ho' : o' % 1024 = 0 := by omega
  have ea : h / 8 % 8 = 2 * turnAt h + h / 8 % 2 := by change _ = 2 * (h / 16 % 4) + _; omega
  have e0 := row_put h8 (o := o') (a := h / 8 % 8) (R := 64 * r + R) (m := 2 * (h % 8) + z) ho' (by omega) (by omega)
  rw [show 128 * (64 * r + R) + 16 * (h / 8 % 8) + (2 * (h % 8) + z) = 128 * (64 * r + R) + (2 * (h % 64) + z) by omega, show (64 * r + R) % 8 = R % 8 by omega] at e0
  have hx8 := xor_lt8 (a := R % 8) (b := h / 8 % 8) (by omega) (by omega)
  have back : (R % 8 ^^^ h / 8 % 8) ^^^ R % 8 = h / 8 % 8 := by rw [Nat.xor_comm (R % 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have l1 : laneAt (R % 16) h / 4 = R % 8 := by unfold laneAt; omega
  have l2 : laneAt (R % 16) h % 4 = h / 2 % 4 := by unfold laneAt; omega
  have hb : rowBlock (8192 * C) = h / 64 := by
    unfold rowBlock
    rcases ho with ⟨-, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega)]; omega
  generalize hY : (R % 8 ^^^ h / 8 % 8) = Y at *
  have e1 : o' + 128 * (64 * r + R) + 16 * Y + (2 * (h % 8) + z) = 8192 * C + (128 * R + (16 * Y + (2 * (h % 8) + z))) := by omega
  rw [e1] at e0
  clear e1 ho
  obtain ⟨f3, f1, f2, f4⟩ := digits_at (C := C) hR hx8 (show 2 * (h % 8) + z < 16 by omega)
  have hO : 8192 * C + (128 * R + (16 * Y + (2 * (h % 8) + z))) < 163840 := by omega
  have e5 : (2 * (h % 8) + z) / 4 = h / 2 % 4 := by omega
  have p1 : rowBlock (8192 * C + (128 * R + (16 * Y + (2 * (h % 8) + z)))) = h / 64 := (rowBlock_add (by omega)).trans hb
  have p5 : o' + 8192 * r + 1024 * (R % 16 / 8) + (Rel.row (2 * turnAt h + h / 8 % 2)).at (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h) = 8192 * C + (128 * R + (16 * Y + 4 * (h / 2 % 4))) := by
    simp only [Rel.at, laneRow]; rw [l1, l2, ← ea, hY, hC, e4]; clear hY back e0 hO f1 f2 f3 f4 p1 hb ea l1 l2; omega
  refine ⟨_, hO, e0, p1, ?_, ?_, by rw [p5, e2]; ring, by rw [p5]; clear p5 e0 hO f1 f2 f3 f4 p1; omega⟩
  · unfold rowPlace; rw [f1, f2, f3, back, ea, hC, e8]
  · unfold laneFor; rw [ite_eq_left hO]; dsimp only; rw [f1, f2, back, f4, e5, show 4 + 4 * (h / 8 % 8 % 2) + R / 16 = 4 * (h / 8 % 2) + 4 + R / 16 by clear p5 e0 hO f1 f2 f3 f4 p1; omega]
    unfold laneAt; rw [show R % 16 % 8 = R % 8 by clear p5 e0 hO f1 f2 f3 f4 p1; omega]

variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item}

/-- **A copy to a buffer leaves there what was stored of the byte in shared memory.** -/
theorem save_byte (B : W.Begun) {b : Buf} {o o' : Nat} {y : Box} (U : W.Use e u j x it (.save b o' y) true) (h128 : o' % 128 = 0) (hlt : o' + b.box ≤ 226304) (hl : X.H.In e (hp ⟨S, u.1⟩ b o)) {n : Nat}
    (hs : ∀ v < b.box, b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) v = some o → ∀ s w, W.Use s u j x it (.save b o' y) false → X.H.rf w (sm ⟨S, u.1⟩ u.2.1 (put b o' v)) s → X.H.Puts w (sm ⟨S, u.1⟩ u.2.1 (put b o' v)) n) :
    X.H.Puts e (hp ⟨S, u.1⟩ b o) n ∧ ∃ m, X.H.wv e = .num m := by
  have we := U.writes.1 rfl
  obtain ⟨⟨i0, b', s, h1, h2, h3⟩, -⟩ := U.taken (.inr we) hl
  obtain ⟨r, hr, -⟩ := U.record
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hon : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have A := ((W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h3))).item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) hon
  obtain ⟨v0, rfl⟩ := save_full (X.setup u.1) (W.nums U.tag U.who) A (b := b) (o := o') (x := y) (by have := U.place; unfold Item.place at this; simpa [hon] using this)
  obtain ⟨name, hinj, hn⟩ := X.named
  obtain ⟨u', i', m, j', r', b1, h4, h5, h6, h7, h8⟩ := Prog.unit_name hn h1
  have h9 := hn i0
  rw [h3, h7] at h9
  simp only [Prog.evAt, Option.map_eq_some_iff] at h9
  obtain ⟨z, h9, h10⟩ := h9
  simp only [Event.mapE] at h10
  injection h10 with a1 a2 a3 a4
  subst a1; cases a2
  obtain rfl := Option.some.inj (hr.symm.trans h5)
  rcases m with _ | m <;> [skip; simp [storeRec] at h6]
  rcases j' with _ | _ | j' <;> [skip; skip; simp [storeRec] at h6]
  · simp only [storeRec, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at h6
    have h11 := congrArg Access.op h8
    rw [← h6, h2] at h11
    cases h11
  simp only [storeRec, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq] at h6
  have h11 := congrArg Access.op h8
  have hfe := congrArg Access.fp h8
  rw [← h6, h2] at h11
  rw [← h6] at hfe
  simp only [Op.mapR] at h11
  dsimp only at hfe
  injection h11 with h11
  have h12 := hn s
  rw [h11] at h12
  simp only [Prog.evAt, hr, storeRec, Option.bind_some, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h12
  obtain ⟨i1, a, es, ha, hfp⟩ : ∃ i1 a, X.H.ev s = .unit i1 a ∧ a.op = .read .weak (.feed .src) v0 ∧ a.fp = ((List.range b.box).filter fun v => (b.at (Job.rows ⟨S, u'.1⟩) (y.coords u'.2.1.val x.2.d) v).isSome).map fun v => sm ⟨S, u'.1⟩ u'.2.1 (put b o' v) := by
    cases hev : X.H.ev s with
    | unit i1 a =>
      rw [hev] at h12
      simp only [Event.mapE] at h12
      injection h12 with h13 h14
      have h15 := congrArg Access.op h14
      refine ⟨i1, a, rfl, ?_, (congrArg Access.fp h14).symm⟩
      obtain ⟨fp, op⟩ := a
      cases op <;> simp_all [Op.mapR]
    | _ => rw [hev] at h12; simp [Event.mapE] at h12
  have hi1 : i1 = i0 := by
    rw [es] at h12
    simp only [Event.mapE] at h12
    injection h12 with h13 h14
    exact hinj (h13.symm.trans h7.symm)
  subst hi1
  have rs : X.H.Reads s := by simp [Exec.Reads, Exec.acc?, es, ha, Op.reads]
  have os : X.H.obj s = false := by simp [Exec.obj, Exec.acc?, es, ha, Op.obj]
  have nws : ¬X.H.Writes s := by simp [Exec.Writes, Exec.acc?, es, ha, Op.writes]
  have Us : W.Use s u' j x it (.save b o' y) false := ⟨U.tag, U.who, U.item, U.place, .inr ⟨i1, a, _, es, h3⟩, by simpa using nws⟩
  have hv : X.H.wv e = X.H.rv s := by
    obtain ⟨fp, op⟩ := b'
    dsimp only at h2; subst h2
    simp [Exec.wv, Exec.acc?, h1]
  -- what it reads is a number
  have num : ∃ m, X.H.rv s = .num m := by
    refine (X.ha.wf.rv_wf s rs).number fun f l hf => ?_
    obtain ⟨wf, -, lf, ls⟩ := X.ha.wf.rf_wf f l s hf
    obtain ⟨v, hv, rfl⟩ : ∃ v < b.box, sm ⟨S, u'.1⟩ u'.2.1 (put b o' v) = l := by
      have : l ∈ X.H.fp s := ls
      rw [Exec.fp_unit es, hfp, List.map_map] at this
      obtain ⟨v, h, h'⟩ := List.mem_map.1 this
      exact ⟨v, List.mem_range.1 (List.mem_filter.1 h).1, (byte_sm (k := ⟨S, u'.1⟩) _ _).symm.trans h'⟩
    have := (put_in (b := b) (o := o') hv).2
    rcases shared_fed B u'.1 u'.2.1.val (o := put b o' v) (by omega) rs rs.not_init os ls wf lf with ⟨n, hn⟩ | hc | ⟨q, hq, hql, hwq, hne, hc⟩
    · rw [hn]; rfl
    · exact absurd hc (X.ha.not_cause_rf hf)
    · exact (X.ha.no_read_overwritten hf hq hql (by rintro rfl; exact X.ha.wf.co_irrefl _ hwq) hne hc hwq).elim
  refine ⟨fun i hi => ?_, hv ▸ num⟩
  rw [Exec.fp_unit h1, hfe, List.map_map, List.getElem?_map] at hi
  obtain ⟨g, h13, h14⟩ := Option.map_eq_some_iff.1 hi
  have h14 := (byte_gl (k := ⟨S, u'.1⟩) _ _ (X.setup u'.1).mem).symm.trans h14
  obtain rfl := (hp_inj.1 h14).2.1
  obtain ⟨v, h15, h16⟩ := at_filter _ _ _ _ h13
  have h17 : (X.H.fp s)[i]? = some (sm ⟨S, u'.1⟩ u'.2.1 (put b o' v)) := by
    rw [Exec.fp_unit es, hfp, List.map_map, List.getElem?_map, h15]
    exact congrArg some (byte_sm (k := ⟨S, u'.1⟩) _ _)
  obtain ⟨w, hrf⟩ := X.ha.wf.rf_total s _ rs (List.mem_of_getElem? h17)
  rw [hv]
  exact (hs v (List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h15)).1) h16 s w Us hrf).gets X.ha hrf num (sm_bits X) i h17

/-- **What Post stored of a byte that warp 3 copies**: `c` is 8192 times the stream, or 0 for X1, and `n` says which of the two in `postOut`. -/
theorem saved_word (B : W.Begun) {b : Buf} {o' : Nat} {y : Box} {s w : X.E} (U : W.Use s u j x it (.save b o' y) false) {q : Nat} {last : Bool} (ht : x.1 = .coef true last q) (h8 : b.mix = 8)
    {R h r n z : Nat} (hR : R < 64) (hh : h < 256) (hz : z < 2) (hr : r < 4) (ho : n = r ∧ o' = 32768 * (h / 64) ∨ n = 4 ∧ r = 0 ∧ o' = 131072 + 8192 * (h / 64))
    (hrf : X.H.rf w (sm ⟨S, u.1⟩ u.2.1 (put b o' (128 * (64 * r + R) + (2 * (h % 64) + z)))) s) :
    X.H.Puts w (sm ⟨S, u.1⟩ u.2.1 (put b o' (128 * (64 * r + R) + (2 * (h % 64) + z)))) (W.halfAt u.1 x.2.d n R h / 256 ^ z % 256) := by
  obtain ⟨O, hO, e0, f4, f5, f6, at', h4⟩ := saved_at h8 hR hh hz hr ho
  rw [e0] at hrf ⊢
  obtain ⟨-, -, -, s', hj, hs', v, j', x', it', hv1, hv2, hv3, U', ⟨g', el, q', hx'⟩, hj'⟩ := saved_source B U (by omega) hrf
  rw [f4] at hj'
  rw [f5] at U'
  rw [f6] at hv3
  obtain ⟨hw', hl'⟩ := Prod.mk.inj hv3
  -- the split
  have hwho := U.who
  unfold Who.At at hwho; rw [ht] at hwho
  obtain ⟨-, -, s2, -, hj2, -, -, hsp⟩ := hwho
  obtain rfl : s2 = s' := by omega
  have hd : x.2.d = (W.who u).b + 148 * s2 := by rw [hsp]; rfl
  have hb := (W.fits u).b
  have hd1 : x.2.d % 148 = (W.who u).b := by omega
  have hd2 : x.2.d / 148 = s2 := by omega
  have hdl : x.2.d < 20 * ((Job.rows ⟨S, u.1⟩ + 63) / 64) := by
    have := hs'; unfold Who.splits Who.tiles at this; rw [W.rows_eq] at this; omega
  have hl : laneAt (R % 16) h < 32 := by unfold laneAt; omega
  obtain ⟨g1, g2, g3, g4⟩ := W.at_is u.1 (c := x.2.d % 148) (w := 4 * (h / 8 % 2) + 4 + R / 16) (l := laneAt (R % 16) h) (by omega) (by omega) hl
  obtain rfl : v = W.at_ u.1 (x.2.d % 148) (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h) :=
    same_thread (hv1.trans g1.symm) (by rw [g2, hd1, W.isB, W.isB, hv2]) (hw'.trans g3.symm) (hl'.trans g4.symm)
  obtain ⟨a, -, hy, hsk⟩ := split_leg (W := W) hdl (w := 4 * (h / 8 % 2) + 4 + R / 16) (by omega) hl (show h / 64 + 1 < 6 by omega)
  obtain rfl : j' = W.legOf (W.at_ u.1 (x.2.d % 148) (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)) (6 * (x.2.d / 148) + (h / 64 + 1)) := by omega
  obtain rfl := Option.some.inj (U'.tag.symm.trans hy)
  rw [show (4 * (h / 8 % 2) + 4 + R / 16) / 4 - 1 = h / 8 % 2 by omega] at hy hx' U'
  have ht' : postTag (h / 8 % 2) (x.2.d / 148 % 4) (W.lastAt u.1 x.2.d) (fun _ => W.elAt u.1 x.2.d (4 * (h / 8 % 2) + 4 + R / 16)) (h / 64 + 1) (laneAt (R % 16) h) = .postK (h / 8 % 2) (W.elAt u.1 x.2.d (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)) (x.2.d / 148 % 4 % 2) (h / 64) := by
    unfold postTag; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have H := List.all_eq_true.1 outs_ok _ (Tag.mem_all _ (W.tag_ok _ hy))
  rw [ht'] at H; dsimp only at H
  have H := List.all_eq_true.1 (List.all_eq_true.1 H (turnAt h) (List.mem_range.2 (by unfold turnAt; omega))) (R % 16 / 8) (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at H
  have H2 := List.all_eq_true.1 H.2 r (List.mem_range.2 hr)
  have hput := H.1
  replace hput : (Tag.log (.postK (h / 8 % 2) (W.elAt u.1 x.2.d (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)) (x.2.d / 148 % 4 % 2) (h / 64))).storesAt (10 * turnAt h + if n < 4 then 4 * (R % 16 / 8) + n else 8 + R % 16 / 8) (o' + 8192 * r + 1024 * (R % 16 / 8)) (.row (2 * turnAt h + h / 8 % 2)) = true := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_left hr]; exact H2
    · rw [ite_eq_right (by omega)]; exact hput
  rw [← ht'] at hput
  obtain ⟨it2, hi2, -, hp2, hq2, hq3, hput⟩ := Log.stores_item hput
  obtain rfl : it' = it2 := by
    have := word_order (.inl ⟨_, _, _, _, hx'⟩) (W.tag_ok _ hy) U'.item hi2 (st := true) (n := 16 * (8192 * (O / 8192) + 1024 * (O % 8192 / 128 % 64 / 8 % 2)) + (O % 128 / 16 ^^^ O % 8192 / 128 % 64 % 8)) (by rw [U'.place, ← f5]; exact rowPlace_word true O) (by rw [hp2, ← f5]; exact rowPlace_word true O)
    simpa using this
  have P := (puts U' (by rcases ho with ⟨-, rfl⟩ | ⟨-, rfl, rfl⟩ <;> omega) ⟨hq2, hq3⟩ (by rw [g3, g4]; exact h4)).2 (2 * (h % 2) + z) (by omega)
  rw [g3, g4, at', show sm ⟨S, (W.at_ u.1 (x.2.d % 148) (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)).1⟩ (W.at_ u.1 (x.2.d % 148) (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)).2.1 O = sm ⟨S, u.1⟩ u.2.1 O by rw [hv2, hv1], ← hput, ← half_of hz] at P
  exact P

/-- **A copy to a buffer leaves what Post stored of the split.** -/
theorem save_puts (B : W.Begun) {b : Buf} {o o' : Nat} {y : Box} (U : W.Use e u j x it (.save b o' y) true) {q : Nat} {last : Bool} (ht : x.1 = .coef true last q) (h8 : b.mix = 8) (hl : X.H.In e (hp ⟨S, u.1⟩ b o)) {R h r n z : Nat}
    (hh : h < 256) (hz : z < 2) (hr : r < 4) (hb : ∀ v < b.box, b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) v = some o → v = 128 * (64 * r + R) + (2 * (h % 64) + z)) (hR : R < 64)
    (ho : n = r ∧ o' = 32768 * (h / 64) ∧ b.box = 32768 ∨ n = 4 ∧ r = 0 ∧ o' = 131072 + 8192 * (h / 64) ∧ b.box = 8192) :
    X.H.Puts e (hp ⟨S, u.1⟩ b o) (W.halfAt u.1 x.2.d n R h / 256 ^ z % 256) ∧ ∃ m, X.H.wv e = .num m :=
  save_byte B U (by omega) (by omega) hl fun v hv h1 s w Us hrf => by
    obtain rfl := hb v hv h1
    exact saved_word B Us ht h8 hR hh hz hr (by omega) hrf

/-- **Warp 3's copy into `y` leaves X1 there, as Post stored it.** -/
theorem x1_saved (W : Ways X) {a : X.E} {R h' q : Nat} (hh : h' < 5120) (hq : q < 2) (hc : ∃ i c s, X.H.ev a = .unit i c ∧ c.op = .copy s) (hl : X.H.In a (hp ⟨S, κ⟩ .y (2 * (R * 5120 + h') + q))) (wa : X.H.Writes a) :
    X.H.Puts a (hp ⟨S, κ⟩ .y (2 * (R * 5120 + h') + q)) (W.resid κ R 4 h' / 256 ^ q % 256) ∧ ∃ n, X.H.wv a = .num n := by
  obtain ⟨i, c, s, h1, h2⟩ := hc
  obtain ⟨u, j, x, it, p, wr, h3, U, H⟩ := W.heap (by rintro ⟨_, _, h⟩; rw [h1] at h; cases h) (.inr wa) hl
  obtain rfl : u.1 = κ := h3.resolve_left nofun
  obtain rfl := U.writes.2 wa
  rcases H with @⟨n, g, v, hg, rfl, -, hb, -⟩ | ⟨-, -, -, hw, -, -, -⟩ | ⟨-, -, hw, -, -⟩ | @⟨o0, v, y, ht, rfl, -, hv, ho⟩
  · obtain ⟨_, _, _, _, -, h4⟩ := U.word hg (hb ▸ nofun)
    rw [h1] at h4; cases h4
  · cases hw
  · cases hw
  generalize hx : x.1 = t at ht
  cases ht with
  | @y q0 last k hk =>
    have hbx : ∀ v < 8192, Buf.at (Job.rows ⟨S, u.1⟩) .y ((Box.big k false).coords u.2.1.val x.2.d) v = some (2 * (R * 5120 + h') + q) → v = 128 * (64 * 0 + R % 64) + (2 * (h' % 256 % 64) + q) ∧ k = h' % 256 / 64 ∧ x.2.d = 20 * (R / 64) + h' / 256 := fun v hv h => by
      simp only [Box.coords, Bool.false_eq_true, ite_false, at_y, at_x] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      omega
    obtain ⟨-, hk', hd⟩ := hbx v hv ho
    have ho0 : o0 = 131072 + 8192 * k := by
      have hp := List.all_eq_true.1 (List.all_eq_true.1 takes_ok x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
      rw [U.place, hx] at hp
      exact (of_decide_eq_true hp).2
    have := save_puts (n := 4) W.begun U hx rfl hl (R := R % 64) (h := h' % 256) (r := 0) (by omega) hq (by omega) (fun v hv h => (hbx v hv h).1) (by omega) (.inr ⟨rfl, rfl, by rw [ho0, hk'], rfl⟩)
    rw [hd] at this
    exact this

/-- **Warp 3's copy leaves the new residuals in their buffer, as Post stored them.** -/
theorem residual_saved (W : Ways X) {a : X.E} {R r h' q : Nat} (hh : h' < 5120) (hq : q < 2) (ia : ¬X.H.IsInit a) (wa : X.H.Writes a) (hr : r < 4) (hl : X.H.In a (hp ⟨S, κ⟩ .newResidual (2 * ((4 * R + r) * 5120 + h') + q))) :
    X.H.Puts a (hp ⟨S, κ⟩ .newResidual (2 * ((4 * R + r) * 5120 + h') + q)) (W.resid κ R r h' / 256 ^ q % 256) := by
  obtain ⟨u, j, x, it, p, wr, h3, U, H⟩ := W.heap ia (.inr wa) hl
  obtain rfl : u.1 = κ := h3.resolve_left nofun
  obtain rfl := U.writes.2 wa
  rcases H with @⟨n, g, v, hg, rfl, -, hb, -⟩ | ⟨-, -, -, hw, -, -, -⟩ | ⟨-, -, hw, -, -⟩ | @⟨o0, v, y, ht, rfl, -, hv, ho⟩
  · cases g <;> simp only [Glo.buf] at hb <;> first | cases hb | (split at hb <;> first | cases hb | (split at hb <;> cases hb))
  · cases hw
  · cases hw
  generalize hx : x.1 = t at ht
  cases ht with
  | @newResidual q0 last k hk =>
    have hbx : ∀ v < 32768, Buf.at (Job.rows ⟨S, u.1⟩) .newResidual ((Box.big k true).coords u.2.1.val x.2.d) v = some (2 * ((4 * R + r) * 5120 + h') + q) → v = 128 * (64 * r + R % 64) + (2 * (h' % 256 % 64) + q) ∧ k = h' % 256 / 64 ∧ x.2.d = 20 * (R / 64) + h' / 256 := fun v hv h => by
      simp only [Box.coords, ite_true, at_newResidual, at_residual] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
      obtain ⟨A, hA⟩ : ∃ A, A = 64 * k + 256 * (x.2.d % 20) + v / 2 % 64 := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = 64 * (x.2.d / 20) + v / 128 % 64 := ⟨_, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C, C = v / 8192 % 4 := ⟨_, rfl⟩
      rw [← hA, ← hT, ← hC] at h
      rw [← hA] at hc
      have e1 : A = h' ∧ T = R ∧ C = r ∧ v % 2 = q := by omega
      clear h hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
      have e2 : T / 64 = x.2.d / 20 ∧ T % 64 = v / 128 % 64 := by omega
      have e3 : A / 256 = x.2.d % 20 ∧ A % 256 / 64 = k ∧ A % 256 % 64 = v / 2 % 64 := by omega
      rw [e2.1, e2.2, e3.1, e3.2.1, e3.2.2, hC]
      clear hA hT hC e2 e3
      omega
    obtain ⟨-, hk', hd⟩ := hbx v hv ho
    have ho0 : o0 = 32768 * k := by
      have hp := List.all_eq_true.1 (List.all_eq_true.1 takes_ok x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
      rw [U.place, hx] at hp
      exact (of_decide_eq_true hp).2
    have := (save_puts (n := r) W.begun U hx rfl hl (R := R % 64) (h := h' % 256) (r := r) (by omega) hq hr (fun v hv h => (hbx v hv h).1) (by omega) (.inl ⟨rfl, by rw [ho0, hk'], rfl⟩)).1
    rw [hd] at this
    exact this
end Ways
end Lachesis.MegaMhc
