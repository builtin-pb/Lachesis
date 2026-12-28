import Kernels.MegaMhc.CountSeats
import Kernels.MegaMhc.Balance

/-! # The events that count

`W.Fills κ m p e` says that `e` is what launch `κ` adds at seat `p` of the counter `m`. It is one event (`Fills.one`) with that seat's share, atomic with every access of the counter; whatever writes a counter is one (`Ways.count_write`), and a thread that gets that far has its own (`Ways.fills`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The amount that a line adds is its seat's share. -/
theorem Who.Told.share {u : Who} (f : u.Fits) {a : Spot} {j o : Nat} {c : Which} (h : u.Told a j o c) : c.adds.eval (u.low a) % 2 ^ 32 = share (ones u.rows (c.word u a)) (u.seat a c) := by
  have hr := f.rows
  have h1 := h.tile f
  have hh : u.head < 113664 := by have := f.b; have := f.w; have := f.l; unfold head tid; omega
  have v5 : (Term.var 5).eval (u.low a) = u.head := rfl
  have v7 : (Term.var 7).eval (u.low a) = u.mixes := rfl
  have v8 : (Term.var 8).eval (u.low a) = u.norms := rfl
  have gt : ∀ {x : Term} {n y : Nat}, x.eval (u.low a) = n → n < 2 ^ 32 → y < 2 ^ 32 → (Term.binary (.setp .gt 32 false) x (.lit y)).eval (u.low a) = if y < n then 1 else 0 := fun {x n y} h h1 h2 => by
    change AluOp.apply (.setp .gt 32 false) [x.eval _, y] = _
    rw [h, a_gtu, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; rfl
  have sub : ∀ {x y : Term} {n m : Nat}, x.eval (u.low a) = n → y.eval (u.low a) = m → m ≤ n → n < 2 ^ 32 → (t32 .sub x y).eval (u.low a) = n - m := fun {x y n m} h1 h2 h3 h4 => by
    change AluOp.apply (.sub 32) [x.eval _, y.eval _] = _
    rw [h1, h2]; exact a_sub_nat h3 h4
  have one : c.adds = .lit 1 → u.seat a c ≠ ones u.rows (c.word u a) → c.adds.eval (u.low a) % 2 ^ 32 = MegaMhc.share (ones u.rows (c.word u a)) (u.seat a c) := fun h h' => by
    rw [h, MegaMhc.share, ite_eq_right h']; rfl
  cases h with
  | mix h =>
    unfold tiles at h
    have hm : 16 * u.head < u.mixes ∧ u.mixes < 2 ^ 20 := by unfold mixes; omega
    have e1 : (moreT .mix).eval (u.low a) = u.mixes - u.head * 16 := sub v7 (by rw [ev_shl (by norm_num), v5]; omega) (by omega) (by omega)
    have e2 := sub (x := .lit 4294967276) (n := 4294967276) rfl e1 (by omega) (by omega)
    simp only [Which.adds, seat, Which.word, MegaMhc.share, ones_high, ite_true]
    rw [ev_sel, gt e1 (by omega) (by omega), e2]
    unfold mixes at *
    by_cases h16 : 16 < (u.rows + 3) / 4 - u.head * 16
    · rw [ite_eq_left h16, ite_eq_right (by norm_num), ev_lit]; omega
    · rw [ite_eq_right h16, ite_eq_left rfl]; omega
  | norm h =>
    unfold tiles at h
    have hm : 24 * u.head < u.norms ∧ u.norms < 2 ^ 21 := by unfold norms tasks; omega
    have e1 : (moreT .norm).eval (u.low a) = u.norms - u.head * 24 := by
      change (Term.ternary (.madLo 32) (.var 5) (.lit 4294967272) (.var 8)).eval _ = _
      rw [ev_mad, v5, v8, ev_lit]; omega
    have e2 := sub (x := .lit 4294967276) (n := 4294967276) rfl e1 (by omega) (by omega)
    simp only [Which.adds, seat, Which.word, MegaMhc.share, ones_low (show u.head < 16384 by omega), ite_true]
    rw [ev_sel, gt e1 (by omega) (by omega), e2]
    unfold norms tasks at *
    by_cases h24 : 24 < (3 * ((u.rows + 1) / 2) + 3) / 4 - u.head * 24
    · rw [ite_eq_left h24, ite_eq_right (by norm_num), ev_lit]; omega
    · rw [ite_eq_right h24, ite_eq_left rfl]; omega
  | _ => exact one rfl fun e => by simpa using h1.2.2.1.1 e

theorem Which.adds_given : ∀ c : Which, c.adds.given = true := by intro c; cases c <;> rfl

section
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The step that adds to a counter: by the line `c`, step `o` of the leg `j` of the thread `u`, whose numbers are `a`. -/
structure Ways.Counting (u : Threads S) (j : Nat) (a : Spot) (o : Nat) (c : Which) : Prop where
  told : (W.who u).Told a (j + (W.who u).skip) o c
  tag : ∃ t, W.tag u j = some (t, a) ∧ (o, c) ∈ t.tells

/-- What the step is. -/
def Counts1 (k : Job) (m amt : Nat) (red : Bool) (r : Rec) : Prop := match red with
  | false => ∃ v, r = ⟨[[.acc ⟨glw k .counters (128 * m) 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [amt] 4) (some .ret) v⟩]], []⟩
  | true => ∃ v, r = ⟨[[.issue .elem]], [[⟨glw k .counters (128 * m) 4, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [amt] 4) none v⟩]]⟩

variable {W}
theorem Ways.Counting.record {u : Threads S} {j : Nat} {a : Spot} {o : Nat} {c : Which} (h : W.Counting u j a o c) {r : Rec} (hr : (X.all u)[W.base u j + o]? = some r) (hh : X.Here u (W.base u j + o)) :
    Counts1 ⟨S, u.1⟩ (c.word (W.who u) a) (share (ones (W.who u).rows (c.word (W.who u) a)) ((W.who u).seat a c)) c.red r := by
  obtain ⟨t, hx, hc⟩ := h.tag
  have f := W.fits u
  have H := X.setup u.1
  obtain ⟨it, hit, rfl, hp, hargs, hby⟩ := Tag.tells_item (W.tag_ok u hx) hc
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have I := (W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it hit le_rfl hi
  have hon : it.on = none := by unfold Item.place at hp; cases h : it.on with | none => rfl | some => simp [h] at hp
  have A := I.at_ (W.coded u) ((W.tape u).next hr) hon
  have hw := (h.told.tile f).1
  have hf : (Glo.count c).fits (W.who u) a := by
    have hb := f.b
    have h0 := h.told
    generalize j + (W.who u).skip = jj at h0
    generalize it.o = oo at h0
    clear h
    cases h0 with
    | mix | norm => trivial
    | mixR i h => simp only [Glo.fits]; have := f.rows; unfold Who.mixes at h; omega
    | normR i h => simp only [Glo.fits]; have := f.rows; unfold Who.norms Who.tasks at h; omega
    | toNorm s h _ _ e | toMix s h _ _ e => have h1 := split_lt f h; have := f.rows; unfold Who.tiles at h1; simp only [Glo.fits]; omega
  have hb : 128 * c.word (W.who u) a + 4 ≤ Buf.counters.bytes (Job.rows ⟨S, u.1⟩) := by change _ ≤ 4194304; have := hw.2; omega
  have ev : ∀ t : Term, t.given = true → t.eval (W.val u j) = t.eval ((W.who u).low a) := fun t ht => Term.eval_given (fun v hv => W.val_low u hx hv) ht
  rw [hargs, List.map_cons, List.map_cons, List.map_nil, ev _ (Glo.given _), ev _ c.adds_given, Glo.eval H (W.words u) f hf hb] at A
  have hm : (Buf.counters.addr (Job.ℓ ⟨S, u.1⟩) + 128 * c.word (W.who u) a) % 4 = 0 := H.multiple (b := .counters) rfl (by omega)
  rw [← h.told.share f]
  generalize (lines it.pc).2 = l at A hby
  unfold addsBy at hby
  split at hby
  · rw [← Option.some.inj hby]
    obtain ⟨v, -, e, -⟩ := A.atom_global H rfl hb hm
    exact ⟨v, e⟩
  · rw [← Option.some.inj hby]
    exact A.redAsync_global H rfl hb hm
  · cases hby

/-- The four bytes of the counter `m`, which every launch calls the same. -/
def cntw (S : Launches) (m : Nat) : List (sid S).Loc := (List.range 4).map fun q => ((none, .heap 0 (128 * m + q)) : MegaMhc.Loc)
theorem glw_byte (X : Run S) (κ : Fin S.launches.length) (m : Nat) : (glw ⟨S, κ⟩ .counters (128 * m) 4).map (sid S).byte = cntw S m := by
  unfold cntw glw
  rw [List.map_map]
  exact List.map_congr_left fun q _ => byte_gl (k := ⟨S, κ⟩) .counters _ (X.setup κ).mem

/-- **What launch `κ` adds at seat `p` of the counter `m`.** -/
def Ways.Fills (W : Ways X) (κ m p : Nat) (e : X.E) : Prop :=
  ∃ u j a o c, u.1.val = κ ∧ W.Counting u j a o c ∧ c.word (W.who u) a = m ∧ (W.who u).seat a c = p ∧ X.From e u (W.base u j + o) ∧ X.H.IsMemOp e

/-- What the event is: of the thread's step `i`. -/
inductive Add (X : Run S) (u : Threads S) (i m amt : Nat) (e : X.E) : Bool → Prop
  | own {v : Val} (h : X.H.ev e = .own u (u, i) 0 (.acc ⟨glw ⟨S, u.1⟩ .counters (128 * m) 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [amt] 4) (some .ret) v⟩)) : Add X u i m amt e false
  | unit {i0 : X.E} {v : Val} (h0 : X.H.ev i0 = .own u (u, i) 0 (.issue .elem)) (h : X.H.ev e = .unit i0 ⟨glw ⟨S, u.1⟩ .counters (128 * m) 4, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [amt] 4) none v⟩) : Add X u i m amt e true

theorem Counts1.add {u : Threads S} {i m amt : Nat} {red : Bool} {r : Rec} (h : Counts1 ⟨S, u.1⟩ m amt red r) (hr : (X.all u)[i]? = some r) {e : X.E} (hf : X.From e u i) (hm : X.H.IsMemOp e) : Add X u i m amt e red := by
  cases red with
  | false =>
    obtain ⟨v, rfl⟩ := h
    rcases hf with ⟨k, z, h⟩ | ⟨i0, b, z, h, h0⟩
    · obtain ⟨r', n, hr', hz⟩ := Run.own_pos h
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      rcases k with _ | k <;> [skip; simp at hz]
      rcases n with _ | n <;> [skip; simp at hz]
      cases hz; exact .own h
    · obtain ⟨u', i', n, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
      rw [h0] at h3
      injection h3 with h3 h6 _ _
      subst h3; cases h6
      obtain rfl := Option.some.inj (hr.symm.trans h1)
      simp at h2
  | true =>
    obtain ⟨v, rfl⟩ := h
    rcases hf with ⟨k, z, h⟩ | ⟨i0, b, z, h, h0⟩
    · obtain ⟨r', n, hr', hz⟩ := Run.own_pos h
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      rcases k with _ | k <;> [skip; simp at hz]
      rcases n with _ | n <;> [skip; simp at hz]
      cases hz; simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
    · obtain ⟨u', i', n, j', r', b0, z', name, h1, h2, h3, h4, h5, -⟩ := Run.unit_pos h
      rw [h0] at h3
      injection h3 with h3 h6 _ h7
      subst h3 h7; cases h6
      obtain rfl := Option.some.inj (hr.symm.trans h1)
      rcases n with _ | n <;> [skip; simp at h2]
      rcases j' with _ | j' <;> [skip; simp at h2]
      cases h2; cases h4
      obtain ⟨fp, op⟩ := b
      simp only [Access.mk.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      cases op <;> simp [Op.mapR] at h5
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
      exact .unit h0 h

/-- One step makes one. -/
theorem Counts1.one {u : Threads S} {i m amt : Nat} {red : Bool} {r : Rec} (h : Counts1 ⟨S, u.1⟩ m amt red r) (hr : (X.all u)[i]? = some r) {e e' : X.E} (hf : X.From e u i) (hm : X.H.IsMemOp e) (hf' : X.From e' u i) (hm' : X.H.IsMemOp e') : e = e' := by
  cases h.add hr hf hm with
  | own h1 =>
    cases h.add hr hf' hm' with
    | own h2 => obtain ⟨v, rfl⟩ := h; exact (Run.own_one u hr rfl h1 h2).1
  | unit h1 h2 =>
    cases h.add hr hf' hm' with
    | unit h1' h2' =>
      obtain ⟨v, rfl⟩ := h
      obtain ⟨name, hi, hn⟩ := X.named
      have key : ∀ {e i0 : X.E} {b : Access Loc X.E .unit}, X.H.ev i0 = .own u (u, i) 0 (.issue .elem) → X.H.ev e = .unit i0 b → name e = .unit u i 0 0 := by
        intro e i0 b h1 h2
        obtain ⟨u', i', n, j', r', b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name hn h2
        have h8 := hn i0
        rw [h1, h6] at h8
        simp only [Prog.evAt, Option.map_eq_some_iff] at h8
        obtain ⟨z, h9, h10⟩ := h8
        simp only [Event.mapE] at h10
        injection h10 with a1 a2 a3 a4
        subst a1; cases a2
        obtain rfl := Option.some.inj (hr.symm.trans h4)
        rcases n with _ | n <;> [skip; simp at h5]
        rcases j' with _ | j' <;> [skip; simp at h5]
        exact h3
      exact hi ((key h1 h2).trans (key h1' h2').symm)

theorem Add.adds {u : Threads S} {i m amt : Nat} {red : Bool} {e : X.E} (h : Add X u i m amt e red) : Adds X.H (cntw S m) e amt ∧ X.H.proxy e = .generic ∧ X.H.scope? e = some .gpu ∧ X.H.fp e = cntw S m ∧ X.H.thOf e = some u ∧ (red = true → X.H.rel e) := by
  cases h with
  | own h =>
    have hf : X.H.fp e = cntw S m := (Exec.fp_own h).trans (glw_byte X _ _)
    obtain ⟨h1, h2⟩ := Adds.own h hf
    exact ⟨h1, h2, by simp [Exec.scope?, Exec.acc?, h, Op.mapR, Op.scope?], hf, by simp [Exec.thOf, h], nofun⟩
  | @unit i0 v h0 h =>
    have hf : X.H.fp e = cntw S m := (Exec.fp_unit h).trans (glw_byte X _ _)
    obtain ⟨h1, h2⟩ := Adds.unit h h0 hf
    exact ⟨h1, h2, by simp [Exec.scope?, Exec.acc?, h, Op.mapR, Op.scope?], hf, by simp [Exec.thOf, h, h0], fun _ => by simp [Exec.rel, Exec.acc?, h, Op.mapR, Op.rel]⟩

/-! ## The seats' events -/

/-- The tokens of launch `κ`. -/
theorem Ways.rows_eq (W : Ways X) (u : Threads S) : (W.who u).rows = Job.rows ⟨S, u.1⟩ := (W.words u).rows

theorem Run.From.step {e : X.E} {u : Threads S} {n : Nat} (h : X.From e u n) : ∃ i0 k z, X.H.ev i0 = .own u (u, n) k z := by
  rcases h with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
  exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
theorem Run.From.same {e : X.E} {u u' : Threads S} {n n' : Nat} (h : X.From e u n) (h' : X.From e u' n') : u = u' ∧ n = n' := by
  rcases h with ⟨k, z, h⟩ | ⟨i, _, z, h, h1⟩ <;> rcases h' with ⟨k', z', h'⟩ | ⟨i', _, z', h', h1'⟩ <;> rw [h] at h' <;> cases h'
  · exact ⟨rfl, rfl⟩
  · rw [h1] at h1'; cases h1'; exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem tells_apart : (Tag.all.all fun t => t.tells.all fun x => t.tells.all fun y => !Nat.beq x.1 y.1 || decide (x = y)) = true := by decide +kernel

theorem Ways.Counting.within {u : Threads S} {j : Nat} {a : Spot} {o : Nat} {c : Which} (h : W.Counting u j a o c) : ∃ t, W.tag u j = some (t, a) ∧ (o, c) ∈ t.tells ∧ o < t.log.len := by
  obtain ⟨t, hx, hc⟩ := h.tag
  obtain ⟨it, hit, rfl, -⟩ := Tag.tells_item (W.tag_ok u hx) hc
  obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u hx)
  exact ⟨t, hx, hc, ((walk_o hf).2 it hit).2⟩

/-- **An adder's event and its record.** -/
theorem Ways.Fills.add {κ m p : Nat} {e : X.E} (h : W.Fills κ m p e) : ∃ u i red, u.1.val = κ ∧ Add X u i m (share (ones (Job.rows ⟨S, u.1⟩) m) p) e red := by
  obtain ⟨u, j, a, o, c, h1, h2, rfl, rfl, h5, h6⟩ := h
  obtain ⟨i0, k, z, h7⟩ := h5.step
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h7
  have := (h2.record hr (Run.here h7)).add hr h5 h6
  rw [W.rows_eq] at this
  exact ⟨u, _, _, h1, this⟩

/-- **An adder's step is where its seat is filled.** -/
theorem Ways.Counting.only {W : Ways X} {u : Threads S} {j : Nat} {a : Spot} {o : Nat} {c : Which} (h : W.Counting u j a o c) {e : X.E} (h' : W.Fills u.1.val (c.word (W.who u) a) ((W.who u).seat a c) e) :
    X.From e u (W.base u j + o) ∧ X.H.IsMemOp e := by
  obtain ⟨u', j', a', o', c', h1', h2', h3', h4', h5', h6'⟩ := h'
  have hκ : u.1 = u'.1 := Fin.ext h1'.symm
  obtain ⟨e1, e2, e3, e4, rfl, rfl⟩ := h.told.one (W.fits u) (W.fits u') (W.mates rfl hκ.symm) h2'.told h3'.symm h4'.symm
  obtain rfl : u = u' := by
    rw [W.isB, W.isB] at e1
    rw [W.isW, W.isW] at e2
    rw [W.isL, W.isL] at e3
    obtain ⟨κ1, b1, t1⟩ := u
    obtain ⟨κ2, b2, t2⟩ := u'
    dsimp only at *
    subst hκ
    obtain rfl := Fin.ext e1
    obtain rfl : t1 = t2 := Fin.ext (by omega)
    rfl
  obtain rfl : j = j' := by omega
  exact ⟨h5', h6'⟩

/-- **A seat has one event.** -/
theorem Ways.Fills.one {κ m p : Nat} {e e' : X.E} (h : W.Fills κ m p e) (h' : W.Fills κ m p e') : e = e' := by
  obtain ⟨u, j, a, o, c, rfl, h2, rfl, rfl, h5, h6⟩ := h
  obtain ⟨h5', h6'⟩ := h2.only h'
  obtain ⟨i0, k, z, h7⟩ := h5.step
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h7
  exact (h2.record hr (Run.here h7)).one hr h5 h6 h5' h6'

/-- And an event one seat. -/
theorem Ways.Fills.same {κ κ' m p p' : Nat} {e : X.E} (h : W.Fills κ m p e) (h' : W.Fills κ' m p' e) : κ = κ' ∧ p = p' := by
  obtain ⟨u, j, a, o, c, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨u', j', a', o', c', h1', h2', h3', h4', h5', h6'⟩ := h'
  obtain ⟨rfl, hi⟩ := h5.same h5'
  obtain ⟨t, hx, hc, ho⟩ := h2.within
  obtain ⟨t', hx', hc', ho'⟩ := h2'.within
  obtain ⟨rfl, rfl⟩ := W.leg_one _ hx hx' ho ho' hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))
  refine ⟨h1.symm.trans h1', ?_⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tells_apart t (Tag.mem_all _ (W.tag_ok u hx))) _ hc) _ hc'
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, decide_eq_true_eq, Prod.mk.injEq, true_and] at this
  subst this
  exact h4.symm.trans h4'

/-- The tokens of the launch `κ`. -/
def rowsAt (S : Launches) (κ : Nat) : Nat := if h : κ < S.launches.length then Job.rows ⟨S, ⟨κ, h⟩⟩ else 0
theorem rowsAt_eq (u : Threads S) : rowsAt S u.1.val = Job.rows ⟨S, u.1⟩ := by unfold rowsAt; rw [dite_eq_left u.1.isLt]

theorem Ways.Fills.bound {κ m p : Nat} {e : X.E} (h : W.Fills κ m p e) : κ < S.launches.length ∧ Tile (rowsAt S κ) m ∧ p ≤ ones (rowsAt S κ) m := by
  obtain ⟨u, j, a, o, c, rfl, h2, rfl, rfl, h5, h6⟩ := h
  have := h2.told.tile (W.fits u)
  rw [rowsAt_eq, ← W.rows_eq]
  exact ⟨u.1.isLt, this.1, this.2.1⟩

theorem mem_cntw {m : Nat} {l : (sid S).Loc} : l ∈ cntw S m ↔ ∃ v < 4, l = ((none, .heap 0 (128 * m + v)) : MegaMhc.Loc) := by
  simp [cntw, eq_comm]

/-- **Whatever writes a byte of a counter fills a seat of it.** -/
theorem Ways.count_write (W : Ways X) {e : X.E} (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) {m : Nat} {l : (sid S).Loc} (hl : l ∈ cntw S m) (hin : X.H.In e l) : ∃ κ p, W.Fills κ m p e := by
  obtain ⟨v, hv, rfl⟩ := mem_cntw.1 hl
  have hm : X.H.IsMemOp e := .inr hw
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap (κ := ⟨0, by obtain ⟨u, -⟩ := X.hits hi hm; exact Nat.zero_lt_of_lt u.1.isLt⟩) (b := .counters) hi hm hin
  obtain rfl := U.writes.2 hw
  obtain ⟨m', v', h1, h2, h3, c, rfl⟩ := H.counts U.who
  obtain ⟨c', h4, -⟩ := Tag.item_tells (W.tag_ok u U.tag) U.item U.place
  have h5 : W.Counting u j x.2 it.o c' := ⟨Who.told U.who h4, x.1, U.tag, h4⟩
  have F : W.Fills u.1.val (c'.word (W.who u) x.2) ((W.who u).seat x.2 c') e := ⟨u, j, x.2, it.o, c', rfl, h5, rfl, rfl, U.step, hm⟩
  obtain ⟨u', i, red, -, h6⟩ := F.add
  have h7 := h6.adds.2.2.2.1
  unfold Exec.In at hin
  rw [h7] at hin
  obtain ⟨v'', hv'', h8⟩ := mem_cntw.1 hin
  simp only [Prod.mk.injEq, Loc.heap.injEq, true_and] at h8
  obtain rfl : c'.word (W.who u) x.2 = m := by omega
  exact ⟨_, _, F⟩

/-- **A thread that has the step has its addition.** -/
theorem Ways.Counting.there {u : Threads S} {j : Nat} {a : Spot} {o : Nat} {c : Which} (h : W.Counting u j a o c) (hi : W.base u j + o < (X.all u).length) (hh : X.Here u (W.base u j + o + 1)) :
    ∃ e, W.Fills u.1.val (c.word (W.who u) a) ((W.who u).seat a c) e ∧ X.From e u (W.base u j + o) := by
  have hr := List.getElem?_eq_getElem hi
  have R := h.record hr (hh.mono (Nat.le_succ _))
  suffices ∃ e, X.From e u (W.base u j + o) ∧ X.H.IsMemOp e from
    let ⟨e, h1, h2⟩ := this
    ⟨e, ⟨u, j, a, o, c, rfl, h, rfl, rfl, h1, h2⟩, h1⟩
  generalize share _ _ = amt at R
  generalize c.red = red at R
  cases red with
  | false =>
    obtain ⟨v, hv⟩ := R
    obtain ⟨e, he⟩ := hh _ (Nat.lt_succ_self _) 0 0 _ (by unfold ownAt; rw [hr, hv]; rfl)
    exact ⟨e, .inl ⟨_, _, he⟩, by simp [Exec.IsMemOp, Exec.Reads, Exec.acc?, he, Op.mapR, Op.reads]⟩
  | true =>
    obtain ⟨v, hv⟩ := R
    have hz : ownAt X.all u (W.base u j + o) 0 0 = some (.issue .elem) := by unfold ownAt; rw [hr, hv]; rfl
    obtain ⟨e, he⟩ := hh _ (Nat.lt_succ_self _) 0 0 _ hz
    obtain ⟨e', i0, b, h1, h2, nm, h3⟩ := X.units he hr (u := 0) (j' := 0) (b0 := _) (by rw [hv]; rfl) hz
    refine ⟨e', .inr ⟨_, _, _, h1, h2⟩, .inr ?_⟩
    have := congrArg (fun a : Access MegaMhc.Loc _ .unit => a.op.writes) h3
    simp only [Exec.Writes, Exec.acc?, h1]
    obtain ⟨fp, op⟩ := b
    cases op <;> simp_all [Op.writes, Op.mapR]
end
end Lachesis.MegaMhc
