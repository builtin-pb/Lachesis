import Kernels.MegaMhc.CellRanks

/-! # No race in the Tensor Memory between its data's uses

A cell of A or D has a round and each load, store and product a rank there; the allocation and the free are apart (CellEnds.lean). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The round of the slot of column `n` past the first one. -/
def cellRound (n : Nat) : List Nat := if n < 128 then aC (n / 32) else dC ((n - 128) / 24)

/-- The lane that stores the cell in row `r`, by its warp and number. -/
def cellLane (n r : Nat) : Nat × Nat := (4 + 4 * (n / 32 % 2) + r / 32, 4 * (r % 32 % 8) + n % 32 % 8 / 2)

/-- What an operation of rank `r` is there. -/
inductive CellForm (u : Who) (n r0 r : Nat) : AsyncOp → Op Nat .unit → Prop
  | store {V : Nat} (h : n < 128) (hr : r % 2 = 0) (lane : (u.w, u.l) = cellLane n r0) : CellForm u n r0 r .tcSt (.write .weak V)
  | load {v : Val} (h : 128 ≤ n) (hr : r % 2 = 1) : CellForm u n r0 r .tcLd (.read .weak (.feed .tmem) v)
  | mulA {q : Nat} {v : Val} (h : n < 128) (hr : r % 2 = 1) (hw : u.w = 2) (el : u.el = true) : CellForm u n r0 r (.mma (u.base + 128 + 24 * q) (64, 24) false) (.read .weak (.feed .tmem) v)
  | mulC {v : Val} (h : 128 ≤ n) (hr : r % 2 = 0) (hw : u.w = 2) (el : u.el = true) : CellForm u n r0 r (.mma (u.base + 128 + 24 * ((n - 128) / 24)) (64, 24) false) (.read .weak (.feed .acc) v)
  | mulD {V : Nat} (h : 128 ≤ n) (hr : r % 2 = 0) (hw : u.w = 2) (el : u.el = true) : CellForm u n r0 r (.mma (u.base + 128 + 24 * ((n - 128) / 24)) (64, 24) false) (.write .weak V)

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- **What a use of the cell in row `r0` is to its slot**, `n` columns past the block's first, of rank `r`. -/
structure Celled (W : Ways X) (n r0 : Nat) (e : X.E) (u : Threads S) (r : Nat) (i0 : X.E) (b : Access Loc X.E .unit) (pos : Nat) (o : AsyncOp) (b0 : Op Nat .unit) : Prop where
  rank : W.Rank (X.H.CompletedBy e) e u (cellRound n) r
  ev : X.H.ev e = .unit i0 b
  own : X.H.ev i0 = .own u (u, pos) 0 (.issue o)
  one : ∀ {i1 z}, X.H.ev i1 = .own u (u, pos) 0 z → i0 = i1
  op : ∃ f : X.E → Nat, b.op.mapR f = b0
  form : CellForm (W.who u) n r0 r o b0
  addr : X.H.address e = some 0

theorem cell_space (X : Run S) (κ : Fin S.launches.length) (c r j : Nat) : X.H.space (cl ⟨S, κ⟩ c r j) = .tmem := by
  obtain ⟨name, -, -, -, -, -, -, hs, hh, -⟩ := id X.he
  rw [hs]
  change ((some κ.val).bind (S.launches[·]?)).elim .global (fun g => g.d.V.spaceOf (.cell c r j)) = _
  rw [Option.bind_some, List.getElem?_eq_getElem κ.isLt]; rfl

/-- An access that names no byte of a buffer names its first at address 0. -/
theorem address_zero {e : X.E} (hi : ¬X.H.IsInit e) (hne : ∃ l, X.H.In e l) (h : ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ ∀ i o, l'.2 ≠ .heap i o) : X.H.address e = some 0 := by
  obtain ⟨fp, h1, h2⟩ := fp_raw hi
  rw [h2]
  obtain ⟨l, hl⟩ := hne
  unfold Exec.In at hl h
  rw [h1] at hl h
  cases fp with
  | nil => simp at hl
  | cons l0 fp =>
    obtain ⟨⟨a, l'⟩, h3, h4⟩ := h _ (List.mem_map_of_mem (List.mem_cons_self ..))
    dsimp only at h4
    rw [Launches.byte_own h4] at h3
    rw [((Launches.lone h4 : (sid S).Lone (a, l')).name _).1 h3.symm]
    exact Launches.address_own h4 _

section
variable {a b : X.E} {κ : Fin S.launches.length} {c r0 j n : Nat} {u u' : Threads S} {r r' : Nat} {i0 i1 : X.E} {ba bb : Access Loc X.E .unit} {pa pb : Nat} {oa ob : AsyncOp} {ca cb : Op Nat .unit}

theorem operand_mapR {R R' : Type} {f : R → R'} {p : Perf} (o : Op R p) : (o.mapR f).operand? = o.operand? := by
  cases o <;> first | rfl | (rename_i u; cases u <;> rfl) | (rename_i u _; cases u <;> rfl) | simp [Op.mapR, Op.operand?]

theorem Celled.plain (h : W.Celled n r0 a u r i0 ba pa oa ca) : (∀ q, X.H.operand? a ≠ some (.map q)) ∧ X.H.proxy a ≠ .texture ∧ X.H.issueOf a = some i0 ∧ X.H.obj a = false := by
  obtain ⟨-, h1, h2, -, ⟨f, h3⟩, h4, -⟩ := h
  obtain ⟨fp, op⟩ := ba
  refine ⟨fun q => ?_, by simp only [Exec.proxy, h1]; (repeat' split) <;> simp, by simp [issueOf, h1], ?_⟩
  · cases h4 <;> cases op <;> simp_all [operand?, acc?, Op.operand?, Op.mapR]
  · rw [obj_unit h1]; cases h4 <;> cases op <;> simp_all [Op.obj, Op.mapR]

theorem Celled.cause (ha : W.Celled n r0 a u r i0 ba pa oa ca) (hb : W.Celled n r0 b u' r' i1 bb pb ob cb) (la : X.H.In a (cl ⟨S, κ⟩ c r0 j)) (lb : X.H.In b (cl ⟨S, κ⟩ c r0 j)) (hne : a ≠ b) (h : X.H.BaseCause a b) : X.H.Cause a b :=
  haveI : (sid S).Lone (cl ⟨S, κ⟩ c r0 j) := Launches.lone nofun
  BaseCause.on_cell h la lb (cell_space X κ c r0 j) hne ha.plain.1 hb.plain.1 ha.plain.2.1 hb.plain.2.1 (ha.addr.trans hb.addr.symm)

/-- The lower rank is first, where the ranks are a round apart or where a thread's own order goes on. -/
theorem Celled.lt (ha : W.Celled n r0 a u r i0 ba pa oa ca) (hb : W.Celled n r0 b u' r' i1 bb pb ob cb) (la : X.H.In a (cl ⟨S, κ⟩ c r0 j)) (lb : X.H.In b (cl ⟨S, κ⟩ c r0 j)) (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (hne : a ≠ b) (hd : r % 2 ≠ r' % 2) (h : r < r') : X.H.Cause a b := by
  refine ha.cause hb la lb hne ?_
  have R := ha.rank; have R' := hb.rank
  obtain ⟨y, y', hy⟩ : ∃ y y', cellRound n = [y, y'] := by unfold cellRound; split <;> exact ⟨_, _, rfl⟩
  rw [hy] at R R'
  obtain ⟨f, hf, h5⟩ := R.across R' h1 h2 h (by omega)
  exact h5.elim (fun h => h ▸ hf.reach) hf.reach.path

/-- A write has an even rank. -/
theorem Celled.even (ha : W.Celled n r0 a u r i0 ba pa oa ca) (hw : X.H.Writes a) : r % 2 = 0 := by
  obtain ⟨-, e1, -, -, ⟨f, e2⟩, e3, -⟩ := ha
  cases e3 <;> first | assumption | (exfalso; obtain ⟨fp, op⟩ := ba; cases op <;> simp_all [Exec.Writes, Exec.acc?, Op.writes, Op.mapR])

/-- **A write and a use of its parity are of one thread**, and so in the order it issues them. -/
theorem Celled.line (ha : W.Celled n r0 a u r i0 ba pa oa ca) (hb : W.Celled n r0 b u' r' i1 bb pb ob cb) (la : X.H.In a (cl ⟨S, κ⟩ c r0 j)) (lb : X.H.In b (cl ⟨S, κ⟩ c r0 j)) (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (hne : a ≠ b) (hw : X.H.Writes a) (hd : r % 2 = r' % 2) :
    u = u' ∧ (pa < pb → X.H.Cause a b) ∧ (pb < pa → X.H.Cause b a) ∧ (pa = pb → X.H.SameUnit a b ∧ (X.H.operand? b = none ∨ X.H.operand? b = some .acc)) := by
  have cw : ∃ V, ca = .write .weak V := by
    obtain ⟨-, e1, -, -, ⟨f, e2⟩, e3, -⟩ := ha
    cases e3 <;> first | exact ⟨_, rfl⟩ | (exfalso; obtain ⟨fp, op⟩ := ba; cases op <;> simp_all [Exec.Writes, Exec.acc?, Op.writes, Op.mapR])
  -- the thread is one, and so is its accumulator
  have one : u = u' ∧ ((oa = .tcSt ∧ ob = .tcSt ∧ X.H.operand? b = none) ∨ (∃ d s w, oa = .mma d s w ∧ ob = .mma d s w) ∧ (X.H.operand? b = none ∨ X.H.operand? b = some .acc)) := by
    obtain ⟨V, rfl⟩ := cw
    obtain ⟨-, e1, -, -, ⟨f, e2⟩, e3, -⟩ := hb
    have hA := ha.form
    have key : X.H.operand? b = cb.operand? := by
      rw [← e2, operand_mapR]; simp [operand?, acc?, e1]
    generalize ha' : (Op.write .weak V : Op Nat .unit) = ca at hA
    cases hA with
    | store g1 g2 g3 =>
      cases e3 with
      | store k1 k2 k3 => rw [← k3, Prod.mk.injEq] at g3; exact ⟨who_one h1 h2 g3.1 g3.2, .inl ⟨rfl, rfl, key⟩⟩
      | _ => omega
    | mulD g1 g2 g3 g4 =>
      cases e3 with
      | mulC k1 k2 k3 k4 => obtain rfl := W.maker_one h1 h2 (g3.trans k3.symm) g4 k4; exact ⟨rfl, .inr ⟨⟨_, _, _, rfl, rfl⟩, .inr key⟩⟩
      | mulD k1 k2 k3 k4 => obtain rfl := W.maker_one h1 h2 (g3.trans k3.symm) g4 k4; exact ⟨rfl, .inr ⟨⟨_, _, _, rfl, rfl⟩, .inl key⟩⟩
      | _ => omega
    | _ => cases ha'
  obtain ⟨rfl, one⟩ := one
  have oan : X.H.operand? a = none := by
    obtain ⟨V, rfl⟩ := cw
    obtain ⟨-, e1, -, -, ⟨f, e2⟩, -, -⟩ := ha
    obtain ⟨fp, op⟩ := ba
    cases op <;> simp_all [operand?, acc?, Op.operand?, Op.mapR]
  obtain ⟨name, -, -, -, hro, -⟩ := id X.he
  have ia : X.H.Issued a i0 oa := ⟨ha.plain.2.2.1, by simp [asyncOp, ha.own]⟩
  have ib : X.H.Issued b i1 ob := ⟨hb.plain.2.2.1, by simp [asyncOp, hb.own]⟩
  refine ⟨rfl, fun h => ha.cause hb la lb hne (Pipe.toBase ⟨i0, i1, oa, ob, ia, ib, Prog.po_own hro ha.own hb.own (.inl h), ?_, ?_⟩), fun h => hb.cause ha lb la hne.symm (Pipe.toBase ⟨i1, i0, ob, oa, ib, ia, Prog.po_own hro hb.own ha.own (.inl h), ?_, ?_⟩), fun h => ?_⟩
  · rw [oan]; rcases one with ⟨rfl, rfl, h⟩ | ⟨⟨d, s, w, rfl, rfl⟩, h | h⟩ <;> rw [h] <;> simp [pipes]
  · rcases one with ⟨rfl, -⟩ | ⟨⟨d, s, w, rfl, -⟩, -⟩ <;> nofun
  · rw [oan]; rcases one with ⟨rfl, rfl, h⟩ | ⟨⟨d, s, w, rfl, rfl⟩, h | h⟩ <;> rw [h] <;> simp [pipes]
  · rcases one with ⟨-, rfl, -⟩ | ⟨⟨d, s, w, -, rfl⟩, -⟩ <;> nofun
  · subst h
    exact ⟨⟨i0, ia.1, by rw [ha.one hb.own]; exact ib.1⟩, one.elim (.inl ·.2.2) (·.2)⟩

/-- **No two uses race.** -/
theorem Celled.apart (ha : W.Celled n r0 a u r i0 ba pa oa ca) (hb : W.Celled n r0 b u' r' i1 bb pb ob cb) (la : X.H.In a (cl ⟨S, κ⟩ c r0 j)) (lb : X.H.In b (cl ⟨S, κ⟩ c r0 j)) (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (hne : a ≠ b) (hw : X.H.Writes a)
    (su : X.H.SameUnit a b → (X.H.operand? b).any (· != .acc)) : X.H.Cause a b ∨ X.H.Cause b a := by
  by_cases hd : r % 2 = r' % 2
  · obtain ⟨-, h3, h4, h5⟩ := ha.line hb la lb h1 h2 hne hw hd
    rcases Nat.lt_trichotomy pa pb with h | h | h
    · exact .inl (h3 h)
    · have := su (h5 h).1
      rcases (h5 h).2 with h | h <;> rw [h] at this <;> cases this
    · exact .inr (h4 h)
  · rcases Nat.lt_trichotomy r r' with h | rfl | h
    · exact .inl (ha.lt hb la lb h1 h2 hne hd h)
    · exact (hd rfl).elim
    · exact .inr (hb.lt ha lb la h1.symm h2.symm hne.symm (Ne.symm hd) h)

/-- **The source of a read of a cell**: of a write `x` before the read (`Celled.lt`, or `Celled.line` for an accumulator) the source is `x` or issued with or after it, by the same thread. -/
theorem Celled.source {w e x : X.E} {v v' : Threads S} {m m' : Nat} {iw ix : X.E} {bw bx : Access Loc X.E .unit} {pw px : Nat} {ow ox : AsyncOp} {cw cx : Op Nat .unit} (hrf : X.H.rf w (cl ⟨S, κ⟩ c r0 j) e) (hx : W.Celled n r0 x v m ix bx px ox cx) (wx : X.H.Writes x) (lx : X.H.In x (cl ⟨S, κ⟩ c r0 j)) (hxe : x ≠ e) (hc : X.H.Cause x e)
    (hw : W.Celled n r0 w v' m' iw bw pw ow cw) (h1 : v.1 = v'.1) (h2 : v.2.1.val = v'.2.1.val) : w = x ∨ v = v' ∧ px ≤ pw := by
  obtain ⟨ww, -, lw, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
  by_cases h4 : w = x
  · exact .inl h4
  have hco := X.ha.co_of_cause_rf hrf wx lx (Ne.symm h4) hxe hc
  obtain ⟨h5, -, h6, h7⟩ := hx.line hw lx lw h1 h2 (Ne.symm h4) wx (hx.even wx |>.trans (hw.even ww).symm)
  refine .inr ⟨h5, ?_⟩
  by_contra h
  exact X.ha.co_cycle hco (X.ha.co_of_cause ww wx ⟨_, lw, lx⟩ h4 (h6 (Nat.lt_of_not_le h)))

theorem who_cell {w l r c i n : Nat} (hl : l < 32) (hw : 4 ≤ w ∧ w < 12) (hi : i < 16) (hc : c < 2) (hr : r = 32 * (w % 4) + (l / 4 + 8 * (i % 4 / 2))) (hn : n = 32 * (2 * c + (w / 4 - 1)) + (8 * (i / 4) + 2 * (l % 4) + i % 2)) : (w, l) = cellLane n r ∧ n < 128 ∧ n / 32 = 2 * c + (w / 4 - 1) := by
  have h1 : n / 32 = 2 * c + (w / 4 - 1) := by omega
  have h2 : r / 32 = w % 4 := by omega
  have h3 : r % 32 % 8 = l / 4 := by omega
  have h4 : n % 32 % 8 / 2 = l % 4 := by omega
  refine ⟨?_, by omega, h1⟩
  unfold cellLane; rw [h1, h2, h3, h4, Prod.mk.injEq]
  omega

/-- **A store has its rank by its split, hidden block and turn.** -/
theorem Use.store_celled (B : W.Begun) (hm : X.H.IsMemOp a) (hi : ¬X.H.IsInit a) {t : Thread ⟨S, κ⟩} {j' : Nat} {x : Tag × Spot} {it : Item} {g q k c' i : Nat} {el : Bool} (U : W.Use a ⟨κ, t⟩ j' x it (.tcSt (2 * c' + g)) true) (ht : x.1 = .postK g el q k)
    (hc : c' < 2) (hi' : i < 16) (hr0 : r0 = 32 * ((W.who ⟨κ, t⟩).w % 4) + ((W.who ⟨κ, t⟩).l / 4 + 8 * (i % 4 / 2))) (hj : j = (W.who ⟨κ, t⟩).base + 32 * (2 * c' + g) + (8 * (i / 4) + 2 * ((W.who ⟨κ, t⟩).l % 4) + i % 2)) (hl : X.H.In a (cl ⟨S, κ⟩ t.1.val r0 j))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ (Place.tcSt (2 * c' + g)).Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j') t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base true l') :
    (W.who ⟨κ, t⟩).base ≤ j ∧ ∃ s r i0 b o b0, j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ r < 4 ∧ 2 * c' + g = 2 * (r % 2) + g ∧ (aIn g r < it.o ∧ it.o < aWait g r) ∧ W.Celled (j - (W.who ⟨κ, t⟩).base) r0 a ⟨κ, t⟩ (2 * (8 * s + 2 * k + r / 2)) i0 b (W.base ⟨κ, t⟩ j' + it.o) o b0 := by
  have hL := (W.fits ⟨κ, t⟩).l
  have plain : ∀ {l' : Loc}, Plain ⟨S, κ⟩ l' → ∀ i o, l'.2 ≠ .heap i o := by intro _ h; obtain ⟨l0, rfl, h, -⟩ := h.apart; exact h
  obtain ⟨rec, hr, R0⟩ := U.record
  obtain ⟨i0, b, h1, h2, ⟨V, hV⟩, s, r, hj', hr4, hm', hw', F, R⟩ := U.store_rank B hm ht rfl hl
  have hw := U.who; unfold Who.At at hw; rw [ht] at hw
  obtain ⟨w1, w2, w3, -⟩ := hw
  subst w3
  obtain ⟨e1, e2, e3⟩ := who_cell (n := j - (W.who ⟨κ, t⟩).base) hL ⟨w1, w2⟩ hi' hc hr0 (by omega)
  obtain ⟨ys, q0, -, -, rfl⟩ := R0
  refine ⟨by omega, s, r, i0, b, _, .write .weak V, hj', hr4, hm', hw', ⟨by unfold cellRound; rw [ite_eq_left e2, e3]; exact R, h1, h2, fun {i1 z} h => (Run.own_one _ hr rfl h2 h).1, ⟨fun _ => 0, by rw [hV]; rfl⟩, .store e2 (by omega) e1, address_zero hi ⟨_, hl⟩ fun l hl => ?_⟩⟩
  obtain ⟨l', rfl, h | ⟨-, _, -, rfl⟩⟩ := hits l hl
  exacts [⟨_, rfl, plain h⟩, ⟨_, rfl, nofun⟩]

/-- **Every use of a cell but the allocation and the free has a rank there.** -/
theorem celled (B : W.Begun) (hm : X.H.IsMemOp a) (hi : ¬X.H.IsInit a) {t : Thread ⟨S, κ⟩} {j' : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use a ⟨κ, t⟩ j' x it p wr) (D : CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 j) (hl : X.H.In a (cl ⟨S, κ⟩ t.1.val r0 j))
    (hits : ∀ l, X.H.In a l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, κ⟩ (W.val ⟨κ, t⟩ j') t.1.val (t.2.val / 32) (t.2.val % 32) x.2.d (W.who ⟨κ, t⟩).base wr l') (ha : p ≠ .alloc) (hd : p ≠ .dealloc) :
    (W.who ⟨κ, t⟩).base ≤ j ∧ ∃ r i0 b pos o b0, W.Celled (j - (W.who ⟨κ, t⟩).base) r0 a ⟨κ, t⟩ r i0 b pos o b0 := by
  have hL := (W.fits ⟨κ, t⟩).l
  have plain : ∀ {l' : Loc}, Plain ⟨S, κ⟩ l' → ∀ i o, l'.2 ≠ .heap i o := by intro _ h; obtain ⟨l0, rfl, h, -⟩ := h.apart; exact h
  obtain ⟨rec, hr, R0⟩ := U.record
  cases D with
  | alloc _ h => exact (ha h).elim
  | free _ h => exact (hd h).elim
  | @store g q k c' i el ht hc hp hw hi' hr0 hj =>
    subst hp hw
    obtain ⟨h1, s, r, i0, b, o, b0, -, -, -, -, C⟩ := U.store_celled B hm hi ht hc hi' hr0 hj hl hits
    exact ⟨h1, _, i0, b, _, o, b0, C⟩
  | @mulA q k o x' i s v z acc ht hk hp hw hv hz hr0 hj =>
    subst hp hw
    obtain ⟨i0, b, h1, h2, D⟩ := U.unit rfl hm hl (np_cl X rfl)
    have w1 := U.who; unfold Who.At at w1; rw [ht] at w1
    have hq : q < 2 := by obtain ⟨-, -, -, s, -, -, h, -⟩ := w1; omega
    have hk' : ∀ {n0 : Nat}, b.fp = rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24 → False := fun h => by
      unfold Exec.In at hl
      rw [Exec.fp_unit h1, h] at hl
      obtain ⟨l', h3, h4⟩ := List.mem_map.1 hl
      simp only [rowsOf, List.mem_map, List.mem_range] at h3
      obtain ⟨v', -, rfl⟩ := h3
      rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h4
      simp only [Prod.mk.injEq, Option.some.injEq, Front.Loc.cell.injEq] at h4
      omega
    have ho : ∃ v, b.op = .read .weak (.feed .tmem) v := by
      rcases D with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · exfalso
        unfold Exec.In at hl
        rw [Exec.fp_unit h1] at hl
        obtain ⟨l', h3, h4⟩ := List.mem_map.1 hl
        obtain ⟨o1, rfl⟩ := h l' h3
        rw [byte_sm (k := ⟨S, κ⟩)] at h4; simp [sm] at h4
      · exact (hk' (n0 := 0) h).elim
      · exact (hk' (n0 := 0) h).elim
    obtain ⟨V, hV⟩ := ho
    obtain ⟨w2, w3, s1, r, -, -, -, ⟨hr8, -⟩, hr4, -, R, -⟩ := U.mul_ranks B ht rfl h1 h2 (by rw [hV]; rfl)
    obtain ⟨u0, V0, rfl⟩ := R0
    refine ⟨by omega, _, i0, b, _, _, .read .weak (.feed .tmem) V, ⟨by unfold cellRound; rw [ite_eq_left (by omega), show (j - (W.who ⟨κ, t⟩).base) / 32 = (4 * i + s) / 4 by omega]; exact R, h1, h2, fun {i1 z} h => (Run.own_one _ hr rfl h2 h).1, ⟨fun _ => 0, by rw [hV]; rfl⟩, .mulA (by omega) (by omega) w2 w3, address_zero hi ⟨_, hl⟩ fun l hl => ?_⟩⟩
    obtain ⟨l', rfl, _, -, ⟨-, _, -, rfl⟩ | ⟨-, _, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩⟩ := hits l hl
    all_goals exact ⟨_, rfl, nofun⟩
  | @mulD q k n o x' v z acc ht hp hw hv hz hr0 hj =>
    subst hp
    obtain ⟨i0, b, h1, h2, D⟩ := U.unit rfl hm hl (np_cl X rfl)
    have w1 := U.who; unfold Who.At at w1; rw [ht] at w1
    have hq : q < 2 := by obtain ⟨-, -, -, s, -, -, h, -⟩ := w1; omega
    have hn : n < 16 := by
      have hp := List.all_eq_true.1 (List.all_eq_true.1 cells_ok x.1 (Tag.mem_all _ (Who.okay (W.fits _) U.tag))) it U.item
      rw [U.place, ht] at hp
      simp only [cellsOk, decide_eq_true_eq] at hp
      exact hp.2.2
    have ho : (∃ v, b.op = .read .weak (.feed .acc) v) ∨ ∃ V, b.op = .write .weak V := by
      rcases D with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · exfalso
        unfold Exec.In at hl
        rw [Exec.fp_unit h1, h] at hl
        obtain ⟨l', h3, h4⟩ := List.mem_map.1 hl
        simp only [rowsOf, List.mem_map, List.mem_range] at h3
        obtain ⟨v', -, rfl⟩ := h3
        rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h4
        simp only [Prod.mk.injEq, Option.some.injEq, Front.Loc.cell.injEq] at h4
        omega
      · exfalso
        unfold Exec.In at hl
        rw [Exec.fp_unit h1] at hl
        obtain ⟨l', h3, h4⟩ := List.mem_map.1 hl
        obtain ⟨o1, rfl⟩ := h l' h3
        rw [byte_sm (k := ⟨S, κ⟩)] at h4; simp [sm] at h4
      · exact .inl h
      · exact .inr h
    obtain ⟨w2, w3, s1, r, -, -, -, ⟨hr8, -⟩, hr4, -, -, R⟩ := U.mul_ranks B ht rfl h1 h2 (by rcases ho with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)
    obtain ⟨u0, V0, rfl⟩ := R0
    have e3 : (j - (W.who ⟨κ, t⟩).base - 128) / 24 = q := by omega
    have R : W.Rank (X.H.CompletedBy a) a ⟨κ, t⟩ (cellRound (j - (W.who ⟨κ, t⟩).base)) (2 * (s1 / 2)) := by unfold cellRound; rw [ite_eq_right (by omega), e3]; exact R
    have A := address_zero hi ⟨_, hl⟩ fun l hl => (by
      obtain ⟨l', rfl, _, -, ⟨-, _, -, rfl⟩ | ⟨-, _, -, _, -, rfl⟩ | ⟨-, _, -, rfl⟩⟩ := hits l hl
      all_goals exact ⟨_, rfl, nofun⟩ : ∃ l', (sid S).byte l' = l ∧ ∀ i o, l'.2 ≠ .heap i o)
    rcases ho with ⟨V, hV⟩ | ⟨V, hV⟩
    · exact ⟨by omega, _, i0, b, _, _, .read .weak (.feed .acc) V, ⟨R, h1, h2, fun {i1 z} h => (Run.own_one _ hr rfl h2 h).1, ⟨fun _ => 0, by rw [hV]; rfl⟩, by have F := CellForm.mulC (u := W.who ⟨κ, t⟩) (r0 := r0) (v := V) (n := j - (W.who ⟨κ, t⟩).base) (r := 2 * (s1 / 2)) (by omega) (by omega) w2 w3; rw [e3] at F; exact F, A⟩⟩
    · exact ⟨by omega, _, i0, b, _, _, .write .weak V, ⟨R, h1, h2, fun {i1 z} h => (Run.own_one _ hr rfl h2 h).1, ⟨fun _ => 0, by rw [hV]; rfl⟩, by have F := CellForm.mulD (u := W.who ⟨κ, t⟩) (r0 := r0) (V := V) (n := j - (W.who ⟨κ, t⟩).base) (r := 2 * (s1 / 2)) (by omega) (by omega) w2 w3; rw [e3] at F; exact F, A⟩⟩
  | @load w12 el h last more q i ht hp hw hi' hr0 hj =>
    subst hp hw
    obtain ⟨i0, b, h1, h2, ⟨V, hV⟩, s, hj', hq, -, R⟩ := U.load_rank B hm ht rfl hl
    obtain ⟨n, u0, q0, -, -, rfl⟩ := R0
    have h3 : 128 ≤ j - (W.who ⟨κ, t⟩).base ∧ (j - (W.who ⟨κ, t⟩).base - 128) / 24 = q % 2 := by cases more <;> simp at hi' hj <;> omega
    refine ⟨by omega, 2 * (s / 2) + 1, i0, b, _, _, .read .weak (.feed .tmem) V, ⟨by unfold cellRound; rw [ite_eq_right (by omega), h3.2]; exact R, h1, h2, fun {i1 z} h => (Run.own_one _ hr rfl h2 h).1, ⟨fun _ => 0, by rw [hV]; rfl⟩, .load h3.1 (by omega), address_zero hi ⟨_, hl⟩ fun l hl => ?_⟩⟩
    obtain ⟨l', rfl, h | ⟨-, _, -, rfl⟩⟩ := hits l hl
    exacts [⟨_, rfl, plain h⟩, ⟨_, rfl, nofun⟩]
end
end Ways
end Lachesis.MegaMhc
