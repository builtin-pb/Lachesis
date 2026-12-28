import Kernels.MegaMhc.CellEnds

/-! # What a product reads of A

A product reads the cells of a slot of A in turn `m`; it has waited for the arrivals of that turn, so the store of the turn is there. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem store_all : (Tag.all.all fun t => match t with
    | .postK g _ _ _ => (List.range 4).all fun r => t.log.items.any fun it => (match it.place with | some (.tcSt m) => Nat.beq m (2 * (r % 2) + g) | _ => false) && Nat.blt (aIn g r) it.o && Nat.blt it.o (aWait g r)
    | _ => true) = true := by decide +kernel

variable {S : Launches} {X : Run S}
/-- The step at a place, in a thread that has gone past it. -/
theorem Ways.record_at (W : Ways X) {u : Threads S} {j : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hw : (W.who u).At (j + (W.who u).skip) x) {it : Item} (hit : it ∈ x.1.log.items) {p : Place} (hp : it.place = some p) (hi : W.base u j + it.o < (X.all u).length) (hh : X.Here u (W.base u j + it.o)) :
    ∃ r, (X.all u)[W.base u j + it.o]? = some r ∧ p.Rec (k := ⟨S, u.1⟩) u.2 (W.who u).w x.2.d (W.who u).base r := by
  have ho : it.on = none := by
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have hr := List.getElem?_eq_getElem hi
  have K := W.leg u hx (m := it.o) (by omega) (W.paid u _ hi.le hh)
  have A := (K.item it hit le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) ho
  refine ⟨_, hr, ?_⟩
  have n := W.nums hx hw
  rw [W.isW u]
  exact place_rec (X.setup u.1) n A (by unfold Item.place at hp; simpa [ho] using hp)

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X}

/-- The register that a lane stores in a cell. -/
theorem cell_back {n r0 : Nat} (hn : n < 128) (hr0 : r0 < 128 ∧ r0 % 32 < 16) : let i := 4 * (n % 32 / 8) + 2 * (r0 % 32 / 8) + n % 2; let l := 4 * (r0 % 32 % 8) + n % 32 % 8 / 2
    32 * ((4 + 4 * (n / 32 % 2) + r0 / 32) % 4) + (l / 4 + 8 * (i % 4 / 2)) = r0 ∧ 32 * (n / 32) + (8 * (i / 4) + 2 * (l % 4) + i % 2) = n := by
  intro i l
  have a1 : l / 4 = r0 % 32 % 8 := by omega
  have a2 : l % 4 = n % 32 % 8 / 2 := by omega
  have a3 : i % 4 / 2 = r0 % 32 / 8 := by omega
  have a4 : i / 4 = n % 32 / 8 := by omega
  have a5 : i % 2 = n % 2 := by omega
  rw [a1, a2, a3, a4, a5]
  clear a1 a2 a3 a4 a5
  exact ⟨by omega, by omega⟩

/-- **The store of turn `m` of a cell of A is there** for who waits for the turn. -/
theorem stored_cell (B : W.Begun) {Q : X.E → Prop} {e : X.E} {u : Threads S} {n r0 s k h : Nat} (hn : n < 128) (hr0 : r0 < 128 ∧ r0 % 32 < 16) (hs : s < (W.who u).splits) (hk : k < 4) (hh : h < 2) (R : W.Rank Q e u (aC (n / 32)) (2 * (8 * s + 2 * k + h) + 1)) :
    ∃ (v : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (w : X.E), v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ W.Use w v j x it (.tcSt (n / 32)) true ∧ (∃ g el q, x.1 = .postK g el q k ∧ aIn g (2 * h + n / 64) < it.o ∧ it.o < aWait g (2 * h + n / 64)) ∧
      j + (W.who v).skip = 7 + (6 * s + 1 + k) ∧ X.H.In w (cl ⟨S, u.1⟩ u.2.1 r0 ((W.who v).base + n)) := by
  let w0 := 4 + 4 * (n / 32 % 2) + r0 / 32
  let l0 := 4 * (r0 % 32 % 8) + n % 32 % 8 / 2
  have hN := (X.setup u.1).nthreads
  let v : Threads S := ⟨u.1, u.2.1, ⟨32 * w0 + l0, by rw [hN]; omega⟩⟩
  have hw : (W.who v).w = w0 := (W.isW v).trans (by change (32 * w0 + l0) / 32 = w0; omega)
  have hsp := splits_eq (W := W) (u := v) (v := u) rfl rfl
  have hsk := W.skip_le v
  have ht : 6 * s + 1 + k < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have hj : 7 + (6 * s + 1 + k) - (W.who v).skip + (W.who v).skip = 7 + (6 * s + 1 + k) := by omega
  generalize 7 + (6 * s + 1 + k) - (W.who v).skip = j at hj
  have hx : W.tag v j = some ((W.who v).turn (6 * s + 1 + k)) := by change (W.who v).sched _ = _; rw [hj, Who.sched_turn ht]
  have hA := (W.who v).at_of (by omega) hx
  generalize hy : (W.who v).turn (6 * s + 1 + k) = x at hx hA
  obtain ⟨el, q, hx1⟩ : ∃ el q, x.1 = .postK (w0 / 4 - 1) el q k := by
    rw [← hy]; unfold Who.turn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hw, show (6 * s + 1 + k) % 6 - 1 = k by omega]
    exact ⟨_, _, rfl⟩
  -- the arrival of the turn is the lane's own, past its store
  let Past : Prop := ∃ (s' : X.E) (i' k' : Nat) (z : Ev Loc), X.H.ev s' = .own v (v, i') k' z ∧ W.base v j + aOut (w0 / 4 - 1) (2 * h + n / 64) ≤ i'
  have L : X.Lasts fun _ => Past := fun _ _ h _ => h
  have F : X.Flow (fun _ => Past) v (W.base v j + aOut (w0 / 4 - 1) (2 * h + n / 64)) := fun s' i' k' z hs' hle _ => ⟨s', i', k', z, hs', hle⟩
  have E := (ep_postK (w := (W.who v).w) (el := (W.who v).el) (h := (W.who v).half) (l := decide (6 * s + 1 + k + 1 = (W.who v).turns)) (c := (6 * s + 1 + k) % 24) (by omega) (by omega) (by omega) (by omega)).2.2 (2 * h + n / 64) (by omega) |>.2
  obtain ⟨g1, -, g3, g4⟩ := W.epoch hx hj ht (by omega) E
  simp only [Bool.cond_false] at g4
  dsimp only at g1 g3
  rw [hw] at g1 g3 g4
  have hc : ∀ z < 4, commits.contains (aF z) = false := by decide
  have G := (F.reaches B L g1 (hc _ (by omega)) (hw.symm ▸ g3 rfl)).into (u' := u) rfl rfl
  obtain ⟨s', i', k', z', hs', hle⟩ : Past := R.gets L (by omega) (by
    unfold Stage
    simp only [aC, List.length_cons, List.length_nil, Nat.zero_add]
    rw [show (2 * (8 * s + 2 * k + h) + 1) % 2 = 1 by omega]
    rw [g4] at G
    rw [show (w0 / 4 - 1) + 2 * ((2 * h + n / 64) % 2) = n / 32 by omega] at G
    exact G.mono (by omega))
  obtain ⟨r1, -, hr1, -⟩ := Run.own_pos hs'
  have hlen := (List.getElem?_eq_some_iff.1 hr1).1
  have hok := W.tag_ok v hx
  have T := List.all_eq_true.1 store_all _ (Tag.mem_all _ hok)
  rw [hx1] at T
  obtain ⟨it, hit, hT⟩ := List.any_eq_true.1 (List.all_eq_true.1 T (2 * h + n / 64) (List.mem_range.2 (by omega)))
  rw [← hx1] at hit
  simp only [Bool.and_eq_true, Nat.blt_eq] at hT
  obtain ⟨⟨hp, o1⟩, o2⟩ := hT
  have hp : it.place = some (.tcSt (n / 32)) := by
    revert hp
    split
    · next m hm => intro h1; rw [hm, Nat.eq_of_beq_eq_true h1]; congr 2; omega
    · nofun
  have ho : aWait (w0 / 4 - 1) (2 * h + n / 64) < aOut (w0 / 4 - 1) (2 * h + n / 64) := by
    have a1 : w0 / 4 - 1 < 2 := by omega
    have a2 : 2 * h + n / 64 < 4 := by omega
    generalize w0 / 4 - 1 = g at a1; generalize 2 * h + n / 64 = r at a2
    revert g; revert r; decide
  have hh : X.Here v i' := Run.here hs'
  obtain ⟨r, hr, ys, r0', hy1, -, rfl⟩ := W.record_at hx hA hit hp (by omega) (hh.mono (by omega))
  obtain ⟨i0, hi0⟩ := hh (W.base v j + it.o) (by omega) 0 0 (.issue .tcSt) (by simp [ownAt, hr])
  let i := 4 * (n % 32 / 8) + 2 * (r0 % 32 / 8) + n % 2
  have hi : i < ys.length := by omega
  obtain ⟨w, i1, b, e1, e2, name', e3⟩ := X.units hi0 hr (u := 0) (j' := i) (b0 := ⟨[cellOf ⟨S, v.1⟩ v.2 (32 * ((W.who v).w % 4)) ((W.who v).base + 32 * (n / 32)) i], .write .weak (ys[i] % 2 ^ 32)⟩) (x := .issue .tcSt) (by
    simp [List.getElem?_zipIdx, hi]) (by simp [ownAt, hr])
  injection e3 with e3 e4
  have hin : X.H.In w (cl ⟨S, u.1⟩ u.2.1 r0 ((W.who v).base + n)) := by
    unfold Exec.In
    rw [Exec.fp_unit e1, e3]
    refine List.mem_map.2 ⟨_, List.mem_singleton_self _, ?_⟩
    rw [Launches.byte_own (by rintro _ _ ⟨⟩)]
    have hl : v.2.2.val % 32 = l0 := by change (32 * w0 + l0) % 32 = l0; omega
    unfold cellOf
    rw [hl, hw]
    have r1 : 32 * (w0 % 4) + (l0 / 4 + 8 * (i % 4 / 2)) = r0 := (cell_back hn hr0).1
    have r2 : (W.who v).base + 32 * (n / 32) + (8 * (i / 4) + 2 * (l0 % 4) + i % 2) = (W.who v).base + n := (Nat.add_assoc ..).trans (congrArg _ (cell_back hn hr0).2)
    rw [r1, r2]
  have hwr : X.H.Writes w := by
    obtain ⟨fp, op⟩ := b
    cases op <;> simp_all [Exec.Writes, Exec.acc?, Op.writes, Op.mapR]
  exact ⟨v, j, x, it, w, rfl, rfl, ⟨hx, hA, hit, hp, .inr ⟨_, _, _, e1, e2⟩, by simp [hwr]⟩, ⟨_, el, q, hx1, o1, o2⟩, hj, hin⟩

/-- Turns of one phase of A do not overlap. -/
theorem turn_apart {g r r' o o' : Nat} (hg : g < 2) (hr : r < 4) (hr' : r' < 4) (h : aIn g r < o ∧ o < aWait g r) (h' : aIn g r' < o' ∧ o' < aWait g r') (hle : o ≤ o') : r ≤ r' := by
  by_contra hlt
  have key : ∀ g < 2, ∀ r < 4, ∀ r' < r, aWait g r' ≤ aIn g r + 1 := by decide
  have := key g hg r hr r' (by omega)
  omega

/-- An event is of one step. -/
theorem Use.same {a : X.E} {u u' : Threads S} {j j' : Nat} {x x' : Tag × Spot} {it it' : Item} {p p' : Place} {wr wr' : Bool} (U : W.Use a u j x it p wr) (U' : W.Use a u' j' x' it' p' wr') : u = u' ∧ j = j' ∧ x = x' ∧ it.o = it'.o := by
  obtain rfl := Option.some.inj (U.thread.symm.trans U'.thread)
  have h : W.base u j + it.o = W.base u j' + it'.o := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, h, h0⟩ <;> rcases U'.step with ⟨k', z', h'⟩ | ⟨i', _, z', h', h0'⟩ <;> rw [h] at h'
    · injection h' with _ h'; exact congrArg Prod.snd h'
    · cases h'
    · cases h'
    · injection h' with h'; subst h'; rw [h0] at h0'; injection h0' with _ h'; exact congrArg Prod.snd h'
  obtain ⟨rfl, h2⟩ := W.leg_one u U.tag U'.tag (Tag.item_lt (W.tag_ok u U.tag) U.item) (Tag.item_lt (W.tag_ok u U'.tag) U'.item) h
  exact ⟨rfl, rfl, Option.some.inj (U.tag.symm.trans U'.tag), h2⟩

/-- **A write of a cell of A** is the allocation's, the free's or a lane's store, at its split, hidden block and turn. -/
theorem write_of_A (B : W.Begun) {a : X.E} {κ : Fin S.launches.length} {c n r0 : Nat} {t0 : Thread ⟨S, κ⟩} (hc0 : t0.1.val = c) (hn : n < 128) (ia : ¬X.H.IsInit a) (wa : X.H.Writes a) (la : X.H.In a (cl ⟨S, κ⟩ c r0 ((W.who ⟨κ, t0⟩).base + n))) :
    Bare X a ∧ ∃ (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), t.1.val = c ∧ W.Use a ⟨κ, t⟩ j x it p wr ∧ CellUse (W.who ⟨κ, t⟩) x.1 p wr r0 ((W.who ⟨κ, t0⟩).base + n) ∧
      ((p = .alloc ∧ x.1.isFirst = true) ∨ (p = .dealloc ∧ x.1 = .out3) ∨ p = .tcSt (n / 32) ∧ wr = true ∧ ∃ g el q k s r i0 b o b0, x.1 = .postK g el q k ∧ g < 2 ∧ k < 4 ∧ j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ r < 4 ∧ r % 2 = n / 64 ∧ (aIn g r < it.o ∧ it.o < aWait g r) ∧
        W.Celled n r0 a ⟨κ, t⟩ (2 * (8 * s + 2 * k + r / 2)) i0 b (W.base ⟨κ, t⟩ j + it.o) o b0) := by
  obtain ⟨t, j, x, it, p, wr, hc, U, D, hits⟩ := W.cells_all ia (.inr wa) la
  have hB := W.bases κ t0 t (Fin.ext (hc0.trans hc.symm))
  refine ⟨U.bared B ia (.inr wa) la hc D hits, t, j, x, it, p, wr, hc, U, D, ?_⟩
  have hwr := U.writes.2 wa
  cases D with
  | alloc ht hp => exact .inl ⟨hp, by rw [ht]; rfl⟩
  | free ht hp => exact .inr (.inl ⟨hp, ht⟩)
  | mulA _ _ _ hw => rw [hw] at hwr; cases hwr
  | load _ _ hw => rw [hw] at hwr; cases hwr
  | mulD _ _ _ _ _ _ hj => omega
  | @store g q k c' i el ht hc' hp hw hi' hr0 hj =>
    subst hp hw
    have hL := (W.fits ⟨κ, t⟩).l
    have hW := U.who; unfold Who.At at hW; rw [ht] at hW
    obtain ⟨w1, w2, w3, -, w5, -⟩ := hW
    subst hc
    obtain ⟨-, s, r, i0, b, o, b0, g1, g2, g3, g4, C⟩ := U.store_celled B (.inr wa) ia ht hc' hi' hr0 hj la hits
    rw [hB, Nat.add_sub_cancel_left] at C
    have e : n / 32 = 2 * c' + g := by omega
    exact .inr (.inr ⟨by rw [e], rfl, g, el, q, k, s, r, i0, b, o, b0, ht, by omega, by omega, g1, g2, by omega, g4, C⟩)

/-- **The store that a product is to read is before it**: that of its split `s`, hidden block `k` and half `r / 4`. -/
theorem product_ready (B : W.Begun) {e : X.E} {κ : Fin S.launches.length} {t : Thread ⟨S, κ⟩} {je q k xo o n0 n r0 : Nat} {acc : Bool} {xe : Tag × Spot} {ie : Item} (hn : n < 128)
    (U : W.Use e ⟨κ, t⟩ je xe ie (.mma q n0 o xo acc) false) (hte : xe.1 = .mulK true q k) (D : CellUse (W.who ⟨κ, t⟩) xe.1 (.mma q n0 o xo acc) false r0 ((W.who ⟨κ, t⟩).base + n)) (re : X.H.Reads e) (le : X.H.In e (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n))) (be : Bare X e) :
    ∃ s r, je + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ k < 4 ∧ (r < 8 ∧ mIn r < ie.o ∧ ie.o < mOut r) ∧ W.Rank (X.H.CompletedBy e) e ⟨κ, t⟩ (aC (n / 32)) (2 * (8 * s + 2 * k + r / 4) + 1) ∧
      ∃ (v : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (a : X.E) (g : Nat) (el : Bool) (q' rr : Nat) (i1 : X.E) (b1 : Access Loc X.E .unit) (oo : AsyncOp) (b2 : Op Nat .unit), v.1.val = t.1.val ∧ W.Use a ⟨κ, v⟩ j x it (.tcSt (n / 32)) true ∧ j + (W.who ⟨κ, v⟩).skip = 7 + (6 * s + 1 + k) ∧ x.1 = .postK g el q' k ∧ g < 2 ∧ rr = 2 * (r / 4) + n / 64 ∧ (aIn g rr < it.o ∧ it.o < aWait g rr) ∧
        W.Celled n r0 a ⟨κ, v⟩ (2 * (8 * s + 2 * k + rr / 2)) i1 b1 (W.base ⟨κ, v⟩ j + it.o) oo b2 ∧ X.H.Writes a ∧ ¬X.H.IsInit a ∧ X.H.In a (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)) ∧ Bare X a ∧ a ≠ e ∧ X.H.Cause a e := by
  have ie' : ¬X.H.IsInit e := re.not_init
  have me : X.H.IsMemOp e := .inl re
  obtain ⟨i0, b, e1, e2, D'⟩ := U.unit rfl me le (np_cl X rfl)
  have hb : b.op.obj = false := by rcases D' with ⟨-, _, h⟩ | ⟨-, _, h⟩ | ⟨-, -, _, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl
  obtain ⟨-, -, s, r, hj, hs, hk, ⟨hr, hmo⟩, hr4, -, R, -⟩ := U.mul_ranks B hte rfl e1 e2 hb
  have hr0 : n / 32 = n0 / 4 ∧ r0 < 128 ∧ r0 % 32 < 16 := by
    cases D with
    | mulA _ _ hp _ hv hz hr hj => cases hp; subst hr; unfold rowAt; omega
    | mulD _ _ _ _ _ _ hj => omega
    | alloc _ hp | free _ hp | store _ _ hp | load _ hp => cases hp
  obtain ⟨hn0, hr0⟩ := hr0
  rw [← hn0] at R
  obtain ⟨⟨κ', v⟩, j, x, it, a, v1, v2, Ua, ⟨g, el, q', hx, o1, o2⟩, hja, la⟩ := stored_cell B hn hr0 hs hk (show r / 4 < 2 by omega) R
  cases v1
  have wa : X.H.Writes a := Ua.writes.1 rfl
  have ia : ¬X.H.IsInit a := by rintro ⟨_, _, h⟩; have := Ua.thread; simp [Exec.thOf, h] at this
  rw [← W.bases κ t v (Fin.ext v2.symm)] at la
  have hae : a ≠ e := by rintro rfl; exact absurd (U.writes.2 wa) nofun
  obtain ⟨ba, t1, j1, x1, it1, p1, wr1, c1, U1, -, K1⟩ := write_of_A (t0 := t) B rfl hn ia wa la
  obtain ⟨h1, rfl, rfl, h2⟩ := Ua.same U1
  cases h1
  rcases K1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, rfl, g1, el1, q1, k1, s1, rr, i1, b1, oo, b2, hx1, hg1, hk1, hj1, hr1, hr2, hio, C⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; cases h
  rw [hx] at hx1; cases hx1
  obtain rfl : s = s1 := by omega
  have err : rr = 2 * (r / 4) + n / 64 := Nat.le_antisymm (turn_apart hg1 hr1 (by omega) hio ⟨o1, o2⟩ h2.symm.le) (turn_apart hg1 (by omega) hr1 ⟨o1, o2⟩ hio h2.le)
  have late : X.H.Cause a e := by
    refine ba.cause be la le hae ?_
    have R1 := C.rank; unfold cellRound at R1; rw [ite_eq_left hn] at R1
    obtain ⟨f, hf, h5⟩ := R1.across R rfl v2 (by omega) (by omega)
    exact h5.elim (fun h => h ▸ hf.reach) hf.reach.path
  exact ⟨s, r, hj, hk, ⟨hr, hmo⟩, R, v, j, x, it1, a, g, el, q', rr, i1, b1, oo, b2, v2, U1, hja, hx, hg1, err, hio, C, wa, ia, la, ba, hae, late⟩

/-- **Which store a product reads.** In split `s`, hidden block `k` and half `h`, it reads each cell of its slot of A from the store of that slot in the same split, hidden block and half (which its place `r` in the leg tells), by the lane whose cell it is. -/
theorem product_source (B : W.Begun) {e w : X.E} {κ : Fin S.launches.length} {t : Thread ⟨S, κ⟩} {je q k xo o n0 n r0 : Nat} {acc : Bool} {xe : Tag × Spot} {ie : Item} (hn : n < 128)
    (U : W.Use e ⟨κ, t⟩ je xe ie (.mma q n0 o xo acc) false) (hte : xe.1 = .mulK true q k) (D : CellUse (W.who ⟨κ, t⟩) xe.1 (.mma q n0 o xo acc) false r0 ((W.who ⟨κ, t⟩).base + n)) (hrf : X.H.rf w (cl ⟨S, κ⟩ t.1 r0 ((W.who ⟨κ, t⟩).base + n)) e) (be : Bare X e) :
    ∃ s r, je + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k) ∧ (r < 8 ∧ mIn r < ie.o ∧ ie.o < mOut r) ∧ ∃ (v : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item), v.1 = t.1 ∧ W.Use w ⟨κ, v⟩ j x it (.tcSt (n / 32)) true ∧ j + (W.who ⟨κ, v⟩).skip = 7 + (6 * s + 1 + k) ∧
      ∃ g el q', x.1 = .postK g el q' k ∧ aIn g (2 * (r / 4) + n / 64) < it.o ∧ it.o < aWait g (2 * (r / 4) + n / 64) := by
  obtain ⟨ww, re, lw, le⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have me : X.H.IsMemOp e := .inl re
  obtain ⟨s, r, hj, hk, ⟨hr, hmo⟩, R, v, j, x, it1, a, g, el, q', rr, i1, b1, oo, b2, v2, U1, hja, hx, hg1, err, hio, C, wa, ia, la, ba, hae, late⟩ := product_ready B hn U hte D re le be
  have hr1 : rr < 4 := by omega
  refine ⟨s, r, hj, ⟨hr, hmo⟩, ?_⟩
  by_cases hwa : w = a
  · subst hwa; exact ⟨v, j, x, it1, Fin.ext v2, U1, hja, g, el, q', hx, err ▸ hio.1, err ▸ hio.2⟩
  have hco := X.ha.co_of_cause_rf hrf wa la (Ne.symm hwa) hae late
  have iw : ¬X.H.IsInit w := fun i => X.ha.co_cycle hco (X.ha.wf.co_init _ _ i wa ⟨_, lw, la⟩ hwa)
  have hwe : w ≠ e := by rintro rfl; exact absurd (U.writes.2 ww) nofun
  obtain ⟨bw, t2, j2, x2, it2, p2, wr2, c2, U2, D2, K2⟩ := write_of_A (t0 := t) B rfl hn iw ww lw
  rcases K2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, g3, el3, q3, k3, s3, r3, i3, b3, o3, b4, hx3, hg3, hk3, hj3, hr3, hr4', hio3, C3⟩
  · exact (X.ha.co_cycle hco (X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (bw.cause ba lw la hwa (granted_before U2 h (.inr ww) lw U1 rfl (.inr wa) la rfl rfl (c2.trans v2.symm))))).elim
  · exact (X.ha.not_cause_rf hrf (be.cause bw le lw (Ne.symm hwe) (freed_after B U2 h (.inr ww) lw U D rfl me le rfl rfl c2.symm))).elim
  · have R3 := C3.rank; unfold cellRound at R3; rw [ite_eq_left hn] at R3
    have low : 8 * s3 + 2 * k3 + r3 / 2 ≤ 8 * s + 2 * k + r / 4 := by
      by_contra h
      obtain ⟨f, hf, h5⟩ := R.across R3 rfl c2.symm (by omega) (by omega)
      exact X.ha.not_cause_rf hrf (be.cause bw le lw (Ne.symm hwe) (h5.elim (fun h => h ▸ hf.reach) hf.reach.path))
    obtain ⟨h5, -, h6, -⟩ := C.line C3 la lw rfl (v2.trans c2.symm) (Ne.symm hwa) wa (by omega)
    cases h5
    have hpos : W.base ⟨κ, v⟩ j + it1.o ≤ W.base ⟨κ, v⟩ j2 + it2.o := by
      by_contra h
      exact X.ha.co_cycle hco (X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (h6 (by omega)))
    have hjj : j ≤ j2 := by
      by_contra h
      have := W.base_lt ⟨κ, v⟩ U2.tag (show j2 < j by omega)
      have := Tag.item_lt (W.tag_ok ⟨κ, v⟩ U2.tag) U2.item
      omega
    obtain rfl : j = j2 := by omega
    obtain rfl := Option.some.inj (U1.tag.symm.trans U2.tag)
    rw [hx] at hx3; cases hx3
    have := turn_apart hg1 hr1 hr3 hio hio3 (by omega)
    obtain rfl : r3 = 2 * (r / 4) + n / 64 := by omega
    exact ⟨v, j, x, it2, Fin.ext v2, U2, hja, g, el, q', hx, hio3.1, hio3.2⟩

/-- What a store leaves is a number. -/
theorem Celled.num {a : X.E} {n r0 r pos : Nat} {u : Threads S} {i0 : X.E} {b : Access Loc X.E .unit} {o : AsyncOp} {b0 : Op Nat .unit} (C : W.Celled n r0 a u r i0 b pos o b0) (wa : X.H.Writes a) : ∃ m, X.H.wv a = .num m := by
  obtain ⟨-, h1, -, -, ⟨f, h2⟩, h3, -⟩ := C
  obtain ⟨fp, op⟩ := b
  cases h3 <;> cases op <;> simp_all [Exec.wv, Exec.acc?, Exec.Writes, Op.writes, Op.mapR]

/-- **A product reads numbers of A**, whatever else is written there. -/
theorem product_fed (B : W.Begun) {e w : X.E} {κ : Fin S.launches.length} {c n r0 : Nat} {t0 : Thread ⟨S, κ⟩} (hc0 : t0.1.val = c) (hn : n < 128) (re : X.H.Reads e) (oe : X.H.obj e = false) (le : X.H.In e (cl ⟨S, κ⟩ c r0 ((W.who ⟨κ, t0⟩).base + n))) (ww : X.H.Writes w) (lw : X.H.In w (cl ⟨S, κ⟩ c r0 ((W.who ⟨κ, t0⟩).base + n))) :
    (∃ m, X.H.wv w = .num m) ∨ X.H.Cause e w ∨ ∃ x, X.H.Writes x ∧ X.H.In x (cl ⟨S, κ⟩ c r0 ((W.who ⟨κ, t0⟩).base + n)) ∧ X.H.co w x ∧ x ≠ e ∧ X.H.Cause x e := by
  have ie := re.not_init
  obtain ⟨t, je, xe, it, p, wr, hc, U, D, hits⟩ := W.cells_all ie (.inl re) le
  have be := U.bared B ie (.inl re) le hc D hits
  have hB := W.bases κ t0 t (Fin.ext (hc0.trans hc.symm))
  have D0 := D
  have hold : p = .alloc ∨ p = .dealloc → False := fun hp => by
    obtain ⟨-, k, ⟨fp, op⟩, h, ⟨_, _, _, ho, h2⟩, -⟩ := U.held rfl hp (.inl re) le
    dsimp only at ho; subst ho
    rcases h2 with ⟨_, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj] at oe
  cases D with
  | alloc ht hp => exact (hold (.inl hp)).elim
  | free ht hp => exact (hold (.inr hp)).elim
  | store _ _ hp hw =>
    subst hp hw
    exfalso
    obtain ⟨i0, b, e1, -, V, hV⟩ := U.unit rfl (.inl re) le (np_cl X rfl)
    simp [Exec.Reads, Exec.acc?, e1, hV, Op.reads] at re
  | load _ _ _ _ _ hj => omega
  | mulD _ _ _ _ _ _ hj => omega
  | mulA ht hk hp hw hv hz hr hj =>
    subst hp hw hc
    rw [hB] at D0 le lw ⊢
    obtain ⟨s, r, -, -, -, -, v, j, x, it1, a, g, el, q', rr, i1, b1, oo, b2, v2, U1, -, -, -, -, -, C, wa, ia, la, ba, hae, late⟩ := product_ready B hn U ht D0 re le be
    by_cases hwa : w = a
    · subst hwa; exact .inl (C.num wa)
    by_cases iw : X.H.IsInit w
    · exact .inr (.inr ⟨a, wa, la, X.ha.wf.co_init _ _ iw wa ⟨_, lw, la⟩ hwa, hae, late⟩)
    have hwe : w ≠ e := by rintro rfl; exact absurd (U.writes.2 ww) nofun
    obtain ⟨bw, t2, j2, x2, it2, p2, wr2, c2, U2, D2, K2⟩ := write_of_A (t0 := t) B rfl hn iw ww lw
    rcases K2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, g3, el3, q3, k3, s3, r3, i3, b3, o3, b4, -, -, -, -, -, -, -, C3⟩
    · exact .inr (.inr ⟨a, wa, la, X.ha.co_of_cause ww wa ⟨_, lw, la⟩ hwa (bw.cause ba lw la hwa (granted_before U2 h (.inr ww) lw U1 rfl (.inr wa) la rfl rfl (c2.trans v2.symm))), hae, late⟩)
    · exact .inr (.inl (be.cause bw le lw (Ne.symm hwe) (freed_after B U2 h (.inr ww) lw U D0 rfl (.inl re) le rfl rfl c2.symm)))
    · exact .inl (C3.num ww)
theorem fed_A (B : W.Begun) (κ : Fin S.launches.length) (t0 : Thread ⟨S, κ⟩) {n : Nat} (hn : n < 128) (r0 : Nat) : X.H.FedAt (cl ⟨S, κ⟩ t0.1 r0 ((W.who ⟨κ, t0⟩).base + n)) :=
  fun re _ oe le ww lw => product_fed B rfl hn re oe le ww lw
end Ways
end Lachesis.MegaMhc
