import Kernels.MegaMoeEightGpus.Places2
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.SlicesW

/-! # What a turn adds to its tile's word

At line 776 the warp's elected lane adds to word `m` of the 640 at byte 37,632, where the turn's place is in block `m` of the ring: 1, or for the last row of a tile what is missing to 192 (`Arith.adds`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-- The word of tile `m`, as the launch names it, and as memory has it. -/
abbrev tileW (k : Job) (m : Nat) : List Loc := bytesOf k k.r (37632 + 4 * m) 4
abbrev tileFp (k : Job) (m : Nat) : List Loc := wordAt k.r (37632 + 4 * m) 4

/-- The row's block in the ring, among the ring's 640. -/
def seatTileT : Term := .binary (.sub 16) (.unary (.cvt 16 32 false) (.binary (.mulHi 32 false) placeT (.lit 22369622))) (.binary (.mulLo 16) (.binary (.shr 16 false) (.binary (.mulHi 16 false) (.unary (.cvt 16 32 false) (.binary (.mulHi 32 false) placeT (.lit 22369622))) (.lit 3277)) (.lit 5)) (.lit 640))
def seatRowT : Term := .binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912))
/-- The add: 1 where neither the expert nor the tile ends with the row, else what the tile lacks. -/
def seatAddT : Term := .ternary .selp (.lit 1) (.binary (.sub 32) (.lit 192) (.binary (.sub 32) placeT (.binary (.mulLo 32) (.binary (.mulHi 32 false) placeT (.lit 22369622)) (.lit 192))))
  (.binary (.and 1) (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 105889) (.lit 1)) (.var 106401)) (.binary (.setp .ne 32 false) (.binary (.add 32) seatRowT (.lit 1)) (.var 106912)))
theorem raw649 : raw 649 = some seatTileT := by decide +kernel
theorem raw775 : raw 775 = some seatAddT := by decide +kernel
theorem line776 : line 776 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 598 64 0) [.reg 600]) := by decide +kernel
theorem line776a : rd (bankAt 776) (.disp 598 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary (.cvt 32 16 false) (.var 5292)) (.lit 4))) (.lit 37632)) 64 0) := by decide +kernel
theorem line776b : rd (bankAt 776) (.reg 600) = some (.var 6300) := by decide +kernel
theorem line649 : headOf 649 = 595 ∧ headOf 776 = 760 ∧ domOk 649 [(650, 778)] = true := by decide +kernel

theorem seat_hi {p : Nat} (h : p < 122880) : p % 2 ^ 32 * (22369622 % 2 ^ 32) / 2 ^ 32 = p / 192 := by
  have h1 := (Arith.ring_values h).2.1
  rw [Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 22369622 < 2 ^ 32 by decide)]
  exact h1
theorem seat_low : ∀ q < 559, AluOp.apply (.sub 16) [AluOp.apply (.cvt 16 32 false) [q], AluOp.apply (.mulLo 16) [AluOp.apply (.shr 16 false) [AluOp.apply (.mulHi 16 false) [AluOp.apply (.cvt 16 32 false) [q], 3277], 5], 640]] = q := by decide +kernel
/-- The tile's number in lines 644–649. -/
theorem seat_tile {ρ : Valuation} {p : Nat} (hp : placeT.eval ρ = p) (h : p < 107328) : seatTileT.eval ρ = p / 192 := by
  have h1 : AluOp.apply (.mulHi 32 false) [p, 22369622] = p / 192 := by rw [op_hi]; exact seat_hi (by omega)
  simp only [seatTileT, Term.eval, hp]
  rw [h1]
  exact seat_low _ (by omega)
theorem seat_flag (a b : Prop) [Decidable a] [Decidable b] (x y : Nat) : AluOp.apply .selp [x, y, AluOp.apply (.and 1) [if a then 1 else 0, if b then 1 else 0]] = if a ∧ b then x else y := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, ite_true, ite_false, and_self, and_true, and_false, false_and, true_and] <;> rfl
/-- The amount in lines 774 and 775. -/
theorem seat_add {ρ : Valuation} {p m st en o x n r : Nat} (hp : placeT.eval ρ = p) (h1 : ρ 105889 = st + x) (h2 : ρ 106402 = st) (h3 : ρ 106401 = st + n) (h4 : ρ 5100 = x / r) (h5 : ρ 106912 = r) (h6 : p = 192 * m + x % r) (h7 : p < 107328) (h8 : x < n) (h9 : 0 < r) (h10 : r ≤ 192) (hn : n ≤ 98304) (hs : st ≤ 98304) (hr : r = Arith.per n) :
    seatAddT.eval ρ = Arith.adds n x := by
  have e2 := Nat.mod_lt x h9
  have e3 := Nat.div_add_mod' x r
  have row : seatRowT.eval ρ = x % r := by
    simp only [seatRowT, Term.eval, h1, h2, h4, h5]
    rw [op_sub _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, op_mul, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show x / r * r < 2 ^ 32 by omega), op_sub _ _ _ (Nat.div_mul_le_self x r), show x - x / r * r = x % r by omega]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [seatAddT, Term.eval, hp, row, h1, h3, h5, op_hi, op_mul, op_add, op_ne]
  rw [seat_flag, seat_hi (by omega),
    show p / 192 * 192 % 2 ^ 32 = 192 * m by omega, op_sub 32 p _ (by omega), show (p - 192 * m) % 2 ^ 32 = x % r by omega, op_sub 32 192 _ (by omega)]
  unfold Arith.adds
  rw [← hr]
  generalize x % r = z at *
  by_cases c1 : x + 1 = n <;> by_cases c2 : z + 1 = r
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
/-- The word's address. -/
theorem tile_adr {ρ : Valuation} {B m : Nat} (h1 : ρ 1036 = B) (h2 : ρ 5292 = m) (hm : m < 640) (hB : B + At.size ≤ 2 ^ 64) : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary (.cvt 32 16 false) (.var 5292)) (.lit 4))) (.lit 37632)) 64 0).eval ρ = B + (37632 + 4 * m) := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, h1, h2, op_add, op_wide32, op_cvt]
  have : B + 41000 < 2 ^ 64 := lt_of_lt_of_le (Nat.add_lt_add_left (by unfold At.size; decide) B) hB
  omega

namespace Nx
variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s')
include N
/-- A reduction of one word. -/
theorem red_rec {sem : Strength (Rd × Wr)} {sp : Win} {w v y : Nat} {o : AtomOp} {a x : Src Nat} {l : List Loc} (hl : line s.pc = (none, .red sem sp w 1 o a [x])) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : s.val e x = some y) (ho : o.arity = 1) : ∃ u, r = ⟨[[.acc ⟨l, .rmw sem (.atom o [y % 2 ^ (8 * w)] w) none u⟩]], []⟩ := by
  have step : ∀ told pick, (Instr.red sem sp w 1 o a [x]).step e s told pick = some (⟨[[.acc ⟨l, .rmw sem (.atom o [y % 2 ^ (8 * w)] w) none (told.own 0)⟩]], []⟩, s.adv) := fun told pick => by
    simp [Instr.step, ha, hx, Env.elems_one, hb, ho, bits]
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  exact ⟨told.own 0, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
end Nx

namespace World
/-- The tile's number and the amount, as line 776 has them. -/
theorem add_nums (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 776) :
    ∃ x < Nr (W.ρ t i 106400), W.ρ t i 106400 < 48 ∧ W.place t i = Arith.spot Nr (W.ρ t i 106400) x ∧ W.ρ t i 5292 = W.place t i / 192 ∧ W.ρ t i 6300 = Arith.adds (Nr (W.ρ t i 106400)) x := by
  have T := W.way t
  obtain ⟨x, a1, a2, a3, a4, a5⟩ := turn_place S hi hp (by omega)
  obtain ⟨⟨⟨-, b2, b3, b4⟩, -, -⟩, b5, -⟩ := seated S hi.le hp (.inl (by omega))
  obtain ⟨c1, c2⟩ := Arith.spot_is (N := Nr) a1
  have c3 := Arith.per_is (Nr (W.ρ t i 106400))
  have c4 := place_lt S hi hp ⟨by omega, by omega⟩
  refine ⟨x, a1, a2, a5, ?_, ?_⟩
  · -- line 649, in the turn
    obtain ⟨m, hm, hpm, hs⟩ := T.since_dom line649.2.2 hi.le (by rw [show (W.st t i).pc = 776 from hpc]; decide) (by rw [show (W.st t i).pc = 776 from hpc]; decide)
    have hpm : W.pc t m = 649 := hpm
    have hml : m < (W.runs t).length := by omega
    have q1 : W.ρ t i 5292 = W.ρ t (m + 1) 5292 := T.hold_ans (K := 649) (k := 0) (i := m + 1) (by decide) (by decide) hm hi.le fun q h3 h4 h5 => by
      have := hs q (by omega) h4.le; rw [h5] at this; exact absurd this (by decide)
    obtain ⟨y, d1, d2, d3, -, d5⟩ := turn_place S hml (hp.mono hm.le) (by omega)
    have h544 : W.ρ t i 105889 = W.ρ t m 105889 := held_own W 544 rfl (by decide) hm.le hi.le hs (by decide)
    rw [d3, a3] at h544
    obtain ⟨g1, g2⟩ := cum_one a1 d1 h544
    have hpl : W.place t m = W.place t i := by rw [d5, a5, ← g1, ← g2]
    have h1 := T.gave (i := m) hml (k := 0) (r := 498) (by rw [show (W.st t m).pc = 649 from hpm]; rfl) (by decide)
    rw [show (W.st t m).pc = 649 from hpm] at h1
    have h2 := raw_ok (T.nx hml) (t := seatTileT) (by rw [show (W.st t m).pc = 649 from hpm]; exact raw649)
    rw [show (W.st t m).pc = 649 from hpm, show (Instr.dsts (line 649).2)[0]? = some 498 from rfl, Option.bind_some, ← h1] at h2
    rw [q1, show (5292 : Nat) = ans 649 0 from rfl, h2, ← hpl]
    exact seat_tile (p := W.place t m) rfl (by rw [hpl]; exact c4)
  · have h1 := T.gave_raw (q := 775) hi.le hpc (by decide) (by rw [line649.2.1]; decide) (by decide) raw775 (by decide)
    rw [show (6300 : Nat) = ans 775 0 from rfl, h1]
    have hc := cum_succ Nr (W.ρ t i 106400)
    exact seat_add (m := Arith.off Nr (W.ρ t i 106400) + x / Arith.per (Nr (W.ρ t i 106400))) (st := cum Nr (W.ρ t i 106400)) (en := 0) (o := 0) rfl a3 b3 (b2.trans hc) a4 b5 (a5.trans rfl) c4 a1 (by omega) c3.2.1 (W.rows_le a2) (W.cum_le a2.le) rfl

/-- What line 776 records. -/
theorem add_rec (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 776) :
    ∃ x < Nr (W.ρ t i 106400), W.ρ t i 106400 < 48 ∧ W.place t i = Arith.spot Nr (W.ρ t i 106400) x ∧ ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨tileW k (W.place t i / 192), .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [Arith.adds (Nr (W.ρ t i 106400)) x] 4) none u⟩]], []⟩ := by
  obtain ⟨x, a1, a2, a3, a4, a5⟩ := add_nums S hi hp hpc
  have hq := place_lt S hi hp ⟨by omega, by omega⟩
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf_at hi.le hp (by omega) (by rw [hpc]; decide)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 598 64 0) (by rw [show (W.st t i).pc = 776 from hpc]; exact line776a)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 600) (by rw [show (W.st t i).pc = 776 from hpc]; exact line776b)
  rw [tile_adr hb a4 (by omega) (W.set.buf_low W.set.gpu).1] at v1
  rw [Term.eval, a5] at v2
  obtain ⟨u, h2⟩ := Nx.red_rec ((congrArg line hpc).trans line776) v1 (W.set.bytes_buf t (q := k.r) (o := 37632 + 4 * (W.place t i / 192)) (w := 4) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) v2 rfl
  rw [show Arith.adds (Nr (W.ρ t i 106400)) x % 2 ^ (8 * 4) = Arith.adds (Nr (W.ρ t i 106400)) x from Nat.mod_eq_of_lt (by unfold Arith.adds; split <;> omega)] at h2
  exact ⟨x, a1, a2, a3, u, h2⟩

/-- **What a turn's add is.** -/
theorem add_ev (S : Sums W) {t : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hpc : W.pc t i = 776) :
    j = 0 ∧ ∃ x < Nr (W.ρ t i 106400), W.ρ t i 106400 < 48 ∧ W.place t i = Arith.spot Nr (W.ρ t i 106400) x ∧ ∃ u, y = .acc ⟨tileW k (W.place t i / 192), .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [Arith.adds (Nr (W.ρ t i 106400)) x] 4) none u⟩ ∧ ∃ rc, (W.runs t)[i]? = some rc ∧ rc.own = [[y]] := by
  have hi := ev_len he
  obtain ⟨x, a1, a2, a3, u, hr⟩ := add_rec S hi (past_of he) hpc
  obtain ⟨rfl, rfl⟩ := rec_one he (List.getElem?_eq_getElem hi) (by rw [hr])
  exact ⟨rfl, x, a1, a2, a3, u, rfl, _, List.getElem?_eq_getElem hi, by rw [hr]⟩
end World
end Lachesis.MegaMoeEightGpus
