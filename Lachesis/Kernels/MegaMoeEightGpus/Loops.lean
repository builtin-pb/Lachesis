import Kernels.MegaMoeEightGpus.SValid
import Kernels.MegaMoeEightGpus.Say

/-! # Where the clearing loops write: the shared expert's counts, and the tiles' words -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem tid_lt (W : World k C) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 1 < 512 := by
  obtain ⟨-, -, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 < _; rw [W.set.initial t]; exact W.set.tid t

/-- The lanes that clear the counts, 128 apart. -/
theorem loop821 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 821) : W.ρ t i 109729 < 1080 ∧ W.ρ t i 109728 = C.buffer k.r k.r + 21009152 + 4 * W.ρ t i 109729 := by
  have T := W.way t
  have hB := (buf_room W W.set.gpu).2.1
  have hsz : At.size = 3699186432 := rfl
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 109729 < 1080 ∧ W.ρ t i 109728 = C.buffer k.r k.r + 21009152 + 4 * W.ρ t i 109729) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpr : W.pc t j = 820 ∨ W.pc t j = 826 := by
    have h : predT 821 = [820, 826] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have hpj := hp.mono (Nat.le_succ j)
  rcases hpr with h | h
  · have e1 := T.enters' hj h hq (edge_eq% 820 821) (v := 109728) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 820 821) (v := 109729) (by find)
    have h1 := tid_lt W hj.le
    have hb := buf_at hj.le hpj (by rw [h]; decide) (by rw [h]; decide)
    simp only [Term.eval, op_mov, op_add, op_wide32, bump_far (p := 820) (v := 1) (.inl (by decide)), bump_far (p := 820) (v := 1036) (.inl (by decide)), hb] at e1 e2
    rw [e2]; exact ⟨by omega, by rw [e1]; omega⟩
  · have e1 := T.enters' hj h hq (edge_eq% 826 821) (v := 109728) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 826 821) (v := 109729) (by find)
    obtain ⟨m2, st⟩ := at_head W (q := 821) hj.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨r1, r2⟩ := ih (j - 5) (Nat.sub_le ..) m2 (hpj.mono (Nat.sub_le ..))
    rw [show j - 5 = j - (826 - 821) by omega, ← st 109728 (by decide), ← st 109729 (by decide)] at r2
    rw [show j - 5 = j - (826 - 821) by omega, ← st 109729 (by decide)] at r1
    have hc := (took_br hj h (r := 621) (q := 821) (c := .binary (.setp .lt 32 false) (.var 109729) (.lit 952)) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_lt] at hc
    have hc := ite10 hc
    simp only [Term.eval, op_mov, op_add, bump_far (p := 826) (v := 109728) (.inr (by decide)), bump_far (p := 826) (v := 109729) (.inr (by decide))] at e1 e2
    rw [e1, e2, r2]
    generalize W.ρ t j 109729 = x at *
    generalize C.buffer k.r k.r = B at *
    exact ⟨by omega, by omega⟩

/-- **The shared expert's counts are cleared where they are.** -/
theorem World.slices_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 821) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : x.2 = 4 ∧ ∃ b < 1080, (W.st t i).val (env k t) x.1 = some (C.buffer k.r k.r + 21009152 + 4 * b) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 821).2).all fun x => Nat.beq x.2 4 && (rd (bankAt 821) x.1).any fun t => sameT (strip t) (.disp (.var 109728) 64 0)) = true) x (hpc ▸ hx)
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨h3, h4⟩ := loop821 hi.le hp hpc
  have h64 := (buf_room W W.set.gpu).2.1
  have hsz : At.size = 3699186432 := rfl
  refine ⟨hn, _, h3, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) x.1 = some tm from (congrArg (fun p => rd (bankAt p) x.1) hpc).trans h1), ← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval]
  rw [← h4, Nat.add_zero, Nat.mod_eq_of_lt (by rw [h4]; omega)]

/-- The clearing of tiles' words 128 apart: the two counters of a round. -/
theorem loop889 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = 889) : W.ρ t i 111009 % 2 ^ 32 = (W.ρ t i 6884 + W.ρ t i 111008) % 2 ^ 32 := by
  have T := W.way t
  refine head_inv W (R := fun i => W.ρ t i 111009 % 2 ^ 32 = (W.ρ t i 6884 + W.ρ t i 111008) % 2 ^ 32) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih => ?_) hi hpc
  have hpr : W.pc t j = 888 ∨ W.pc t j = 904 := by
    have h : predT 889 = [888, 904] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h
  · have k1 := keep_ans W hj (v := 6884) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 888 889) (v := 111008) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 888 889) (v := 111009) (by find)
    simp only [Term.eval, op_mov, op_add, bump_far (p := 888) (v := 6884) (.inl (by decide)), bump_far (p := 888) (v := 1) (.inl (by decide))] at e0 e1
    rw [e0, e1, k1]; omega
  · have k1 := keep_ans W hj (v := 6884) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 904 889) (v := 111008) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 904 889) (v := 111009) (by find)
    obtain ⟨m2, st⟩ := at_head W (q := 889) hj.le h (by decide) (by decide +kernel) (by decide)
    have r := ih (j - (904 - 889)) (Nat.sub_le ..) m2
    rw [← st 111008 (by decide), ← st 111009 (by decide), ← st 6884 (by decide)] at r
    simp only [Term.eval, op_mov, op_add, bump_far (p := 904) (v := 111008) (.inr (by decide)), bump_far (p := 904) (v := 111009) (.inr (by decide))] at e0 e1
    rw [e0, e1, k1]; omega

/-- How the numbers of the round that clears four tiles at once belong together. -/
def At915 (ρ : Valuation) : Prop := ρ 111521 < 2 ^ 32 ∧ (ρ 111522 + 256) % 2 ^ 32 = (ρ 6884 + 128 + ρ 111520) % 2 ^ 32 ∧ (ρ 111523 + 256) % 2 ^ 32 = (ρ 6884 + 256 + ρ 111520) % 2 ^ 32 ∧ (ρ 111524 + 256) % 2 ^ 32 = (ρ 6884 + 384 + ρ 111520) % 2 ^ 32
theorem loop915 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = 915) : At915 (W.ρ t i) := by
  have T := W.way t
  refine head_inv W (R := fun i => At915 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih => ?_) hi hpc
  have hpr : W.pc t j = 914 ∨ W.pc t j = 970 := by
    have h : predT 915 = [914, 970] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  unfold At915 at ih ⊢
  rcases hpr with h | h
  · have k1 := keep_ans W hj (v := 6884) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 914 915) (v := 111520) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 914 915) (v := 111521) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 914 915) (v := 111522) (by find)
    have e3 := T.enters' hj h hq (edge_eq% 914 915) (v := 111523) (by find)
    have e4 := T.enters' hj h hq (edge_eq% 914 915) (v := 111524) (by find)
    simp only [Term.eval, op_mov, op_add, bump_far (p := 914) (v := 6884) (.inl (by decide)), bump_far (p := 914) (v := 111264) (.inr (by decide))] at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4, k1]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have k1 := keep_ans W hj (v := 6884) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 970 915) (v := 111520) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 970 915) (v := 111521) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 970 915) (v := 111522) (by find)
    have e3 := T.enters' hj h hq (edge_eq% 970 915) (v := 111523) (by find)
    have e4 := T.enters' hj h hq (edge_eq% 970 915) (v := 111524) (by find)
    obtain ⟨m2, st⟩ := at_head W (q := 915) hj.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨-, r2, r3, r4⟩ := ih (j - (970 - 915)) (Nat.sub_le ..) m2
    rw [← st 111520 (by decide), ← st 6884 (by decide)] at r2 r3 r4
    rw [← st 111522 (by decide)] at r2; rw [← st 111523 (by decide)] at r3; rw [← st 111524 (by decide)] at r4
    simp only [Term.eval, op_mov, op_add, bump_far (p := 970) (v := 111520) (.inr (by decide)), bump_far (p := 970) (v := 111521) (.inr (by decide)), bump_far (p := 970) (v := 111522) (.inr (by decide)), bump_far (p := 970) (v := 111523) (.inr (by decide)), bump_far (p := 970) (v := 111524) (.inr (by decide))] at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4, k1]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- `x / 640`, and the three ways in which the text takes `x % 640`. -/
def tileDivT (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 3435973837)) (.lit 9)
def tileIdxT (v c : Nat) : Term := match v with
  | 111009 => .ternary (.madLo 32) (tileDivT v) (.lit 4294966656) (.binary (.add 32) (.var 6884) (.var 111008))
  | 111521 => .binary (.sub 32) (.var v) (.binary (.mulLo 32) (tileDivT v) (.lit 640))
  | v => .binary (.add 32) (.ternary (.madLo 32) (tileDivT v) (.lit 4294966656) (.binary (.add 32) (.binary (.add 32) (.var 6884) (.lit c)) (.var 111520))) (.lit 4294967040)
def tileAdrT (v c o : Nat) (two : Bool) : Term :=
  let w := Term.binary (.mulWide 32 false) (tileIdxT v c) (.lit 4)
  let a := Term.binary (.add 64) (.var 1036) w
  .disp (bif two then .binary (.add 64) a w else a) 64 (o : Int)
/-- The lines that clear a tile's words, each with the counter whose remainder is the tile, what tells it from the round's, the table, and whether its words have 8 bytes. -/
def clears : List (Nat × Nat × Nat × Nat × Bool) := [(895, 111009, 0), (927, 111521, 0), (937, 111522, 128), (947, 111523, 256), (957, 111524, 384)].flatMap fun (p, v, c) => [(p, v, c, 37632, false), (p + 1, v, c, 4231936, false), (p + 3, v, c, 8426240, true), (p + 4, v, c, 16814848, false)]
theorem clears_ok : (clears.all fun (p, v, c, o, two) => Nat.beq (headOf p) (bif Nat.beq v 111009 then 889 else 915) && Nat.blt (headOf p) p && (gtaps (line p).2).all fun x => Nat.beq x.2 (bif two then 8 else 4) && (rd (bankAt p) x.1).any fun t => sameT (strip t) (tileAdrT v c o two)) = true := by decide +kernel

theorem div_eval {ρ : Valuation} {v : Nat} : (tileDivT v).eval ρ = ρ v % 2 ^ 32 / 640 := by
  have hx : ρ v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [tileDivT, Term.eval, op_hi, op_shr _ _ _ (show 9 ≤ 32 by decide) (show 9 < 2 ^ 32 by decide)]
  generalize ρ v % 2 ^ 32 = x at *
  have e1 := magic (M := 3435973837) (s := 41) (d := 640) (a := x) (by decide) (by decide) (by omega)
  rw [show (3435973837 : Nat) % 2 ^ 32 = 3435973837 by decide, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide : 3435973837 < 2 ^ 32))), Nat.div_div_eq_div_mul]; exact e1

/-- What the text has at a clearing line is the counter's remainder. -/
theorem idx_ok {ρ : Valuation} {v c : Nat} (h : v = 111009 ∧ ρ v % 2 ^ 32 = (ρ 6884 + ρ 111008) % 2 ^ 32 ∨ v = 111521 ∧ ρ v < 2 ^ 32 ∨ (v = 111522 ∨ v = 111523 ∨ v = 111524) ∧ (ρ v + 256) % 2 ^ 32 = (ρ 6884 + c + ρ 111520) % 2 ^ 32) : (tileIdxT v c).eval ρ = ρ v % 2 ^ 32 % 640 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hv, h⟩
  · simp only [tileIdxT, Term.eval, op_mad, op_add, div_eval, h]
    generalize (ρ 6884 + ρ 111008) % 2 ^ 32 = x
    omega
  · have h1 : ρ 111521 / 640 * 640 ≤ ρ 111521 := Nat.div_mul_le_self ..
    simp only [tileIdxT, Term.eval, op_mul, div_eval]
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_of_le_of_lt h1 h), op_sub _ _ _ h1]
    omega
  · have e : tileIdxT v c = .binary (.add 32) (.ternary (.madLo 32) (tileDivT v) (.lit 4294966656) (.binary (.add 32) (.binary (.add 32) (.var 6884) (.lit c)) (.var 111520))) (.lit 4294967040) := by rcases hv with rfl | rfl | rfl <;> rfl
    rw [e]
    simp only [Term.eval, op_mad, op_add, div_eval]
    generalize ρ v = x at *
    omega

/-- **The tiles' words that are cleared**: in each round and part, the four words of one tile, below 640. -/
theorem World.clears_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {v c o : Nat} {two : Bool} (hc : (W.pc t i, v, c, o, two) ∈ clears) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) :
    x.2 = (if two then 8 else 4) ∧ (W.st t i).val (env k t) x.1 = some (C.buffer k.r k.r + o + (if two then 8 else 4) * (W.ρ t i v % 2 ^ 32 % 640)) := by
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 clears_ok _ hc
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨hh, hlt⟩, h⟩ := h
  have h := List.all_eq_true.1 h x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have key : ∀ q ∈ clears, 118 < q.1 ∧ q.1 < 6503 ∧ (q.2.1 = 111009 ∨ q.2.1 = 111521 ∨ q.2.1 = 111522 ∧ q.2.2.1 = 128 ∨ q.2.1 = 111523 ∧ q.2.2.1 = 256 ∨ q.2.1 = 111524 ∧ q.2.2.1 = 384) ∧ q.2.2.2.1 ≤ 16814848 := by decide
  obtain ⟨p1, p2, hv, ho⟩ := key _ hc
  simp only at p1 p2 hv ho
  have hr : v = 111009 ∧ W.ρ t i v % 2 ^ 32 = (W.ρ t i 6884 + W.ρ t i 111008) % 2 ^ 32 ∨ v = 111521 ∧ W.ρ t i v < 2 ^ 32 ∨ (v = 111522 ∨ v = 111523 ∨ v = 111524) ∧ (W.ρ t i v + 256) % 2 ^ 32 = (W.ρ t i 6884 + c + W.ρ t i 111520) % 2 ^ 32 := by
    by_cases h9 : v = 111009
    · subst h9
      rw [show Nat.beq 111009 111009 = true from rfl, Bool.cond_true] at hh
      obtain ⟨m, st⟩ := at_head W (q := 889) hi.le rfl N.lt hh (by omega)
      have r := loop889 (i := i - (W.pc t i - 889)) (by omega) m
      rw [← st 111008 (by decide), ← st 111009 (by decide), ← st 6884 (by decide)] at r
      exact .inl ⟨rfl, r⟩
    · rw [beq_dec, decide_eq_false h9, Bool.cond_false] at hh
      obtain ⟨m, st⟩ := at_head W (q := 915) hi.le rfl N.lt hh (by omega)
      have r := loop915 (i := i - (W.pc t i - 915)) (by omega) m
      unfold At915 at r
      rw [← st 111520 (by decide), ← st 111521 (by decide), ← st 111522 (by decide), ← st 111523 (by decide), ← st 111524 (by decide), ← st 6884 (by decide)] at r
      obtain ⟨r1, r2, r3, r4⟩ := r
      rcases hv with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl h9
      · exact .inr (.inl ⟨rfl, r1⟩)
      · exact .inr (.inr ⟨.inl rfl, r2⟩)
      · exact .inr (.inr ⟨.inr (.inl rfl), r3⟩)
      · exact .inr (.inr ⟨.inr (.inr rfl), r4⟩)
  have hb := buf_at hi.le hp p1.le p2
  have h64 := (buf_room W W.set.gpu).2.1
  have hsz : At.size = 3699186432 := rfl
  refine ⟨by rw [hn, Bool.cond_eq_ite], ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2, tileAdrT, disp_eval]
  have h88 := Nat.mod_lt (W.ρ t i v % 2 ^ 32) (show 0 < 640 by decide)
  have hix := idx_ok hr
  generalize W.ρ t i v % 2 ^ 32 % 640 = b at *
  generalize C.buffer k.r k.r = B at *
  cases two with
  | true =>
    simp only [Bool.cond_true, Term.eval, op_add, op_wide32, hb, hix, ite_true]
    exact congrArg some (by omega)
  | false =>
    simp only [Bool.cond_false, Term.eval, op_add, op_wide32, hb, hix, Bool.false_eq_true, ite_false]
    exact congrArg some (by omega)
end Lachesis.MegaMoeEightGpus
