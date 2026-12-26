import Kernels.Gemm.Walks
import Proofs.Kit.Flow.Arith

/-! # The arithmetic of the text's lines: addresses in the cluster's window

An address is `adr r o`: byte `o` of the shared array of the block of rank `r`.
-/

namespace Lachesis.Gemm
open Front Flow

section
variable {x y z v w p q o o' r r' : Nat}

theorem and_split {a b u w k : Nat} (hu : u < 2 ^ k) (hw : w < 2 ^ k) : (2 ^ k * a + u) &&& (2 ^ k * b + w) = 2 ^ k * (a &&& b) + (u &&& w) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hw, Nat.testBit_two_pow_mul_add _ (Nat.lt_of_le_of_lt Nat.and_le_left hu)]
  split <;> rw [Nat.testBit_and]

theorem adr_lt (hr : r < 4) (ho : o < 2 ^ 20) : adr r o < 2 ^ 26 := by rw [adr_eq]; omega
theorem sMov : AluOp.apply .mov [r * 2 ^ 24 + 1024] = adr r 0 := by rw [adr_eq]; rfl
theorem sAdd (h : o + x = o') (hr : r < 4) (ho : o' < 2 ^ 20) : AluOp.apply (.add 32) [adr r o, x] = adr r o' := by
  subst h; have := adr_lt hr ho; rw [← adr_add] at this ⊢; exact ((a_add ..).trans (by omega))
theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]
section
variable {p : Prop} [Decidable p]
theorem indEq1 : AluOp.apply (.setp .eq 32 false) [ind p, 1] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem indNe0 : AluOp.apply (.setp .ne 32 false) [ind p, 0] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
end
theorem eqInd {w : Nat} {p : Prop} [Decidable p] (h : x % 2 ^ w = y % 2 ^ w ↔ p) : AluOp.apply (.setp .eq w false) [x, y] = ind p := (a_eq ..).trans (ind_congr h)
theorem neInd {w : Nat} {p : Prop} [Decidable p] (h : ¬x % 2 ^ w = y % 2 ^ w ↔ p) : AluOp.apply (.setp .ne w false) [x, y] = ind p := (a_ne ..).trans (ind_congr h)
theorem ind1Or {p : Prop} [Decidable p] : AluOp.apply (.or 1) [1, ind p] = 1 := by unfold ind; split <;> rfl
theorem ltInd {w : Nat} {p : Prop} [Decidable p] (h : x % 2 ^ w < y % 2 ^ w ↔ p) : AluOp.apply (.setp .lt w false) [x, y] = ind p := (a_ltu ..).trans (ind_congr h)
theorem selInd {p : Prop} [Decidable p] (h : v = if p then x else y) : AluOp.apply .selp [x, y, ind p] = v := (a_sel_ind ..).trans h.symm
/-- A parity turned over where a counter begins anew. -/
theorem xorInd {w : Nat} {p : Prop} [Decidable p] (hw : 0 < w) (hx : x < 2) (h : v = if p then 1 - x else x) : AluOp.apply (.xor w) [x, ind p] = v := by
  subst h; unfold ind; split
  · exact a_flip hx hw
  · exact a_xor_zero (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) hw))
/-- A half, as the text takes it: a product's upper word. -/
theorem half (hx : x < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, 2147483648] = x / 2 := by
  change ofInt 32 ((((x % 2 ^ 32 * (2147483648 % 2 ^ 32) : Nat) : Int)) / 2 ^ 32) = _
  unfold ofInt; omega
/-- A block's place, its square's two ways exchanged. -/
theorem turnd (hy : y = x / 2) (h : 2 * p + x % 2 < 2 ^ 32) : AluOp.apply (.madLo 32) [ofInt 32 ((p : Int) - y), 2, x] = 2 * p + x % 2 := by
  rw [a_mad]; unfold ofInt; omega
/-- The low byte cut off. -/
theorem highs (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, 4294967040] = x / 256 * 256 := by
  have e : x &&& 4294967040 = x / 256 * 256 := by
    conv_lhs => rw [show x = 2 ^ 8 * (x / 256) + x % 256 by omega, show 4294967040 = 2 ^ 8 * (2 ^ 24 - 1) + 0 from rfl]
    rw [and_split (by omega) (by decide), Nat.and_two_pow_sub_one_of_lt_two_pow (by omega), Nat.and_zero]; omega
  change (x &&& 4294967040) % 2 ^ 32 = _
  rw [e]; omega
/-- A small number set below a multiple. -/
theorem below {j : Nat} (hx : x % 2 ^ j = 0) (hy : y < 2 ^ j) (h : x + y = v) (hv : v < 2 ^ 32) : AluOp.apply (.or 32) [x, y] = v := by
  have e : x ||| y = x + y := by
    conv_lhs => rw [show x = 2 ^ j * (x / 2 ^ j) by have := Nat.div_add_mod x (2 ^ j); omega]
    rw [← Nat.two_pow_add_eq_or_of_lt hy]; have := Nat.div_add_mod x (2 ^ j); omega
  change (x ||| y) % 2 ^ 32 = _
  rw [e, h]; exact Nat.mod_eq_of_lt hv
theorem above {j : Nat} (hx : x % 2 ^ j = 0) (hy : y < 2 ^ j) (h : x + y = v) (hv : v < 2 ^ 32) : AluOp.apply (.or 32) [y, x] = v := by
  rw [← below hx hy h hv]; change (y ||| x) % _ = (x ||| y) % _; rw [Nat.or_comm]
/-- From a block's array to a place in another's. -/
theorem sTo (hr : r < 4) (hr' : r' < 4) (h : x = (r' * 2 ^ 24 + 2 ^ 32 - r * 2 ^ 24 + o) % 2 ^ 32) (ho : o < 2 ^ 20) : AluOp.apply (.add 32) [adr r 0, x] = adr r' o := by
  subst h; refine (a_add ..).trans ?_; rw [adr_eq, adr_eq]; omega
/-- The same place in the pair's first block. -/
theorem sLead (hr : r < 4) (ho : o < 2 ^ 20) (h8 : o % 8 = 0) : AluOp.apply (.and 32) [adr r o, 4278190072] = adr (lead r) o := by
  have key : (r * 2 ^ 24 + (1024 + o)) &&& 4278190072 = lead r * 2 ^ 24 + (1024 + o) := by
    obtain ⟨z, hz⟩ : ∃ z, 1024 + o = 8 * z := ⟨(1024 + o) / 8, by omega⟩
    rw [hz, show r * 2 ^ 24 + 8 * z = 2 ^ 3 * (2 ^ 21 * r + z) + 0 by omega, show 4278190072 = 2 ^ 3 * (2 ^ 21 * 254 + (2 ^ 21 - 1)) + 0 from rfl,
      and_split (by decide) (by decide), and_split (by omega) (by decide), Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    have : r &&& 254 = lead r := by obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
                                    all_goals rfl
    rw [this]; simp; omega
  change (adr r o &&& 4278190072) % 2 ^ 32 = _
  rw [adr_eq, Nat.add_assoc, key, adr_eq, ← Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by unfold lead; omega)
theorem sShr (hr : r < 4) (h : r * 2 ^ 20 + (1024 + o) / 16 = v) (ho : o < 2 ^ 20) : AluOp.apply (.shr 32 false) [adr r o, 4] = v := by
  refine ((a_shr_div (P := 16) (by decide)).trans ?_)
  rw [adr_eq]; omega
theorem parity_odd (n : Nat) : (if odd n then 1 else 0) = 1 - n % 2 := by unfold odd; rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
end

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs}

/-- An address read from a register. -/
theorem dA {x r o o' w : Nat} (h : b.lookup x = some (adr r o)) (hr : r < 4) (ho : o < 2 ^ 20) (hw : 32 ≤ w) (e : o = o') : opd (win t) b (.disp x w 0) = some (adr r o') := by
  subst e
  have h1 := adr_lt hr ho
  have h2 : (2 : Nat) ^ 26 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat (by omega))
theorem dV {r x x' : Nat} (h : b.lookup r = some x) (hx : x < 2 ^ 64) (e : x = x') : opd (win t) b (.disp r 64 0) = some x' := by
  subst e
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat hx)

/-! ## Rules as the walks use them -/

/-- What the host gives of the fields by which a square is turned. -/
theorem Setup.half (h : Setup k d) : field k 1932 4 = 2 ∧ field k 1936 4 = 2147483648 ∧ field k 1940 4 = 0 ∧ field k 1944 4 = 2 ∧ field k 1948 4 = 2147483648 ∧ field k 1952 4 = 0 := by
  have h1 := h.host.halves 1932 (by simp); have h2 := h.host.halves 1944 (by simp)
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩
/-- The sizes, as small as the walks need them. -/
theorem Setup.sizes (h : Setup k d) : 0 < K k ∧ K k + 256 < 2 ^ 31 ∧ M k < 2 ^ 31 ∧ N k < 2 ^ 31 ∧ 1 ≤ steps k ∧ 128 * steps k < K k + 128 ∧ K k ≤ 128 * steps k := by
  have h1 := h.host.depth.1; have h2 := h.host.room .tokens; have h3 := h.host.rows; have h4 := h.host.columns
  simp only [Arr.size] at h2
  have : 256 * K k ≤ M k * K k := Nat.mul_le_mul_right _ (by omega)
  refine ⟨h1, by omega, h3.2, h4.2.1, ?_, ?_, ?_⟩ <;> unfold steps <;> omega

variable {a : Nat → Nat} {n pc m cl : Nat} {q : St} {F : List Entry} {i : Instr Reg} {r w : Nat}

/-- Fields of the parameter whose numbers the contract gives. -/
theorem Go.known (h : Setup k d) {x o u z : Nat} {y : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) 4 [x] y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o) (ho : o % 4 = 0) (he : o + 4 ≤ 2048) (hz : field k o 4 = z)
    (cont : Go k d t a n (pc + 1) m cl q ((x, z) :: b) F) : Go k d t a (n + 1) pc m cl q b F := .param h hp hc ha hv (by decide) ho he (by rw [hz]; exact cont)
theorem Go.known4 (h : Setup k d) {x0 x1 x2 x3 o u z0 z1 z2 z3 : Nat} {y : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .ld .weak (.sp .param) 4 [x0, x1, x2, x3] y)) (ha : opd (win t) b y = some u) (hv : u = 262144 + o) (ho : o % 16 = 0) (he : o + 16 ≤ 2048)
    (h0 : field k o 4 = z0) (h1 : field k (o + 4) 4 = z1) (h2 : field k (o + 8) 4 = z2) (h3 : field k (o + 12) 4 = z3)
    (cont : Go k d t a n (pc + 1) m cl q ((x3, z3) :: (x2, z2) :: (x1, z1) :: (x0, z0) :: b) F) : Go k d t a (n + 1) pc m cl q b F := .param4 h hp hc ha hv ho he (by rw [h0, h1, h2, h3]; exact cont)
/-- A load to the blocks that a mask names; and one to the mate alone. -/
theorem Go.loadTo (h : Setup k d) {mm j v : Nat} {ds : List Nat} {o o' o1 o1' x y y' z p u : Nat} {A : Arr} {dst src mb' xr yr zr e : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .cpBulk .cluster (.sp .global) dst src (.tile [[xr, yr, zr]]) (some mb') (some e) true)) (hm : mm = m) (hl : q.fl = true)
    (hd : opd (win t) b dst = some (adr (mate (rk k t.1)) o)) (hs : opd (win t) b src = some (place p)) (hA : p = 128 ∧ A = .tokens ∨ p = 384 ∧ A = .weight) (hb : opd (win t) b mb' = some (adr (lead (rk k t.1)) o'))
    (hx : opd (win t) b xr = some x) (hy : opd (win t) b yr = some y) (hz : opd (win t) b zr = some z) (hxl : x < 2 ^ 31 ∧ x % 128 = 0) (hyl : y < 2 ^ 32 ∧ y % 64 = 0) (hzl : z < 2 ^ 31)
    (he : opd (win t) b e = some u) (hu : u < 16) (hds : ds = (List.range 4).filter u.testBit) (hne : ds ≠ []) (ho : o + 8192 ≤ smBytes ∧ (1024 + o) % 1024 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (eo : o1 = o) (eo' : o1' = o') (ey : y' = y)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, pc, mm, .load ds o1 o1' A x y' z, true⟩ :: F) := by
  subst eo eo'
  exact .load h hp hc rfl hm (fun _ => hl) hd hs hA hb hx hy hz hxl hyl hzl (.inr ⟨e, rfl, he, hu, hds, hne⟩) ho ho' rfl ey rfl cont
theorem Go.loadMate (h : Setup k d) {mm j v : Nat} {ds : List Nat} {o o' o1 o1' x y y' z p : Nat} {A : Arr} {dst src mb' xr yr zr : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .cpBulk .cluster (.sp .global) dst src (.tile [[xr, yr, zr]]) (some mb') none true)) (hm : mm = m) (hl : q.fl = true)
    (hd : opd (win t) b dst = some (adr (mate (rk k t.1)) o)) (hs : opd (win t) b src = some (place p)) (hA : p = 128 ∧ A = .tokens ∨ p = 384 ∧ A = .weight) (hb : opd (win t) b mb' = some (adr (lead (rk k t.1)) o'))
    (hx : opd (win t) b xr = some x) (hy : opd (win t) b yr = some y) (hz : opd (win t) b zr = some z) (hxl : x < 2 ^ 31 ∧ x % 128 = 0) (hyl : y < 2 ^ 32 ∧ y % 64 = 0) (hzl : z < 2 ^ 31)
    (hds : ds = [mate (rk k t.1)]) (ho : o + 8192 ≤ smBytes ∧ (1024 + o) % 1024 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (eo : o1 = o) (eo' : o1' = o') (ey : y' = y)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, pc, mm, .load ds o1 o1' A x y' z, true⟩ :: F) := by
  subst eo eo'
  exact .load (u := 0) h hp hc rfl hm (fun _ => hl) hd hs hA hb hx hy hz hxl hyl hzl (.inl ⟨rfl, hds⟩) ho ho' rfl ey rfl cont
theorem At.guardNot {s : State} (hs : At s pc m cl q b) (hv : b.lookup r = some w) : Guard.eval (env k d t) s (some (r, false)) = some (w == 0) := by
  simp only [Guard.eval, TState.val, hs.kn hv]; cases h : w == 0 <;> simp_all
theorem Go.overNot (h : Setup k d) (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (some (r, false), i)) (hr : b.lookup r = some w) (hw : w ≠ 0) (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b F :=
  .skip h hp hc (fun s hs => by rw [hs.guardNot hr]; simpa using hw) cont
theorem Go.movNot (h : Setup k d) {x v : Nat} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (some (r, false), .alu .mov x [.imm v])) (hr : b.lookup r = some w) (hw : w = 0) (cont : Go k d t a n (pc + 1) m cl q ((x, v) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .silent (pc' := pc + 1) h hp hc (fun s ha => by rw [ha.guardNot hr]; simpa using hw) (fun _ ha => alu_can (v := v) h ha rfl rfl ((gives_apply rfl).2 rfl)) fun _ _ _ ha ht => by
    obtain ⟨e1, u, hg, hz⟩ := alu_did (ns := [v]) h ha rfl rfl ht
    rw [(gives_apply rfl).1 hg] at hz
    exact ⟨e1, _, hz, cont⟩
theorem Go.yes (h : Setup k d) {x u : Nat} {y : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (none, .clcQuery x y 64 none)) (ha : opd (win t) b y = some u)
    (cont : Go k d t a n (pc + 1) m cl q ((x, ind (more u = true)) :: b) F) : Go k d t a (n + 1) pc m cl q b F :=
  .isYes h hp hc ha (by rw [show (more u).toNat = ind (more u = true) by cases more u <;> rfl]; exact cont)
/-- A field of an answer that says yes. -/
theorem Go.field (h : Setup k d) {x u o l : Nat} {y : Src Reg} (hp : Nat.blt pc 1876 = true) (hc : text.line pc = (some (r, true), .clcQuery x y 64 (some (o, l)))) (hr : b.lookup r = some w) (hw : w ≠ 0) (ha : opd (win t) b y = some u) (hu : more u = true)
    (cont : Go k d t a n (pc + 1) m cl q ((x, bits u o l) :: b) F) : Go k d t a (n + 1) pc m cl q b F := by
  have key : ∀ s : State, At s pc m cl q b → ∀ told pick, Instr.step (env k d t) s told pick (.clcQuery x y 64 (some (o, l))) = some (⟨[], []⟩, (s.set x (bits u o l)).adv) := fun s hs told pick => by
    simp only [Instr.step, hs.opd h ha, Option.bind_eq_bind, Option.bind_some, show u.testBit 64 = true from hu, guard, ↓reduceIte]; rfl
  refine .silent (pc' := pc + 1) h hp hc (fun s ha => by rw [ha.guard hr]; simp [hw]) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  cases (key s hs _ _).symm.trans hc
  exact ⟨rfl, _, (hs.set _ _).next, cont⟩
end

end Lachesis.Gemm
