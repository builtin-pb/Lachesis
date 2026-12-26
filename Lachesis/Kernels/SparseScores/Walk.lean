import Kernels.SparseScores.Loads
import Kernels.SparseScores.Products
import Kernels.SparseScores.Copies

/-! # What the walks need beside the rules -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m ph q mm : Nat} {b b' : Regs} {F F' : List Entry}

/-- A scale's descriptor. -/
theorem orHi {x : Nat} (hx : x < 16384) : AluOp.apply (.or 64) [x, 70403103916032] = x + cpHi := a_or64 (n := 14) (z := 4297064448) (by omega) (by decide) (by omega)
theorem packHi {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.pack 32) [x, 1073758272] = x + 2 ^ 32 * hiDesc := by
  change cat 32 1073758272 x = _
  unfold cat hiDesc
  rw [Nat.mod_eq_of_lt hx]
  omega
theorem warpBits : ∀ w < 12, AluOp.apply (.and 32) [2097152 * w, 6291456] = 2097152 * (w % 4) := by decide +kernel

theorem subMod {x y : Nat} (hy : y ≤ 4294967296) : AluOp.apply (.sub 32) [x, y] = (x + 4294967296 - y) % 4294967296 := by
  rw [a_sub]
  unfold ofInt
  rw [show ((x : Int) - y) % 2 ^ 32 = (((x + 4294967296 - y) % 4294967296 : Nat) : Int) by omega, Int.toNat_natCast]
theorem subMod64 {x y : Nat} (hy : y ≤ 18446744073709551616) : AluOp.apply (.sub 64) [x, y] = (x + 18446744073709551616 - y) % 18446744073709551616 := by
  rw [a_sub]
  unfold ofInt
  rw [show ((x : Int) - y) % 2 ^ 64 = (((x + 18446744073709551616 - y) % 18446744073709551616 : Nat) : Int) by omega, Int.toNat_natCast]
theorem negMod {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 32) : AluOp.apply (.neg 32) [x] = 4294967296 - x := by
  change ofInt 32 (-(x : Int)) = _
  unfold ofInt
  rw [show (-(x : Int)) % 2 ^ 32 = ((4294967296 - x : Nat) : Int) by omega, Int.toNat_natCast]
/-- An even number, for one below 2^24. -/
theorem a_even {x : Nat} (hx : x < 2 ^ 24) : AluOp.apply (.and 32) [x, 16777214] = x / 2 * 2 := by
  have e : x &&& 16777214 = x / 2 * 2 := by
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.testBit_and, show 16777214 = 2 ^ 1 * (2 ^ 23 - 1) from rfl, show x / 2 * 2 = 2 ^ 1 * (x / 2 ^ 1) by omega, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases h2 : 1 ≤ n
    · rw [show n - 1 + 1 = n by omega]
      by_cases h3 : n - 1 < 23
      · simp [h2, h3]
      · have : x.testBit n = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp [h2]
  rw [a_and (by rw [e]; omega), e]
/-- A score's address, as the text reckons it. -/
theorem cell_val (h : Setup k d) {c w l i j x B K : Nat} (hB : B = c + 148 * i) (hb : B < pairs k) (hK : keyOf k c w l i j = K) (hx : x < 2) (hk : first k (rowOf k B x) ≤ K ∧ K < last k (rowOf k B x)) :
    ((Arr.out.addr k + 2 * ((2 * B + x) * SparseScores.line k + 18446744073709551616 - first k (rowOf k B x))) % 18446744073709551616 + 2 * K) % 18446744073709551616 = cellOf k c w l i j x := by
  subst hB hK
  obtain ⟨h1, h2, -⟩ := cell_ok h hb hx hk
  have h3 := addr_lt h .out
  have a := span_ok h (c + 148 * i) x; have b := small h
  unfold cellOf at h1 h2 ⊢
  generalize (2 * (c + 148 * i) + x) * SparseScores.line k = Y at *
  omega

/-! ## The five copies -/

theorem Go.loadQ (h : Setup k d) {o o1 o' o1' y v : Nat} {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hv : v = place 7) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some 0) (h1 : opd 0 b c1 = some y)
    (hy : y < 2 ^ 31) (ho : o + 16384 ≤ 203776 ∧ o % 128 = 0) (ho' : o' + 8 ≤ 203776 ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load 16384 o1 o1'⟩ :: F) := by
  subst hv
  have ha16 := h.host.aligned.1 .query (by simp)
  exact .load h .query (S0 := 128) (st := 1) (B0 := 128) (S1 := 64 * rows k) (R := 128) (B1 := 128) (sp := 128) hp hc hm ha ha' hmb h0 h1 (by simp [maps_, five]) rfl (by decide)
    (fun i hi i' hi' => by change _ ≤ 8192 * rows k; omega) (by decide) (by decide) (by omega) ⟨by decide, hy⟩ ⟨ho.1, ho.2, by decide, by decide⟩ ho' e e' cont
theorem Go.loadQS (h : Setup k d) {o o1 o' o1' y v : Nat} {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hv : v = place 8) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some 0) (h1 : opd 0 b c1 = some y)
    (hy : y < 2 ^ 31) (ho : o + 512 ≤ 203776 ∧ o % 128 = 0) (ho' : o' + 8 ≤ 203776 ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load 512 o1 o1'⟩ :: F) := by
  subst hv
  have ha16 := h.host.aligned.1 .queryScale (by simp)
  exact .load h .queryScale (S0 := 64) (st := 4) (B0 := 64) (S1 := rows k) (R := 256) (B1 := 2) (sp := 16) hp hc hm ha ha' hmb h0 h1 (by simp [maps_, five]) rfl (by decide)
    (fun i hi i' hi' => by change _ ≤ 256 * rows k; omega) (by decide) (by decide) (by omega) ⟨by decide, hy⟩ ⟨ho.1, ho.2, by decide, by decide⟩ ho' e e' cont
theorem Go.loadK (h : Setup k d) {o o1 o' o1' y v : Nat} {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hv : v = place 9) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some 0) (h1 : opd 0 b c1 = some y)
    (hy : y < 2 ^ 31) (ho : o + 16384 ≤ 203776 ∧ o % 128 = 0) (ho' : o' + 8 ≤ 203776 ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load 16384 o1 o1'⟩ :: F) := by
  subst hv
  have ha16 := h.host.aligned.1 .key (by simp)
  exact .load h .key (S0 := 128) (st := 1) (B0 := 128) (S1 := keys k) (R := 128) (B1 := 128) (sp := 128) hp hc hm ha ha' hmb h0 h1 (by simp [maps_, five]) rfl (by decide)
    (fun i hi i' hi' => by change _ ≤ 128 * keys k; omega) (by decide) (by decide) (by omega) ⟨by decide, hy⟩ ⟨ho.1, ho.2, by decide, by decide⟩ ho' e e' cont
theorem Go.loadKS (h : Setup k d) {o o1 o' o1' x v : Nat} {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hv : v = place 10) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some x) (h1 : opd 0 b c1 = some 0)
    (hx : x < 2 ^ 31 ∧ x % 4 = 0) (ho : o + 512 ≤ 203776 ∧ o % 128 = 0) (ho' : o' + 8 ≤ 203776 ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load 512 o1 o1'⟩ :: F) := by
  subst hv
  have ha16 := h.host.aligned.1 .keyScale (by simp)
  exact .load h .keyScale (S0 := 4 * ((keys k + 3) / 4)) (st := 4) (B0 := 128) (S1 := 1) (R := 0) (B1 := 1) (sp := 16) hp hc hm ha ha' hmb h0 h1 (by simp [maps_, five]) rfl (by decide)
    (fun i hi i' hi' => by change _ ≤ 16 * ((keys k + 3) / 4); omega) (by decide) (by decide) (by omega) ⟨hx.1, by decide⟩ ⟨ho.1, ho.2, by decide, by decide⟩ ho' e e' cont
theorem Go.loadW (h : Setup k d) {o o1 o' o1' y v : Nat} {a a' mbr c0 c1 : Src Reg} (hp : Nat.blt pc 1848 = true)
    (hc : line pc = (none, .cpBulk .cluster (.sp .global) a a' (.tile [[c0, c1]]) (some mbr) none false)) (hm : mm = m) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some v) (hv : v = place 11) (hmb : opd 0 b mbr = some (adr o')) (h0 : opd 0 b c0 = some 0) (h1 : opd 0 b c1 = some y)
    (hy : y < 2 ^ 31) (ho : o + 256 ≤ 203776 ∧ o % 128 = 0) (ho' : o' + 8 ≤ 203776 ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (cont : Go k d t n (pc + 1) m b F) : Go k d t (n + 1) pc m b (⟨ph, q, mm, .load 256 o1 o1'⟩ :: F) := by
  subst hv
  have ha16 := h.host.aligned.1 .weight (by simp)
  exact .load h .weight (S0 := 64) (st := 2) (B0 := 64) (S1 := rows k) (R := 128) (B1 := 2) (sp := 16) hp hc hm ha ha' hmb h0 h1 (by simp [maps_, five]) rfl (by decide)
    (fun i hi i' hi' => by change _ ≤ 128 * rows k; omega) (by decide) (by decide) (by omega) ⟨by decide, hy⟩ ⟨ho.1, ho.2, by decide, by decide⟩ ho' e e' cont

/-! ## The scores -/

/-- As `Gone`, whatever the weights `g` and a score's number `x` are. -/
def Gonf (k : KLaunch) (d : KDecoded) (t : Thread k) (pc m : Nat) (b : (Nat → Nat) → (Nat → Nat) → Regs) (F : List Entry) : Prop := ∃ n, ∀ g x, Go k d t n pc m (b g x) F
theorem Gonf.sel {b b' : (Nat → Nat) → (Nat → Nat) → Regs} (hb : ∀ g x, Keeps (b g x) (b' g x)) (h : Gonf k d t pc m b' F) : Gonf k d t pc m b F := let ⟨n, h⟩ := h; ⟨n, fun g x => .sel (hb g x) (h g x)⟩
theorem Gonf.cast {m' : Nat} {b : (Nat → Nat) → (Nat → Nat) → Regs} (h : Gonf k d t pc m b F) (e : m' = m) (e' : F' = F) : Gonf k d t pc m' b F' := by subst e e'; exact h

/-- As `Gone`, whatever number stands for the address 0 of Tensor Memory. -/
def Gonv (k : KLaunch) (d : KDecoded) (t : Thread k) (pc m : Nat) (b : Nat → Regs) (F : List Entry) : Prop := ∃ n, ∀ v, v % 2 ^ 32 = 0 → Go k d t n pc m (b v) F
theorem Gonv.sel {b b' : Nat → Regs} (hb : ∀ v, Keeps (b v) (b' v)) (h : Gonv k d t pc m b' F) : Gonv k d t pc m b F := let ⟨n, h⟩ := h; ⟨n, fun v hv => .sel (hb v) (h v hv)⟩
theorem Gonv.cast {m' : Nat} {b : Nat → Regs} (h : Gonv k d t pc m b F) (e : m' = m) (e' : F' = F) : Gonv k d t pc m' b F' := by subst e e'; exact h

/-- What a split's lines do up to its first score, and between the two. -/
def partA (w g m j u : Nat) : List Entry :=
  [⟨1, g, m, .wait (tF (w / 4)) (odd (j + 1))⟩, ⟨1, g + 1, m, .fence .tcAfter⟩] ++
  take_ w g 2 m 0 (pick [1082, 1325, 1584] u) ++ take_ w g 4 (m + 2) 1 (pick [1108, 1351, 1610] u) ++ take_ w g 6 (m + 4) 2 (pick [1134, 1377, 1636] u) ++ take_ w g 8 (m + 6) 3 (pick [1160, 1403, 1662] u)
def partB (w g m u : Nat) : List Entry :=
  take_ w g 11 (m + 8) 4 (pick [1201, 1445, 1705] u) ++ take_ w g 13 (m + 10) 5 (pick [1227, 1471, 1731] u) ++ take_ w g 15 (m + 12) 6 (pick [1253, 1497, 1757] u) ++ take_ w g 17 (m + 14) 7 (pick [1279, 1523, 1783] u) ++
  [⟨1, g + 20, m + 16, .fence .tcBefore⟩, ⟨1, g + 21, m + 16, .arrive (tE (w / 4)) 1 0⟩]
theorem split0_eq (c w l i j : Nat) (F : List Entry) : split0 k c w l i j ++ F = partA w (128 * sj i j) (4 + 16 * j) j (copyOf k c i j) ++ (score k c w (128 * sj i j) 10 (4 + 16 * j + 8) l i j 0 ++
    (partB w (128 * sj i j) (4 + 16 * j) (copyOf k c i j) ++ (score k c w (128 * sj i j) 22 (4 + 16 * j + 16) l i j 1 ++ F))) := by
  simp only [split0, partA, partB, List.append_assoc]

/-! ## A trap -/

/-- Where Tensor Memory's address is not 0, two lines without a record, and the trap. -/
theorem ptr_dead (h : Setup k d) {x c p : Nat} (v : Nat) (hv : v % 2 ^ 32 ≠ 0) (hp : Nat.blt p 1845 = true) (h1 : line (p + 1) = (none, .alu (.setp .eq 32 false) c [.reg x, .imm 0])) (h2 : line (p + 2) = (some (c, true), .bra (p + 4))) (h3 : line (p + 3) = (none, .trap)) :
    Flow.Go (env k d t) (fun _ _ => True) (script k d t) Rest (n + 3) (p + 1) m ((x, v) :: b) none := by
  have hp' : p < 1845 := Nat.le_of_ble_eq_true hp
  have lt (i : Nat) (hi : i ≤ 3) : Nat.blt (p + i) 1848 = true := Nat.ble_eq_true_of_le (by omega)
  refine Go.alu (pc := p + 1) (ns := [v, 0]) (w := 0) (h.text t) (lt 1 (by decide)) h1 (by simp [vals, opd]) rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := p + 2) (w := 0) (h.text t) (lt 2 (by decide)) h2 (by simp) rfl fun s hs => .inl ⟨hs.fetch (h.text t) (l := (none, .trap)) (lt 3 (by decide)) h3, fun r z hv => ?_⟩
  obtain ⟨_, _, hc⟩ := took (hs.fetch (h.text t) (l := (none, .trap)) (lt 3 (by decide)) h3) rfl hv
  cases hc
end
end Lachesis.SparseScores.Pf.Trip
