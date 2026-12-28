import Kernels.Llama4RoutingNext.Plan
import Kernels.Llama4RoutingNext.Sym
import Proofs.Kit.Flow.Arith

/-! # The numbers of the call, and the machine's arithmetic on them -/

namespace Lachesis.Llama4RoutingNext
open Front

/-- A truth value in a register. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

section
variable {p q : Prop} [Decidable p] [Decidable q]
@[simp] theorem ind_ne : ind p ≠ 0 ↔ p := by unfold ind; split <;> simp_all
@[simp] theorem ind_eq : ind p = 0 ↔ ¬p := by unfold ind; split <;> simp_all
theorem ind_or : AluOp.apply (.or 1) [ind p, ind q] = ind (p ∨ q) := by unfold ind; split <;> split <;> simp_all <;> rfl
theorem ind_and : AluOp.apply (.and 1) [ind p, ind q] = ind (p ∧ q) := by unfold ind; split <;> split <;> simp_all <;> rfl
theorem ind_not : AluOp.apply (.not 1) [ind p] = ind (¬p) := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem ind_mov1 : ind True = 1 := rfl
end

section
variable (x y z : Nat)
theorem a_mov : AluOp.apply .mov [x] = x := by exact id rfl
theorem a_add : AluOp.apply (.add 32) [x, y] = (x + y) % 2 ^ 32 := by exact id rfl
theorem a_add64 : AluOp.apply (.add 64) [x, y] = (x + y) % 2 ^ 64 := by exact id rfl
theorem a_mul : AluOp.apply (.mulLo 32) [x, y] = (x * y) % 2 ^ 32 := by exact id rfl
theorem a_mad : AluOp.apply (.madLo 32) [x, y, z] = (x * y + z) % 2 ^ 32 := by exact id rfl
theorem a_sub : AluOp.apply (.sub 32) [x, y] = ofInt 32 ((x : Int) - y) := by exact id rfl
theorem a_shr : AluOp.apply (.shr 32 false) [x, y] = (x % 2 ^ 32) >>> Nat.min (y % 2 ^ 32) 32 := by exact id rfl
theorem a_sel : AluOp.apply .selp [x, y, z] = if z = 0 then y else x := by exact id rfl
theorem a_sel_ind {p : Prop} [Decidable p] : AluOp.apply .selp [x, y, ind p] = if p then x else y := by
  rw [a_sel]; simp only [ind_eq]; split <;> simp_all
theorem a_eq : AluOp.apply (.setp .eq 32 false) [x, y] = ind (x % 2 ^ 32 = y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ne : AluOp.apply (.setp .ne 32 false) [x, y] = ind (¬x % 2 ^ 32 = y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_eq16 : AluOp.apply (.setp .eq 16 false) [x, y] = ind (x % 2 ^ 16 = y % 2 ^ 16) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_eq64 : AluOp.apply (.setp .eq 64 false) [x, y] = ind (x % 2 ^ 64 = y % 2 ^ 64) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ne64 : AluOp.apply (.setp .ne 64 false) [x, y] = ind (¬x % 2 ^ 64 = y % 2 ^ 64) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_ltu : AluOp.apply (.setp .lt 32 false) [x, y] = ind (x % 2 ^ 32 < y % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_gtu : AluOp.apply (.setp .gt 32 false) [x, y] = ind (y % 2 ^ 32 < x % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_geu : AluOp.apply (.setp .ge 32 false) [x, y] = ind (y % 2 ^ 32 ≤ x % 2 ^ 32) := by
  simp [AluOp.apply, Cmp.on, Cmp.test, ind]; norm_cast
theorem a_lts : AluOp.apply (.setp .lt 32 true) [x, y] = ind (toInt 32 x < toInt 32 y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_gts : AluOp.apply (.setp .gt 32 true) [x, y] = ind (toInt 32 y < toInt 32 x) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_ges : AluOp.apply (.setp .ge 32 true) [x, y] = ind (toInt 32 y ≤ toInt 32 x) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
end

theorem bits_lo (k : KLaunch) (o : Nat) : bits (par k o 8) 0 32 = par k o 4 := by
  simp only [bits, par, Nat.field, pow_zero, Nat.div_one]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by norm_num, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (by norm_num : 4 ≤ 8))]
theorem bits_hi (k : KLaunch) (o : Nat) : bits (par k o 8) 32 32 = par k (o + 4) 4 := by
  simp only [bits, par, Nat.field]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by norm_num, show (256 : Nat) ^ 8 = 256 ^ 4 * 256 ^ 4 by norm_num, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, Nat.mod_mod]

theorem par_lt (k : KLaunch) (o w : Nat) : par k o w < 256 ^ w := Nat.mod_lt _ (by positivity)

theorem most_eq (k : KLaunch) : min (experts k) (tokens k) + (tokens k - min (experts k) (tokens k)) / tile k = tilesMost k := rfl
theorem places_eq (k : KLaunch) : tilesMost k * tile k = places k := rfl

namespace Contract
variable {k : KLaunch} (h : Contract k)
include h

theorem experts_pos : 0 < experts k := by have := h.locals_; omega
theorem most_mul : tilesMost k * tile k = places k := rfl
theorem tile_pos : 0 < tile k := h.tile_.1
theorem places_lt : places k < 2 ^ 31 := by have := h.places_; have := h.tile_pos; omega
theorem tokens_le : tokens k ≤ places k := by
  have h1 := h.tokens_; have h2 := h.experts_pos
  unfold places tilesMost
  generalize hm : min (experts k) (tokens k) = m
  have hT : 0 < tile k := h.tile_pos
  have h3 := Nat.div_add_mod (tokens k - m) (tile k)
  have h4 := Nat.mod_lt (tokens k - m) hT
  have : 1 ≤ m := by omega
  have : m ≤ tokens k := by omega
  generalize (tokens k - m) / tile k = a at *
  generalize tile k = T at *
  have : m ≤ m * T := Nat.le_mul_of_pos_right m hT
  have : (m - 1) * T + T = m * T := by rw [← Nat.succ_mul]; congr 1; omega
  have : m - 1 ≤ (m - 1) * T := Nat.le_mul_of_pos_right _ hT
  have : (m + a) * T = m * T + T * a := by ring
  omega
theorem tokens_lt : tokens k < 2 ^ 31 := h.tokens_le.trans_lt h.places_lt
theorem tilesMost_pos : 0 < tilesMost k := by have h1 := h.tokens_; have h2 := h.experts_pos; exact Nat.lt_of_lt_of_le (Nat.lt_min.2 ⟨h2, by omega⟩) (Nat.le_add_right _ _)
theorem tile_le : tile k ≤ places k := by
  have := h.tilesMost_pos; rw [← h.most_mul]; exact Nat.le_mul_of_pos_left _ this
theorem tilesMost_le : tilesMost k ≤ places k := by rw [← h.most_mul]; exact Nat.le_mul_of_pos_right _ h.tile_pos

theorem blocks_le (ac : Nat) : 1024 * blocks ac < ac + 1024 ∧ ac ≤ 1024 * blocks ac := by unfold blocks; omega
theorem grid1 : k.grid.1 = min (blocks (tokens k)) 1024 := by rw [h.grid]; rfl
theorem grid_pos : 0 < k.grid.1 := by rw [h.grid1]; have := h.tokens_; unfold blocks; omega
theorem count_lt {ac : Nat} [hac : Fact (ac ≤ tokens k)] : ac < 2 ^ 31 := hac.out.trans_lt h.tokens_lt

theorem tile_lt : tile k < 2 ^ 31 := h.tile_le.trans_lt h.places_lt
/-- With the flag a tile is a power of two, but not 1. -/
theorem flagged (hf : par k 1 1 ≠ 0) : tile k = 2 ^ log k ∧ log k < 31 := by
  rcases h.tile_.2 with ⟨h1, -⟩ | ⟨-, h2⟩
  · refine ⟨h1, ?_⟩
    have := h.tile_lt
    rw [h1] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  · exact (hf h2).elim
theorem pw : par k 1 1 < 2 := by
  rcases h.tile_.2 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
  · split <;> decide
  · decide
/-- The kernel's test of the flag. -/
theorem flag_iff : par k 1 1 % 2 ^ 16 = 0 % 2 ^ 16 ↔ par k 1 1 = 0 := by have := h.pw; omega

theorem shl (hf : par k 1 1 ≠ 0) {x : Nat} : AluOp.apply (.shl 32) [x, log k] = x * tile k % 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := h.flagged hf
  have e : Nat.min (log k % 2 ^ 32) 32 = log k := by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left (by omega)
  change (x <<< Nat.min (log k % 2 ^ 32) 32) % 2 ^ 32 = _
  rw [e, Nat.shiftLeft_eq, h1]

/-- With the flag the kernel divides by a shift. -/
theorem shr (hf : par k 1 1 ≠ 0) {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.shr 32 false) [x, log k] = x / tile k := by
  obtain ⟨h1, h2⟩ := h.flagged hf
  rw [Flow.a_shr_div (P := tile k) (by rw [Nat.mod_eq_of_lt (by omega), h1]; congr 1; exact Nat.min_eq_left (by omega)), Nat.mod_eq_of_lt hx]

/-- What the kernel selects by the flag, a shift or a product, is the product. -/
theorem sel {x : Nat} :
    AluOp.apply .selp [x * tile k % 2 ^ 32, AluOp.apply (.shl 32) [x, log k], ind (par k 1 1 % 2 ^ 16 = 0 % 2 ^ 16)] = x * tile k % 2 ^ 32 := by
  rw [a_sel_ind]; split
  · rfl
  · rename_i hn; exact h.shl fun e => hn (h.flag_iff.2 e)
end Contract

theorem up_lt (k : KLaunch) (x : Nat) : up k x < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by norm_num))

theorem toInt_lt {x : Nat} (hx : x < 2 ^ 31) : toInt 32 x = x := toInt_small hx
theorem a_ges' {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : AluOp.apply (.setp .ge 32 true) [x, y] = ind (y ≤ x) := by
  rw [a_ges]; simp only [toInt_lt hx, toInt_lt hy, Int.ofNat_le]
theorem a_div {x y : Nat} : AluOp.apply (.div 32 false) [x, y] = x % 2 ^ 32 / (y % 2 ^ 32) := by exact id rfl
theorem div_ok {x y : Nat} {sg : Bool} (h : y % 2 ^ 32 ≠ 0) : AluOp.unspec (.div 32 sg) [x, y] = none := by simp only [AluOp.unspec]; rw [if_neg h]

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {n pc m : Nat} {b : Regs} {T : Tree}

/-- How many experts there are, and a tile's logarithm. -/
theorem Go.experts2 (h : Setup k d) {x y : Nat} {a : Src Reg} (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .unpack 32 [x, y] a)) (ha : opd b a = some (par k 112 8))
    (cont : Go k d t cw n (pc + 1) m ((y, log k) :: (x, experts k) :: b) T) : Go k d t cw (n + 1) pc m b T :=
  .unpack h hp hc ha (by rw [bits_lo, bits_hi]; exact cont)
end

theorem src_up {q δ : Nat} (hq : q < 32) (hd : δ < 32) : shflSrc .up q δ 0 = (if δ ≤ q then q - δ else q, decide (δ ≤ q)) := by
  have h1 : δ % 32 = δ := Nat.mod_eq_of_lt hd
  have h2 : (q &&& 0 ||| 0 &&& 31) = 0 := by simp
  simp only [shflSrc, h1, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, h2, Nat.zero_add]
  split <;> simp_all

theorem src_idx {q : Nat} (hq : q < 32) : shflSrc .idx q 0 31 = (0, true) := by
  have : q &&& 0 = 0 := by simp
  simp [shflSrc]

theorem a_wide {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.mulWide 32 false) [x, 4] = 4 * x := by
  change ofInt 64 (((x % 2 ^ 32) * (4 % 2 ^ 32) : Nat) : Int) = _
  unfold ofInt; omega
theorem a_wides {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.mulWide 32 true) [x, 4] = 4 * x := by
  change ofInt 64 (toInt 32 x * toInt 32 4) = _
  rw [toInt_small hx, toInt_small (by norm_num)]
  unfold ofInt; omega

/-- A better rest: fewer steps and registers than the goal has. -/
theorem Go.close {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {n n' pc m : Nat} {b b' : Regs} {T : Tree} (h : Go k d t cw n pc m b' T) (hn : n ≤ n')
    (hb : b'.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Go k d t cw n' pc m b T := (h.sel hb).mono hn

namespace Setup
variable {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k)
include h

theorem addr_le {x : Arr} (hx : x.addr k ≠ 0) : x.addr k + 4 * x.len k ≤ 2 ^ 64 := by
  obtain ⟨A, hA, -, hh⟩ := (h.host.arrays x hx).2
  exact hh.trans (h.admits.below A hA).le

/-- An array is given unless its address is null. -/
theorem null (x : Arr) : x.addr k % 2 ^ 64 = 0 % 2 ^ 64 ↔ x.addr k = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  by_contra h0
  have h1 := h.addr_le h0
  have : 0 < x.len k := by
    have h2 := h.host.tokens_; have h3 := h.host.experts_pos; have h4 := h.host.tilesMost_pos; have h5 := h.host.tilesMost_le
    cases x <;> simp only [Arr.len] <;> omega
  omega

/-- Word `i` of an array, at its address. -/
theorem wordAt {x : Arr} (hx : x.addr k ≠ 0) {i a : Nat} (hi : i < x.len k) (ha : x.addr k + 4 * i < 2 ^ 64 → a = x.addr k + 4 * i) :
    (env k d t).bytes (.sp .global) 4 4 a = some (word k x i) := by
  have := h.addr_le hx
  obtain ⟨hd, hb⟩ := h.host.arrays x hx
  rw [ha (by omega)]
  exact h.global t hb (by omega) (by omega) (by decide) (by omega)

/-- The same word through a generic address. -/
theorem wordGen {x : Arr} (hx : x.addr k ≠ 0) {i a : Nat} (hi : i < x.len k) (ha : x.addr k + 4 * i < 2 ^ 64 → a = x.addr k + 4 * i) :
    (env k d t).bytes .generic 4 4 a = some (word k x i) := by
  rw [← h.wordAt t hx hi ha]
  have := h.addr_le hx
  obtain ⟨hd, hb⟩ := h.host.arrays x hx
  obtain rfl := ha (by omega)
  have e (al) {j : Nat} (hj : j < 4) := h.generic t hb al (a := x.addr k + 4 * i + j) (by omega) (by omega)
  simp only [Env.bytes, show List.range 4 = [0, 1, 2, 3] from rfl, List.mapM_cons, List.mapM_nil, e 4 (j := 0) (by decide), e 1 (j := 0) (by decide), e 1 (j := 1) (by decide), e 1 (j := 2) (by decide), e 1 (j := 3) (by decide),
    show (env k d t).locate .generic 4 (x.addr k + 4 * i) = _ from e 4 (j := 0) (by decide)]
  rfl

/-- The upper half of token `i`'s word. -/
theorem halfAt {i a : Nat} (hi : i < tokens k) (ha : Arr.packed.addr k + 4 * i + 2 < 2 ^ 64 → a = Arr.packed.addr k + 4 * i + 2) :
    (env k d t).bytes (.sp .global) 2 2 a = some (half k i) := by
  have hx : Arr.packed.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have := h.addr_le hx
  obtain ⟨hd, hb⟩ := h.host.arrays _ hx
  have hl : Arr.packed.len k = tokens k := rfl
  rw [ha (by omega)]
  exact h.global t hb (by omega) (by omega) (by decide) (by omega)

/-- Word `i` of a shared variable, at its address. -/
theorem shAt {v : Var} (hv : v ∈ [offsetVar, countVar, tileVar, tempVar]) {i a : Nat} (hi : 4 * i < v.size) (ha : a = v.base + 4 * i) :
    (env k d t).bytes (.sp .shared) 4 4 a = some (sh v t.1 i) := ha ▸ h.shared t hv hi

end Setup

theorem disp64 {a : Nat} {j : Int} {b : Nat} (h : (a : Int) + j = b) (hb : b < 2 ^ 64) : ofInt 64 ((a : Int) + j) = b := by unfold ofInt; omega
theorem disp32 {a : Nat} {j : Int} {b : Nat} (h : (a : Int) + j = b) (hb : b < 2 ^ 32) : ofInt 32 ((a : Int) + j) = b := by unfold ofInt; omega

theorem a_shl2 {x : Nat} (hx : x < 2 ^ 30) : AluOp.apply (.shl 32) [x, 2] = 4 * x := by
  change (x <<< 2) % 2 ^ 32 = _
  rw [Nat.shiftLeft_eq]; omega

/-- A store of one word of an array in the region. -/
theorem Go.stWord {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {n pc m : Nat} {b : Regs} {T : Tree} {R D : Words} {σ : Nat} (h : Setup k d) (x : Arr) (i : Nat) {addr v u : Nat} {w : Win} {a y : Src Reg}
    (hp : Nat.blt pc 2919 = true) (hc : line pc = (none, .st .weak w 4 a [y])) (ha : opd b a = some addr) (hv : opd b y = some v)
    (hx : x.addr k ≠ 0) (hi : i < x.len k) (haddr : x.addr k + 4 * i < 2 ^ 64 → addr = x.addr k + 4 * i) (hu : v % 2 ^ 32 = u) (hR : R (word k x i) u)
    (cont : Go k d t cw n (pc + 1) m b (.free σ R (fun f w => D f w ∨ (f = word k x i ∧ w = u)) T)) (hw : w = .sp .global ∨ w = .generic := by simp) : Go k d t cw (n + 1) pc m b (.free σ R D T) :=
  .stFree h hp hc ha (vs := [v]) (by simp [vals, hv]) (by rw [List.length_singleton, Env.elems_one, show (env k d t).bytes w 4 4 addr = some (word k x i) from by rcases hw with rfl | rfl; exacts [h.wordAt t hx hi haddr, h.wordGen t hx hi haddr]]; rfl) (by subst hu; simpa using hR) (by subst hu; simp) cont

theorem a_add4 {a i : Nat} (h : a + 4 * i < 2 ^ 64) : AluOp.apply (.add 64) [a, 4 * i] = a + 4 * i := Nat.mod_eq_of_lt h

theorem bytes_parts {L : Type} {e : Env Reg L} {w : Win} {al n a : Nat} {fp : List L} (h : e.bytes w al n a = some fp) :
    (e.locate w al a).isSome ∧ (List.range n).mapM (fun j => e.locate w 1 (a + j)) = some fp := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, hg, h⟩ := h
  split at hg
  · exact ⟨by assumption, h⟩
  · cases hg

/-- Four words of an array at a multiple of 16 bytes. -/
theorem Setup.quadAt {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k) {x : Arr} (hx : x.addr k ≠ 0) {i a : Nat} (hi : i + 4 ≤ x.len k)
    (ha : x.addr k + 4 * i < 2 ^ 64 → a = x.addr k + 4 * i) (h16 : a % 16 = 0) :
    (env k d t).elems (.sp .global) 4 4 a = some [word k x i, word k x (i + 1), word k x (i + 2), word k x (i + 3)] := by
  have hl := h.addr_le hx
  obtain ⟨hd, hb⟩ := h.host.arrays x hx
  obtain rfl := ha (by omega)
  have g := (bytes_parts (h.global t hb (a := x.addr k + 4 * i) (w := 16) (by omega) (by omega) (by decide) h16)).1
  simp only [Env.elems, show 4 * 4 = 16 by rfl, g, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine (mapM_some (g := fun j => word k x (i + j)) fun j hj => ?_)
  rw [List.mem_range] at hj
  exact (bytes_parts (h.wordAt t hx (i := i + j) (a := x.addr k + 4 * i + j * 4) (by omega) (fun _ => by omega))).2

theorem a_shl64 {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.shl 64) [x, 2] = 4 * x := by
  change (x <<< 2) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq]; omega
theorem a_cvts {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.cvt 64 32 true) [x] = x := by
  change ofInt 64 (toInt 32 x) = _
  rw [toInt_small hx]; unfold ofInt; omega
theorem and_pow (x j : Nat) {w : Nat} (h : j ≤ w) : AluOp.apply (.and w) [x, 2 ^ j - 1] = x % 2 ^ j := by
  change (x &&& (2 ^ j - 1)) % 2 ^ w = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) h))
theorem and_high {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, 4294967280] = 16 * (x / 16) := by
  change (x &&& 4294967280) % 2 ^ 32 = _
  have : (4294967280 : Nat) = (2 ^ 28 - 1) <<< 4 := by decide
  have e : x &&& 4294967280 = ((x >>> 4) &&& (2 ^ 28 - 1)) <<< 4 := by
    rw [this]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : 4 ≤ i
    · simp [hi]
    · simp [hi]
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

end Lachesis.Llama4RoutingNext
