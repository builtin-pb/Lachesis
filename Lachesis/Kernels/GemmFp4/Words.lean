import Kernels.GemmFp4.Legs
import Kernels.GemmFp4.Numbers

/-! # The words a role renames

The symbolic runs give long computed words short names (`Role.cut`): the steps, the tiles, a turn's tile and half tile. Each
name's number (`rho`) is what the words compute. -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation)
open Flow.Term

theorem on_eq (x y : Nat) : Cmp.on .eq 32 false x y = decide (x % 2^32 = y % 2^32) := by
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq,decide_eq_true_eq]; omega
theorem on_ne (x y : Nat) : Cmp.on .ne 32 false x y = decide (x % 2^32 ≠ y % 2^32) := by
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne,decide_eq_true_eq]; omega
theorem on_signed (c : Cmp) {x y : Nat} : Cmp.on c 32 true x y = c.test (toInt 32 x) (toInt 32 y) := rfl
theorem flip0 (x : Nat) : (x % 2 ^^^ 0) % 2^32 = x % 2 := by simp; omega
theorem flip1 (x : Nat) : (x % 2 ^^^ 1) % 2^32 = (x + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp <;> omega
theorem pick (p : Prop) [Decidable p] (a b : Nat) : (if (if p then 1 else 0) = 0 then b else a) = if p then a else b := by
  by_cases h : p <;> simp [h]
theorem toInt_small {x : Nat} (h : x < 2^31) : toInt 32 x = x := by unfold toInt; omega

section
variable (ℓ : KLaunch) (rank w tid z i k : Nat)
theorem at_w : rho ℓ rank w tid z i k V.w = tid / 32 := by delta rho; rfl
theorem at_steps : rho ℓ rank w tid z i k V.steps = steps ℓ := by delta rho; rfl
theorem at_at : rho ℓ rank w tid z i k V.at_ = tileOf ℓ z i := by delta rho; rfl
theorem at_next : rho ℓ rank w tid z i k V.next = tileOf ℓ z (i+1) := by delta rho; rfl
theorem at_row : rho ℓ rank w tid z i k V.row = 2 * (tileOf ℓ z i % high ℓ) + rank := by delta rho; rfl
theorem at_col : rho ℓ rank w tid z i k V.col = tileOf ℓ z i / high ℓ % wide ℓ := by delta rho; rfl
theorem at_row' : rho ℓ rank w tid z i k V.row' = 2 * (tileOf ℓ z (i+1) % high ℓ) + rank := by delta rho; rfl
theorem at_col' : rho ℓ rank w tid z i k V.col' = tileOf ℓ z (i+1) / high ℓ % wide ℓ := by delta rho; rfl
theorem at_k : rho ℓ rank w tid z i k V.k = k := by delta rho; rfl
theorem at_s : rho ℓ rank w tid z i k V.s = if w < 4 then k % 4 else (i * steps ℓ + k) % 5 := by delta rho; rfl
theorem at_p : rho ℓ rank w tid z i k V.p = (i * steps ℓ + k) / 5 % 2 := by delta rho; rfl
theorem at_p' : rho ℓ rank w tid z i k V.p' = ((i * steps ℓ + k) / 5 + 1) % 2 := by delta rho; rfl
theorem at_u : rho ℓ rank w tid z i k V.u = i % 2 := by delta rho; rfl
theorem at_v : rho ℓ rank w tid z i k V.v = (i + 1) % 2 := by delta rho; rfl
theorem at_acc : rho ℓ rank w tid z i k V.acc = min k 1 := by delta rho; rfl
theorem at_left : rho ℓ rank w tid z i k V.left = 7 - k := by delta rho; rfl
theorem at_past : rho ℓ rank w tid z i k V.past = (k + 4294967288) % 4294967296 := by simp only [rho]
theorem at_t : rho ℓ rank w tid z i k V.t = if k < 2 then i % 2 else (i + 1) % 2 := by delta rho; rfl
end

/-- Words of a symbolic run in plain arithmetic. -/
macro "words" : tactic => `(tactic| (
  simp only [Term.eval,at_w,at_steps,at_at,at_next,at_row,at_col,at_row',at_col',at_k,at_s,at_p,at_p',at_u,at_v,at_acc,at_left,
    at_past,at_t,AluOp.apply,pick,on_eq,on_ne,on_signed,Cmp.test,decide_eq_true_eq,ite_true,ite_false,reduceIte,
    Bool.not_eq_true,Nat.reduceLT,Nat.reduceEqDiff,OfNat.ofNat_ne_zero,OfNat.zero_ne_ofNat,reduceCtorEq,Nat.add_mul,Nat.one_mul]
  try simp only [flip0,flip1]
  first
  | done
  | omega
  | (split_ifs <;> (try simp only [flip0,flip1]) <;> omega)))

/-- `x / 2^k` rounded up, by the shifts of a signed division. -/
def ceilT (x : Term) (k : Nat) : Term :=
  let y := if k = 1 then .binary (.shr 32 false) x (.lit 31) else .binary (.shr 32 false) (.binary (.shr 32 true) x (.lit 31)) (.lit (32-k))
  .binary (.add 32) (.binary (.shr 32 true) (.binary (.add 32) x y) (.lit k)) (.ternary .selp (.lit 1) (.lit 0)
    (.binary (.and 1) (.binary (.setp .gt 32 true) x (.lit 4294967295)) (.binary (.setp .ne 32 false) x
      (.binary (.and 32) (.binary (.add 32) x y) (.lit (2^32-2^k))))))

/-- `n / d` from the divider's multiplier and shifts; `h` is the high word of the multiplier times `n`. -/
def quotT (h n a b : Term) : Term :=
  .binary (.shr 32 false) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.sub 32) n h) a) h) b

def restT (n q d : Term) : Term := .binary (.sub 32) n (.binary (.mulLo 32) q d)

/-- The tile of columns and the half tile of rows of tile `n`, its row of tiles being `q`. -/
def colT (q : Term) : Term := restT q (quotT (.binary (.mulHi 32 false) q (.var V.m2)) q (.var V.a2) (.var V.b2)) (.var V.d2)
def rowT (rank : Nat) (n q : Term) : Term := .binary (.or 32) (.binary (.shl 32) (restT n q (.var V.d1)) (.lit 1)) (.lit rank)

def validT (n : Term) : Term := .ternary .selp (.lit 1) (.lit 0) (.binary (.setp .gt 32 true) (.var V.all) n)

/-- What a head renames, in the CTA of rank `rank`. -/
def headNames (r : Role) : List (Term × Term) :=
  let at_ : Term := .var V.at_
  let q := quotT (.binary (.mulHi 32 false) (.var V.m1) at_) at_ (.var V.a1) (.var V.b1)
  [(.unary .mov (.var V.tid),.var V.tid),(.binary (.shr 32 false) (.var V.tid) (.lit 5),r.warp),
   (ceilT (.var V.K) 8,.var V.steps),(.unary .mov (.var V.z),at_),
   (.binary (.mulLo 32) (ceilT (.var V.tm) 1) (.var V.tn),.var V.all),
   (.unary (.cvt 32 16 false) (.var V.a1),.var V.a1),(.unary (.cvt 32 16 false) (.var V.b1),.var V.b1),
   (.unary (.cvt 32 16 false) (.var V.a2),.var V.a2),(.unary (.cvt 32 16 false) (.var V.b2),.var V.b2),
   (colT q,.var V.col),(rowT r.rank at_ q,.var V.row),(validT at_,.lit 1),(.unary .mov (.var V.C),.var V.C),
   (.binary (.shr 32 false) (.binary (.mulLo 32) (.lit 2) (.unary .mov (.var V.C))) (.lit 1),.var V.C)]

/-- What the end of a turn renames; `last`: of the last turn. -/
def turnNames (r : Role) (last : Bool) : List (Term × Term) :=
  let n : Term := .var V.next
  let q := quotT (.binary (.mulHi 32 false) n (.var V.m1)) n (.var V.a1) (.var V.b1)
  [(.binary (.add 32) (.var V.at_) (.binary (.shr 32 false) (.binary (.mulLo 32) (.lit 2) (.var V.C)) (.lit 1)),n),
   (.binary (.add 32) (.var V.at_) (.var V.C),n),(colT q,.var V.col'),(rowT r.rank n q,.var V.row'),
   (validT n,.lit (!last).toNat)]

/-- The numbers' ranges: what the words' arithmetic needs of a launch and a thread. -/
structure Ranges (ℓ : KLaunch) (r : Role) (tid z : Nat) : Prop where
  hK : 0 < K ℓ ∧ K ℓ < 2^31
  hM : 512 < M ℓ ∧ M ℓ < 2^31
  hN : 0 < N ℓ ∧ N ℓ < 2^31
  few : count ℓ < 2^24
  crowds : crowd ℓ < 2^17
  place : z < crowd ℓ ∧ z < count ℓ
  thread : tid < 192
  role : r.Ok
  own : if r.w = 1 then 1 ≤ tid / 32 ∧ tid / 32 ≤ 3 else tid / 32 = r.w

variable {ℓ : KLaunch} {r : Role} {tid z i k : Nat}

theorem shr {x k : Nat} (hk : k < 32) : (AluOp.shr 32 false).apply [x,k] = x % 2^32 / 2^k := by
  change (x % 2^32) >>> Nat.min (k % 2^32) 32 = _
  rw [Nat.shiftRight_eq_div_pow,show Nat.min (k % 2^32) 32 = k by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left hk.le]

theorem sar {x k : Nat} (hx : x < 2^31) (hk : k ≤ 32) : (AluOp.shr 32 true).apply [x,k] = x / 2^k := by
  have := Nat.div_le_self x (2^k)
  simp only [AluOp.apply,ite_true,toInt_small hx,show Nat.min (k % 2^32) 32 = k by
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left hk]
  rw [show ((x:Int) / 2^k) = ((x / 2^k : Nat) : Int) by push_cast; rfl]
  generalize x / 2^k = q at this ⊢
  unfold ofInt; omega

/-- Rounding up through the signed division's words. -/
theorem ceil_eval {ρ : Valuation} {x : Term} {n j : Nat} (hx : x.eval ρ = n) (hn : n < 2^31) (hj : j = 1 ∨ j = 8) :
    (ceilT x j).eval ρ = (n + 2^j - 1) / 2^j := by
  have mask : ∀ m < 2^31, m &&& (2^32 - 2^j) = m / 2^j * 2^j := by
    intro m hm
    have : 2^32 - 2^j = (2^32 - 1) ^^^ (2^j - 1) := by rcases hj with rfl | rfl <;> rfl
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and,this,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,Nat.mul_comm,
      Nat.testBit_two_pow_mul,Nat.testBit_div_two_pow]
    by_cases h : j ≤ b
    · by_cases h' : b < 32
      · simp [h,h',show ¬b < j by omega,Nat.sub_add_cancel h]
      · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega) : 2^31 ≤ 2^b))]
        simp [show ¬b < 32 by omega,h,Nat.sub_add_cancel h,
          Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega) : 2^31 ≤ 2^b))]
    · simp [h,show b < 32 by omega,show b < j by omega]
  have sign : (AluOp.shr 32 true).apply [n,31] = 0 := by rw [sar hn (by decide)]; omega
  have y : (if j = 1 then .binary (.shr 32 false) x (.lit 31) else .binary (.shr 32 false) (.binary (.shr 32 true) x (.lit 31))
      (.lit (32-j)) : Term).eval ρ = 0 := by
    rcases hj with rfl | rfl <;> simp only [reduceIte,Term.eval,hx,sign,Nat.reduceEqDiff]
    · rw [shr (by decide)]; omega
    · rw [shr (by decide),Nat.zero_mod,Nat.zero_div]
  have pos : (AluOp.setp .gt 32 true).apply [n,4294967295] = 1 := by
    simp only [AluOp.apply,on_signed,Cmp.test,toInt_small hn,show toInt 32 4294967295 = -1 by decide,decide_eq_true_eq]
    exact ite_eq_left (by omega)
  have add : (AluOp.add 32).apply [n,0] = n := by simp only [AluOp.apply]; omega
  have m : (AluOp.and 32).apply [n,2^32-2^j] = n / 2^j * 2^j := by
    simp only [AluOp.apply,mask n hn]; have := Nat.div_mul_le_self n (2^j); omega
  have ne : (AluOp.setp .ne 32 false).apply [n,n / 2^j * 2^j] = if n % 2^j = 0 then 0 else 1 := by
    have := Nat.div_mul_le_self n (2^j)
    have := Nat.div_add_mod' n (2^j)
    simp only [AluOp.apply,on_ne,decide_eq_true_eq]
    split_ifs <;> omega
  simp only [ceilT,Term.eval,hx,y,add,sar hn (show j ≤ 32 by omega),m,ne,pos]
  have : 0 < 2^j := by positivity
  rcases hj with rfl | rfl <;> simp only [AluOp.apply] <;> split_ifs <;> simp at * <;> omega

/-- The divider's words divide. -/
theorem quot_eval {ρ : Valuation} {h n a b : Term} {x d : Nat} (hn : n.eval ρ = x) (hx : x < 2^32) (pos : 0 < d) (hd : d ≤ 2^31)
    (hh : h.eval ρ = (divider d).1 * x / 2^32) (ha : a.eval ρ = (divider d).2.1) (hb : b.eval ρ = (divider d).2.2) :
    (quotT h n a b).eval ρ = x / d := by
  obtain ⟨eq,le,-⟩ := divided pos hx hd
  have lg : Nat.clog 2 d ≤ 31 := (Nat.clog_le_iff_le_pow (by decide)).mpr hd
  have la : (divider d).2.1 < 32 := by rw [divider]; dsimp only; omega
  have lb : (divider d).2.2 < 32 := by rw [divider]; dsimp only; omega
  generalize (divider d).2.1 = u at *
  generalize (divider d).2.2 = v at *
  generalize (divider d).1 * x / 2^32 = m at *
  have le' : (x - m) / 2^u ≤ x - m := Nat.div_le_self _ _
  have sub : (AluOp.sub 32).apply [x,m] = x - m := by simp only [AluOp.apply]; unfold ofInt; omega
  have one : (AluOp.shr 32 false).apply [x-m,u] = (x-m) / 2^u := by rw [shr la,Nat.mod_eq_of_lt (by omega)]
  have add : (AluOp.add 32).apply [(x-m) / 2^u,m] = (x-m) / 2^u + m := by
    simp only [AluOp.apply]; exact Nat.mod_eq_of_lt (by omega)
  simp only [quotT,Term.eval,hn,hh,ha,hb,sub,one,add]
  rw [shr lb,Nat.mod_eq_of_lt (by omega)]
  exact eq

theorem high_word {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) : ofInt 32 (product 32 false x y / 2^32) = x * y / 2^32 := by
  have : x * y / 2^32 < 2^32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)
  simp only [product,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  unfold ofInt; omega

theorem rest_eval {ρ : Valuation} {n q d : Term} {x y : Nat} (hn : n.eval ρ = x) (hx : x < 2^32) (hq : q.eval ρ = x / y)
    (hd : d.eval ρ = y) : (restT n q d).eval ρ = x % y := by
  have eq := Nat.div_add_mod x y
  have le : x / y * y ≤ x := Nat.div_mul_le_self _ _
  rw [Nat.mul_comm] at eq
  simp only [restT,Term.eval,AluOp.apply,hn,hq,hd,Nat.mod_eq_of_lt (le.trans_lt hx)]
  generalize x / y * y = q at *
  generalize x % y = r at *
  unfold ofInt; omega

/-! ## What the names stand for -/

namespace Ranges
variable (h : Ranges ℓ r tid z)
include h

theorem high : 0 < high ℓ ∧ high ℓ ≤ 2^23 := by have := h.hM; unfold GemmFp4.high tiles; omega
theorem wide : 0 < wide ℓ ∧ wide ℓ ≤ 2^23 := by have := h.hN; unfold GemmFp4.wide tiles; omega
theorem steps : 0 < steps ℓ ∧ steps ℓ ≤ 2^23 := by have := h.hK; unfold GemmFp4.steps tiles; omega

/-- The two dividers' quotients. -/
theorem quotients {k : Nat} {n x q : Term} {t : Nat} (hx : n.eval (rho ℓ r.rank r.w tid z i k) = t) (small : t < 2^31)
    (hh : x.eval (rho ℓ r.rank r.w tid z i k) = (divider (GemmFp4.high ℓ)).1 * t / 2^32) (hq : q = quotT x n (.var V.a1) (.var V.b1)) :
    q.eval (rho ℓ r.rank r.w tid z i k) = t / GemmFp4.high ℓ ∧
      (quotT (.binary (.mulHi 32 false) q (.var V.m2)) q (.var V.a2) (.var V.b2)).eval (rho ℓ r.rank r.w tid z i k) = t / GemmFp4.high ℓ / GemmFp4.wide ℓ := by
  obtain ⟨h0,h1⟩ := h.high
  obtain ⟨w0,w1⟩ := h.wide
  have first : q.eval (rho ℓ r.rank r.w tid z i k) = t / GemmFp4.high ℓ := by
    rw [hq]; exact quot_eval hx (by omega) h0 (by omega) hh rfl rfl
  have less : t / GemmFp4.high ℓ ≤ t := Nat.div_le_self _ _
  obtain ⟨-,-,m2⟩ := divided w0 (show t / GemmFp4.high ℓ < 2^32 by omega) (by omega)
  refine ⟨first,quot_eval first (by omega) w0 (by omega) ?_ rfl rfl⟩
  simp only [Term.eval,first]
  change ofInt 32 (product 32 false _ (divider (GemmFp4.wide ℓ)).1 / 2^32) = _
  rw [high_word (by omega) (show (divider (GemmFp4.wide ℓ)).1 < 2^32 from m2),Nat.mul_comm]

/-- The tile's row and column, from the words of the two dividers. -/
theorem tile {k : Nat} {n x q : Term} {t : Nat} (hx : n.eval (rho ℓ r.rank r.w tid z i k) = t) (small : t < 2^31)
    (hh : x.eval (rho ℓ r.rank r.w tid z i k) = (divider (GemmFp4.high ℓ)).1 * t / 2^32)
    (hq : q = quotT x n (.var V.a1) (.var V.b1)) :
    (colT q).eval (rho ℓ r.rank r.w tid z i k) = t / GemmFp4.high ℓ % GemmFp4.wide ℓ ∧
      (rowT r.rank n q).eval (rho ℓ r.rank r.w tid z i k) = 2 * (t % GemmFp4.high ℓ) + r.rank := by
  obtain ⟨first,second⟩ := h.quotients hx small hh hq
  have less : t / GemmFp4.high ℓ ≤ t := Nat.div_le_self _ _
  refine ⟨rest_eval first (by omega) second rfl,?_⟩
  have rest := rest_eval (n := n) (d := .var V.d1) hx (by omega) first rfl
  have lt := Nat.mod_lt t h.high.1
  have := h.high.2; have hr := h.role.1
  simp only [rowT,Term.eval,rest,AluOp.apply]
  rw [show Nat.min (1 % 2^32) 32 = 1 by decide,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show t % GemmFp4.high ℓ * 2^1 < 2^32 by omega),
    show t % GemmFp4.high ℓ * 2^1 = 2^1 * (t % GemmFp4.high ℓ) by omega,← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem head_names : ∀ p ∈ headNames r, p.1.eval (rho ℓ r.rank r.w tid z 0 0) = p.2.eval (rho ℓ r.rank r.w tid z 0 0) := by
  obtain ⟨h0,h1⟩ := h.high
  obtain ⟨w0,w1⟩ := h.wide
  have hz := h.place
  have few := h.few
  have cr := h.crowds
  have at0 : tileOf ℓ z 0 = z := by simp [tileOf]
  have shifts (d : Nat) (hd : d ≤ 2^23) : (divider d).2.1 < 32 ∧ (divider d).2.2 < 32 := by
    have lg : Nat.clog 2 d ≤ 31 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    rw [divider]; dsimp only; omega
  have s1 := shifts _ h1
  have s2 := shifts _ w1
  have m1 := (divided h0 (show z < 2^32 by omega) (by omega)).2.2
  have tile := h.tile (i := 0) (k := 0) (n := .var V.at_) (x := .binary (.mulHi 32 false) (.var V.m1) (.var V.at_)) at0 (by omega) (by
    simp only [Term.eval,AluOp.apply,rho,at0]; exact high_word m1 (by omega)) rfl
  simp only [headNames,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · have := h.thread
    have own := h.own
    simp only [Term.eval,shr (show 5 < 32 by decide),Role.warp]
    split at own
    · rename_i e; rw [ite_eq_left e]; simp only [Term.eval,rho]; omega
    · rename_i e; rw [ite_eq_right e]; simp only [Term.eval,rho]; omega
  · rw [ceil_eval (n := K ℓ) rfl h.hK.2 (.inr rfl)]; rfl
  · simp only [Term.eval,AluOp.apply,rho,at0]
  · have tm := h.hM
    simp only [Term.eval]
    rw [ceil_eval (n := tiles (M ℓ) 128) rfl (by unfold tiles; omega) (.inl rfl)]
    simp only [rho,AluOp.apply]
    rw [show (tiles (M ℓ) 128 + 2^1 - 1) / 2^1 = GemmFp4.high ℓ by unfold GemmFp4.high tiles; omega]
    exact Nat.mod_eq_of_lt (lt_trans (show count ℓ < 2^24 from few) (by decide))
  iterate 4 · simp only [Term.eval,AluOp.apply,rho]; norm_num; omega
  · rw [tile.1]; simp only [Term.eval,rho,at0]
  · rw [tile.2]; simp only [Term.eval,rho,at0]
  · simp only [validT,Term.eval,AluOp.apply,rho,at0,on_signed,Cmp.test,toInt_small (show count ℓ < 2^31 by omega),
      toInt_small (show z < 2^31 by omega),pick,decide_eq_true_eq]
    exact ite_eq_left (by omega)
  · simp only [Term.eval,shr (show 1 < 32 by decide)]; simp only [AluOp.apply,rho]; omega

theorem turn_names (hi : tileOf ℓ z i < count ℓ) (last : Bool) (hl : last = decide (count ℓ ≤ tileOf ℓ z (i+1))) {k : Nat} :
    ∀ p ∈ turnNames r last, p.1.eval (rho ℓ r.rank r.w tid z i k) = p.2.eval (rho ℓ r.rank r.w tid z i k) := by
  obtain ⟨h0,h1⟩ := h.high
  have few := h.few
  have cr := h.crowds
  have next : tileOf ℓ z (i+1) = tileOf ℓ z i + crowd ℓ := by simp only [tileOf]; rw [Nat.add_mul]; omega
  have m1 := (divided h0 (show tileOf ℓ z (i+1) < 2^32 by omega) (by omega)).2.2
  have tile := h.tile (i := i) (k := k) (n := .var V.next) (t := tileOf ℓ z (i+1))
    (x := .binary (.mulHi 32 false) (.var V.next) (.var V.m1)) rfl (by omega) (by
    simp only [Term.eval,AluOp.apply,rho]; rw [high_word (by omega) m1,Nat.mul_comm]) rfl
  simp only [turnNames,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,tile.1,tile.2,?_⟩
  · simp only [Term.eval,shr (show 1 < 32 by decide)]; simp only [AluOp.apply,rho]; omega
  · simp only [Term.eval,AluOp.apply,rho]; omega
  · simp only [validT,Term.eval,AluOp.apply,rho,on_signed,Cmp.test,toInt_small (show count ℓ < 2^31 by omega),
      toInt_small (show tileOf ℓ z (i+1) < 2^31 by omega),pick,decide_eq_true_eq]
    subst hl
    by_cases h : count ℓ ≤ tileOf ℓ z (i+1) <;> simp [h]

end Ranges
end Lachesis.GemmFp4
