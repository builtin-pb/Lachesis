import Kernels.GemmFp4.Calls
import Kernels.GemmFp4.Frames

/-! # The calls' numbers are what the words compute -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State)
open Flow.Term

/-- The registers that hold data. -/
def data (s : State) (d : Nat) : Nat := (s.regs d).getD 0

/-- `x / 2`, by the words of a signed division that rounds down. -/
def halfT (sg : Bool) (x : Term) : Term :=
  let y := .binary (.add 32) x (.binary (.shr 32 false) x (.lit 31))
  .binary (.add 32) (.binary (.shr 32 sg) y (.lit 1)) (.ternary .selp (.lit 4294967295) (.lit 0)
    (.binary (.and 1) (.binary (.setp .lt 32 true) x (.lit 0)) (.binary (.setp .ne 32 false) x (.binary (.and 32) y (.lit 4294967294)))))

/-- The same on a number. -/
def halfOf (sg : Bool) (n : Nat) : Nat :=
  (AluOp.add 32).apply [(AluOp.shr 32 sg).apply [(AluOp.add 32).apply [n,(AluOp.shr 32 false).apply [n,31]],1],
    AluOp.selp.apply [4294967295,0,(AluOp.and 1).apply [(AluOp.setp .lt 32 true).apply [n,0],
      (AluOp.setp .ne 32 false).apply [n,(AluOp.and 32).apply [(AluOp.add 32).apply [n,(AluOp.shr 32 false).apply [n,31]],4294967294]]]]]

theorem half_eval {ρ : Valuation} {x : Term} {n : Nat} {sg : Bool} (hx : x.eval ρ = n) (hn : n < 2^31) : (halfT sg x).eval ρ = n / 2 := by
  have sign : (AluOp.shr 32 false).apply [n,31] = 0 := by rw [shr (by decide)]; omega
  have add : (AluOp.add 32).apply [n,0] = n := by simp only [AluOp.apply]; omega
  have neg : (AluOp.setp .lt 32 true).apply [n,0] = 0 := by
    simp only [AluOp.apply,on_signed,Cmp.test,toInt_small hn,show toInt 32 0 = 0 by decide,decide_eq_true_eq]
    exact ite_eq_right (by omega)
  have by2 : (AluOp.shr 32 sg).apply [n,1] = n / 2 := by
    cases sg
    · rw [shr (by decide)]; omega
    · rw [sar hn (by decide),pow_one]
  have none (v : Nat) : (AluOp.and 1).apply [0,v] = 0 := by simp [AluOp.apply]
  simp only [halfT,Term.eval,hx,sign,add,neg,by2,none]
  simp only [AluOp.apply,ite_true]; omega

variable {ℓ : KLaunch} {r : Role} {tid z i k : Nat}

/-- The last shuffles say whether another turn follows. -/
def closes (last : Bool) : Nat × Instr Term → Bool
  | (332,j) | (632,j) | (864,j) => match j with
    | .shfl _ _ _ (.reg (.lit v)) .. => v == (!last).toNat
    | _ => false
  | _ => true

/-- Everything `call` needs of the numbers. -/
structure Fits (ℓ : KLaunch) (r : Role) (tid z i k : Nat) (last : Bool) (p : Nat × Instr Term) : Prop where
  ranges : Ranges ℓ r tid z
  tile : tileOf ℓ z i < 2^25
  ends : last = decide (count ℓ ≤ tileOf ℓ z (i+1))
  closes : closes last p = true
  step : k ≤ r.bodies ℓ

theorem shl {x k : Nat} (hk : k ≤ 32) : (AluOp.shl 32).apply [x,k] = x * 2^k % 2^32 := by
  simp only [AluOp.apply]
  rw [show Nat.min (k % 2^32) 32 = k by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left hk,Nat.shiftLeft_eq]

/-- An offset is a sum. -/
theorem disp_nat {ρ : Valuation} {x : Term} {n : Nat} : (Term.disp x 32 (Int.ofNat n)).eval ρ = (x.eval ρ + n) % 2^32 := by
  simp only [Term.eval,Int.ofNat_eq_natCast]; unfold ofInt; omega

/-- One step round the ring, and the lap's parity. -/
theorem round (m : Nat) : (AluOp.selp).apply [0,(AluOp.add 32).apply [m % 5,1],(AluOp.setp .eq 32 false).apply [(AluOp.add 32).apply [m % 5,1],5]] =
    (m + 1) % 5 := by
  simp only [AluOp.apply,pick,on_eq,decide_eq_true_eq]; split_ifs <;> omega

theorem lap (m : Nat) : (AluOp.xor 32).apply [(m / 5 + 1) % 2,(AluOp.selp).apply [1,0,(AluOp.setp .eq 32 false).apply
    [(AluOp.add 32).apply [m % 5,1],5]]] = ((m + 1) / 5 + 1) % 2 := by
  simp only [AluOp.apply,pick,on_eq,decide_eq_true_eq]
  split_ifs
  · rw [flip1]; omega
  · rw [flip0]; omega

/-- The numbers a call's operands are made of. -/
structure Sizes (ℓ : KLaunch) (r : Role) (tid z i k : Nat) (last : Bool) (p : Nat × Instr Term) : Prop where
  half : ∀ sg, halfOf sg (2 * (tileOf ℓ z i % GemmFp4.high ℓ) + r.rank) = tileOf ℓ z i % GemmFp4.high ℓ
  row : tileOf ℓ z i % GemmFp4.high ℓ < 2^23
  col : tileOf ℓ z i / GemmFp4.high ℓ % GemmFp4.wide ℓ < 2^23
  quot : (quotT (.binary (.mulHi 32 false) (quotT (.binary (.mulHi 32 false) (.var V.m1) (.var V.at_)) (.var V.at_) (.var V.a1) (.var V.b1))
      (.var V.m2)) (quotT (.binary (.mulHi 32 false) (.var V.m1) (.var V.at_)) (.var V.at_) (.var V.a1) (.var V.b1)) (.var V.a2)
      (.var V.b2)).eval (rho ℓ r.rank r.w tid z i k) = tileOf ℓ z i / GemmFp4.high ℓ / GemmFp4.wide ℓ
  next : (quotT (.binary (.mulHi 32 false) (quotT (.binary (.mulHi 32 false) (.var V.next) (.var V.m1)) (.var V.next) (.var V.a1) (.var V.b1))
      (.var V.m2)) (quotT (.binary (.mulHi 32 false) (.var V.next) (.var V.m1)) (.var V.next) (.var V.a1) (.var V.b1)) (.var V.a2)
      (.var V.b2)).eval (rho ℓ r.rank r.w tid z i k) = tileOf ℓ z (i+1) / GemmFp4.high ℓ / GemmFp4.wide ℓ
  alpha : (Term.disp (.var V.alpha) 64 (Int.ofNat 0)).eval (rho ℓ r.rank r.w tid z i k) = alpha ℓ
  own : if r.w = 1 then 1 ≤ tid / 32 ∧ tid / 32 ≤ 3 else tid / 32 = r.w
  steps : 0 < steps ℓ ∧ steps ℓ ≤ 2^23
  step : k ≤ r.bodies ℓ

theorem Fits.sizes {last : Bool} {p : Nat × Instr Term} (h : Fits ℓ r tid z i k last p) : Sizes ℓ r tid z i k last p := by
  obtain ⟨h0,h1⟩ := h.ranges.high
  obtain ⟨w0,w1⟩ := h.ranges.wide
  have row := Nat.mod_lt (tileOf ℓ z i) h0
  have col := Nat.mod_lt (tileOf ℓ z i / GemmFp4.high ℓ) w0
  have hr := h.ranges.role.1
  have cr := h.ranges.crowds
  have small := h.tile
  have next : tileOf ℓ z (i+1) = tileOf ℓ z i + crowd ℓ := by simp only [tileOf]; rw [Nat.add_mul]; omega
  have m1 := (divided h0 (show tileOf ℓ z i < 2^32 by omega) (by omega)).2.2
  refine ⟨fun sg => ?_,by omega,by omega,?_,?_,?_,h.ranges.own,h.ranges.steps,h.step⟩
  · have small' : 2 * (tileOf ℓ z i % GemmFp4.high ℓ) + r.rank < 2^31 := by omega
    have eq : (2 * (tileOf ℓ z i % GemmFp4.high ℓ) + r.rank) / 2 = tileOf ℓ z i % GemmFp4.high ℓ := by omega
    generalize 2 * (tileOf ℓ z i % GemmFp4.high ℓ) + r.rank = n at small' eq ⊢
    exact (half_eval (ρ := fun _ => n) (x := .var 0) (sg := sg) (n := n) rfl small').trans eq
  · refine (h.ranges.quotients (t := tileOf ℓ z i) rfl (by omega) ?_ rfl).2
    simp only [Term.eval,AluOp.apply,rho]; exact high_word m1 (by omega)
  · refine (h.ranges.quotients (t := tileOf ℓ z (i+1)) rfl (by omega) ?_ rfl).2
    simp only [Term.eval,AluOp.apply,rho]; rw [high_word (by omega) m1,Nat.mul_comm]
  · have : GemmFp4.alpha ℓ < 2^64 := Nat.mod_lt _ (by decide)
    change ofInt 64 ((GemmFp4.alpha ℓ : Int) + 0) = _
    unfold ofInt; omega

theorem eval_lit {ρ : Valuation} (n : Nat) : (Term.lit n).eval ρ = n := rfl

/-- The two sides of a call, operand by operand. -/
macro "operands" : tactic => `(tactic| (
  frames
  simp only [Option.some.injEq,Instr.shfl.injEq,Instr.waitLoop.injEq,Instr.arrive.injEq,Instr.cpBulk.injEq,Instr.policy.injEq,
    Instr.commit.injEq,Instr.mbInit.injEq,Instr.ld.injEq,Instr.st.injEq,Instr.mma.injEq,Instr.tcCp.injEq,Instr.tcLd.injEq,Instr.mapa.injEq,
    Instr.alloc.injEq,Src.imm.injEq,Span.tile.injEq,List.cons.injEq,Prod.mk.injEq,true_and,and_true,and_self,eval_lit]))

/-- An operand's words, in plain arithmetic. -/
macro "number" h:term : tactic => `(tactic| (
  obtain ⟨half,row,col,_,_,_,own,⟨s0,s1⟩,step⟩ := ($h).sizes
  have h1 := half true
  have h2 := half false
  unfold halfOf at h1 h2
  try dsimp only at h1
  try dsimp only at h2
  try dsimp only at row
  try dsimp only at col
  simp only [Role.bodies,Nat.reduceLT,ite_true,ite_false] at step
  try simp only [disp_nat]
  try simp only [Term.eval]
  try simp only [at_row]
  try simp only [h1,h2]
  try simp only [at_w,at_steps,at_at,at_next,at_row,at_col,at_row',at_col',at_k,at_s,at_p,at_p',at_u,at_v,
    at_acc,at_left,at_past,at_t,place,full',empty',stagedAt,bufA,bufB,bufSA,bufSB,descOf,strip,
    shl (show 1 ≤ 32 by decide),shl (show 2 ≤ 32 by decide),shl (show 3 ≤ 32 by decide),shl (show 5 ≤ 32 by decide),
    shl (show 7 ≤ 32 by decide),shl (show 8 ≤ 32 by decide),shl (show 10 ≤ 32 by decide),shl (show 11 ≤ 32 by decide),
    shl (show 12 ≤ 32 by decide),shl (show 13 ≤ 32 by decide),shl (show 14 ≤ 32 by decide),shl (show 21 ≤ 32 by decide),Nat.reduceLT,Nat.reduceEqDiff,ite_true,ite_false]
  try simp only [round,lap]
  try simp only [AluOp.apply,ofInt,cat,Int.ofNat_eq_natCast]
  first
  | done
  | omega
  | (simp only [accFull,accEmpty,paired,hand])
  | (simp only [flip1]; omega)
  | (simp only [pick,on_eq,decide_eq_true_eq]; split_ifs <;> omega)
  | (split_ifs <;> omega)))

theorem Fits.more {last : Bool} {p : Nat × Instr Term} (h : Fits ℓ r tid z i k last p) :
    (if tileOf ℓ z (i+1) < count ℓ then 1 else 0) = (!last).toNat := by
  rw [h.ends]; by_cases c : count ℓ ≤ tileOf ℓ z (i+1)
  · rw [ite_eq_right (by omega),decide_eq_true c]; rfl
  · rw [ite_eq_left (by omega),decide_eq_false c]; rfl

/-- The MMA's `FULL` of a stage, as the loaders of both CTAs address it: `r` is the loader's rank, `b` its array's start. -/
theorem told {ℓ : KLaunch} {rank tid z i k r b : Nat} (hb : b = r * 16777216 + 1024) (hr : r < 2) :
    (Term.disp (.binary (.and 32) (.binary (.add 32) (.lit b) (.binary (.shl 32) (.var V.s) (.lit 3))) (.lit 4278190072)) 32 (Int.ofNat 0)).eval
      (rho ℓ rank 5 tid z i k) = place 0 (full' ((i * steps ℓ + k) % 5)) := by
  have all : ∀ s < 5, ∀ r < 2, ((r * 16777216 + 1024 + s * 2^3 % 2^32) % 2^32 &&& 4278190072) % 2^32 = 1024 + 8 * s := by decide
  subst hb
  simp only [Term.eval,shl (show 3 ≤ 32 by decide),at_s,Nat.reduceLT,ite_false]
  simp only [AluOp.apply]
  rw [all _ (Nat.mod_lt _ (by decide)) _ hr]
  unfold ofInt place full'; simp only [Int.ofNat_eq_natCast]; omega

private theorem swizzle : ∀ rank < 2, ∀ tid < 128, ∀ j < 4,
    (((rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j) / 2^3 &&& 48) ^^^ (rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j)) =
      rank * 16777216 + 2048 + 64 * tid + 16 * (j ^^^ (tid / 2 % 4)) := by decide +kernel

private theorem small4 : ∀ j < 4, ∀ t < 4, j ^^^ t < 4 := by decide

/-- **The swizzled address of four words of row `tid`**, `off` being the row's offset, `b` the buffers' start and `c` the quarter's place. -/
theorem row_eval {off : Term} {tid z i k : Nat} {rank w j b c : Nat} (hb : b = rank * 16777216 + 1024) (hc : c = 1024 + 16 * j) (ht : tid < 128)
    (hr : rank < 2) (hj : j < 4) (hw : w < 4) (ho : off.eval (rho ℓ rank w tid z i k) = 64 * tid) :
    (Term.disp (.binary (.add 32) (.binary (.xor 32) (.binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.add 32) (.lit b) off) (.lit c))
      (.lit 3)) (.lit 48)) (.binary (.add 32) (.binary (.add 32) (.lit b) off) (.lit c))) (.binary (.shl 32) (.var V.s) (.lit 13))) 32 (Int.ofNat 0)).eval
        (rho ℓ rank w tid z i k) = place rank (stagedAt (k % 4) + 64 * tid + 16 * (j ^^^ (tid / 2 % 4))) := by
  subst hb hc
  have sw := swizzle rank hr tid ht j hj
  have lt := small4 j hj (tid / 2 % 4) (Nat.mod_lt _ (by decide))
  have a : (AluOp.add 32).apply [(AluOp.add 32).apply [rank * 16777216 + 1024,64 * tid],1024 + 16 * j] =
      rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j := by simp only [AluOp.apply]; omega
  simp only [Term.eval,ho,a,shr (show 3 < 32 by decide),shl (show 13 ≤ 32 by decide),at_s,ite_eq_left hw]
  rw [Nat.mod_eq_of_lt (show rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j < 2^32 by omega)]
  have m : (AluOp.and 32).apply [(rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j) / 2^3,48] =
      (rank * 16777216 + 1024 + 64 * tid + 1024 + 16 * j) / 2^3 &&& 48 := by
    simp only [AluOp.apply]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (by decide))
  rw [m]
  simp only [AluOp.apply]
  rw [sw]
  unfold place stagedAt ofInt
  simp only [Int.ofNat_eq_natCast]
  have q := Nat.mod_lt k (show 0 < 4 by decide)
  generalize k % 4 = q at *
  generalize j ^^^ (tid / 2 % 4) = y at *
  clear sw m a ho
  rcases (show rank = 0 ∨ rank = 1 by omega) with rfl | rfl <;> omega

private theorem line : ∀ t < 128, (t * 2^6 % 2^32 &&& 1984) % 2^32 ||| (t / 32) * 2^11 % 2^32 = 64 * t := by decide +kernel

theorem off_eval {tid z i k : Nat} {rank w : Nat} (ht : tid < 128) :
    (Term.binary (.or 32) (.binary (.and 32) (.binary (.shl 32) (.var V.tid) (.lit 6)) (.lit 1984)) (.binary (.shl 32) (.var V.w) (.lit 11))).eval
      (rho ℓ rank w tid z i k) = 64 * tid := by
  simp only [Term.eval,shl (show 6 ≤ 32 by decide),shl (show 11 ≤ 32 by decide),rho]
  simp only [AluOp.apply]
  rw [line tid ht]; omega

theorem off_eval0 {tid z i k : Nat} {rank w : Nat} (ht : tid < 32) :
    (Term.binary (.or 32) (.binary (.and 32) (.binary (.shl 32) (.var V.tid) (.lit 6)) (.lit 1984)) (.lit 0)).eval
      (rho ℓ rank w tid z i k) = 64 * tid := by
  have := line tid (by omega)
  rw [Nat.div_eq_of_lt ht] at this
  simp only [Term.eval,shl (show 6 ≤ 32 by decide),rho]
  simp only [AluOp.apply]
  rw [show (0 : Nat) = 0 * 2^11 % 2^32 by decide,this]; omega

/-- The accumulator the MMA warp fills, and the columns the epilogue loads. -/
theorem acc_eval {tid z i k : Nat} {rank : Nat} :
    (Term.ternary (.madLo 32) (.binary (.xor 32) (.unary .mov (.var V.v)) (.lit 1)) (.lit 208) (.lit 0)).eval (rho ℓ rank 4 tid z i k) =
      208 * (i % 2) := by
  simp only [Term.eval,at_v,AluOp.apply]
  rw [flip1,show (i + 1 + 1) % 2 = i % 2 by omega]; omega

theorem strip_eval {tid z i k : Nat} {rank w : Nat} (hk : k ≤ 8) :
    (Term.ternary .selp (.var V.left) (.binary (.add 32) (.var V.past) (.lit 8)) (.binary (.setp .eq 32 false) (.var V.u) (.lit 0))).eval
      (rho ℓ rank w tid z i k) = strip i k := by
  simp only [Term.eval,at_left,at_past,at_u,AluOp.apply,pick,on_eq,decide_eq_true_eq,strip]
  split_ifs <;> omega

/-- The accumulator's address for a lane's strip, `x` being its warp's lanes. -/
theorem lane_eval {tid z i k : Nat} {rank w : Nat} {x : Term} (hk : k ≤ 8) (ht : tid / 32 ≤ 3) (hx : x.eval (rho ℓ rank w tid z i k) = 2097152 * (tid / 32)) :
    (Term.binary (.add 32) (.ternary (.madLo 32) (.var V.u) (.lit 208) x) (.binary (.shl 32)
      (.ternary .selp (.var V.left) (.binary (.add 32) (.var V.past) (.lit 8)) (.binary (.setp .eq 32 false) (.var V.u) (.lit 0))) (.lit 5))).eval
      (rho ℓ rank w tid z i k) = 2097152 * (tid / 32) + 208 * (i % 2) + 32 * strip i k := by
  have s := strip_eval (ℓ := ℓ) (tid := tid) (z := z) (i := i) (rank := rank) (w := w) hk
  have : strip i k ≤ 8 := by unfold strip; split_ifs <;> omega
  simp only [Term.eval] at s ⊢
  rw [s,hx,shl (show 5 ≤ 32 by decide)]
  simp only [at_u,AluOp.apply]
  omega

/-- One operand. -/
macro "operand" h:term : tactic => `(tactic| first
  | with_reducible rfl
  | (simp only [data]; done)
  | with_reducible exact told (r := 0) rfl (by decide)
  | with_reducible exact told (r := 1) rfl (by decide)
  | with_reducible exact acc_eval
  | (have q := ($h).sizes.quot; simp only [quotT] at q; with_reducible exact q)
  | (have q := ($h).sizes.next; simp only [quotT] at q; with_reducible exact q)
  | with_reducible exact ($h).sizes.alpha
  | (rw [($h).more]; have c := ($h).closes; simp only [closes,beq_iff_eq] at c; with_reducible exact c)
  | (have own := ($h).sizes.own; simp only [Nat.reduceEqDiff,ite_true,ite_false] at own; try simp only [Term.eval,at_w]
     omega)
  | number $h
  | (have own := ($h).sizes.own; simp only [Nat.reduceEqDiff,ite_true,ite_false,zero_ne_one] at own
     have step := (show _ ≤ 8 from ($h).sizes.step)
     first
     | with_reducible exact lane_eval step (by omega) (by simp only [Term.eval]; omega)
     | with_reducible exact lane_eval step own.2 (by simp only [Term.eval,shl (show 21 ≤ 32 by decide),at_w]; simp only [AluOp.apply]; omega)
     | with_reducible exact row_eval rfl rfl (by omega) (by decide) (by decide) (by decide) (by first | exact off_eval0 (by omega) | exact off_eval (by omega))))

/-- Every call of one kind of thread, operand by operand. -/
macro "numbers" fs:ident : tactic => `(tactic| (
  simp only [$fs:ident,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  all_goals intro h
  all_goals operands
  all_goals repeat' apply And.intro
  all_goals first | operand h | trace_state))

/-- A kind's calls are the table's. -/
def Numbered (fs : List (Nat × Instr Term)) (rank w : Nat) : Prop :=
  ∀ {ℓ : KLaunch} {win last : Bool} {tid z i k : Nat} {s : State}, ∀ p ∈ fs, Fits ℓ ⟨rank,w,win⟩ tid z i k last p →
    made p.2 (rho ℓ rank w tid z i k) s = some (call ℓ rank tid z i k (data s) p.1)

theorem Numbered.append {xs ys : List (Nat × Instr Term)} {rank w : Nat} (a : Numbered xs rank w) (b : Numbered ys rank w) :
    Numbered (xs ++ ys) rank w := fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

open Lean Elab Command in
/-- `reckon forms rank w n` proves the numbers of a kind's calls, `n` calls at a time. -/
elab "reckon " fs:ident rank:num w:num n:num : command => do
  let total ← liftTermElabM do
    let e ← Term.elabTerm (← `(List.length $fs)) none
    let some k := (← Meta.whnfD (← instantiateMVars e)).rawNatLit? | do
      let some k ← (Meta.evalNat (← Static.normal e)).run | throwError "no length"
      return k
    return k
  let size := n.getNat
  let parts := (total + size - 1) / size
  let id (s : String) (i : Nat) := mkIdent (fs.getId.appendAfter s!"_{s}{i}")
  for i in [0:parts] do
    elabCommand (← `(set_option maxRecDepth 100000 in
      noncomputable def $(id "part" i) : List (Nat × Instr Flow.Term) := normal% (List.take $n (List.drop $(quote (i * size)) $fs))))
    elabCommand (← `(set_option maxHeartbeats 1000000 in
      theorem $(id "ok" i) : Numbered $(id "part" i) $rank $w := by
        intro ℓ win last tid z i k s
        numbers $(id "part" i)))
  let mut lhs ← `($(id "part" (parts-1)))
  let mut pf ← `($(id "ok" (parts-1)))
  for i in (List.range (parts-1)).reverse do
    lhs ← `($(id "part" i) ++ $lhs)
    pf ← `(Numbered.append $(id "ok" i) $pf)
  let all := mkIdent (fs.getId.appendAfter "_all")
  elabCommand (← `(set_option maxRecDepth 100000 in
    theorem $all : $fs = $lhs := by by_reduction))
  elabCommand (← `(theorem $(mkIdent (Name.mkSimple s!"numbered{rank.getNat}{w.getNat}")) : Numbered $fs $rank $w := by
    rw [$all:ident]; exact $pf))

end Lachesis.GemmFp4
