import Proofs.Snapshot.Fp8Gemm.Defined.Constants
import Proofs.Snapshot.Fp8Gemm.Defined.Gates

/-! # The code that reads the scales

At line 1235 a visit has computed the address of its row's scale and of its column's. The 32 loads by row and the load
by column each follow a branch that tests the index. -/
namespace Lachesis.Gemm.Defined.Scale
open Front Project Project.Defined Flow
open Lachesis.Flow (Term)

/-- Loads of the parameters whose registers keep the word for good: line, offset, width, registers. -/
def words : List (Nat × Nat × Nat × List Nat) := [(1,4,4,[11]),(2,8,4,[12,13]),(15,1280,8,[26]),(17,1288,1,[28]),
  (18,1296,8,[29]),(20,1304,1,[31])]

/-- The loads by row, and the register of the test before each. -/
def rows : List (Nat × Nat) := (List.range 32).map fun j => (1241+3*j,1052+j)

def index (d l : Nat) : Term := .binary (.or 64) (.unary (.cvt 64 32 true) (.binary (.shl 32) (.var d) (.lit 7))) (.var l)
def address (w d l : Nat) : Term := .binary (.add 64) (.unary .mov (.var w)) (.binary (.shl 64) (index d l) (.lit 2))
def beyond : Term := .binary (.or 1) (.binary (.setp .le 32 true) (.var 11) (.binary (.shl 32) (.var 193) (.lit 7)))
  (.binary (.setp .ge 32 true) (.unary (.cvt 32 64 false) (.var 929)) (.binary (.sub 32) (.var 12) (.binary (.shl 32) (.var 234) (.lit 7))))
def lane : Term := .unary (.cvt 64 32 false) (.binary (.or 32) (.binary (.and 32) (.var 14) (.lit 31)) (.binary (.and 32) (.var 14) (.lit 96)))
def flagOf (d : Nat) : Term := .binary (.setp .ne 16 false) (.var d) (.lit 0)

/-- What a register is at line 1235, in the registers of a list. -/
def pivots : List (Nat × List Nat × Term) := [(1045,[193,928,26],address 26 193 928),(1050,[234,929,29],address 29 234 929),
  (1046,[193,928],(.binary (.or 32) (.binary (.shl 32) (.var 193) (.lit 7)) (.unary (.cvt 32 64 false) (.var 928)))),(928,[14],lane),(929,[14],.unary (.cvt 64 32 false) (.binary (.and 32) (.var 14) (.lit 127))),
  (1037,[28],flagOf 28),(27,[26],.unary .mov (.var 26)),(30,[29],.unary .mov (.var 29))]

set_option maxRecDepth 64000
section
set_option maxHeartbeats 20000000

theorem loaded : words.all (fun (p,off,w,ds) => program.body[p]? == some (none,.ld .weak (.sp .param) w ds (.imm (262144+off))) &&
    Warp.slotAt 262144 program w ds.length (262144+off) && Interval.check ⟨p+1,1853,ds⟩ program.body) = true := by by_reduction

theorem resolved : pivots.all (fun (d,leaf,tm) => resolve program.body [1852] 1235 leaf 20 d == some tm) = true := by by_reduction

theorem branch : program.body[1235]? = some (some (1037,true),.bra 1238) := by by_reduction

theorem kept : Interval.check ⟨1236,1346,193::234::pivots.map (·.1)⟩ program.body = true := by by_reduction

theorem byRow : rows.all (fun (p,d) => program.body[p]? == some (none,.ld .weak (.sp .global) 4 [1051] (.disp 1045 64 0)) &&
    program.body[if p = 1241 then 1238 else p-2]? == some (none,.alu (.setp .ge 32 true) d [.reg 1046,.reg 11])) = true := by by_reduction

theorem tested : rows.all (fun (p,d) => Interval.check ⟨if p = 1241 then 1239 else p-1,p,[d,1046]⟩ program.body) = true := by by_reduction

theorem through : rows.all (fun (p,d) => Project.Defined.gated program.body p p (p-1) d false) = true := by by_reduction

theorem arrayed : Project.Defined.gated program.body 1236 1237 1235 1037 false = true ∧
    Project.Defined.gated program.body 1238 1334 1235 1037 true = true ∧
    Project.Defined.gated program.body 1339 1346 1336 1084 true = true ∧
    resolve program.body [1852] 1346 [31] 20 1084 = some (flagOf 31) := by
  exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

theorem byColumn : program.body[1346]? = some (none,.ld .weak (.sp .global) 4 [1091] (.disp 1050 64 0)) ∧
    Project.Defined.gated program.body 1346 1346 1345 1090 false = true ∧
    ∀ p ∈ [1345,1346], resolve program.body [1852] p [193,234,929,11,12] 20 1090 = some beyond := by
  refine ⟨by by_reduction,by by_reduction,fun p mem => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> by_reduction

theorem single : program.body[1236]? = some (none,.ld .weak (.sp .global) 4 [1051] (.disp 27 64 0)) ∧
    program.body[1337]? = some (none,.ld .weak (.sp .global) 4 [1085] (.disp 30 64 0)) := by
  exact ⟨by by_reduction,by by_reduction⟩

theorem lanes : (List.range 256).all (fun n => lane.eval (fun _ => n) == n%128 && n &&& 127 == n%128) = true := by by_reduction

theorem only : program.body.zipIdx.all (fun (l,p) => match l.2 with
    | .ld _ (.sp .global) .. => p == 1236 || p == 1337 || p == 1346 || (rows.map (·.1)).contains p
    | _ => true) = true := by by_reduction
end

theorem small_int {n : Nat} (h : n < 2^31) : toInt 32 n = n := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (h.trans (by decide)),ite_eq_left h]

theorem shift {n k : Nat} (hk : k < 32) (w : Nat) (hw : k ≤ w) (hh : n*2^k < 2^w) : (AluOp.shl w).apply [n,k] = n*2^k := by
  change (n <<< Nat.min (k % 2^32) w) % 2^w = _
  rw [Nat.mod_eq_of_lt (hk.trans (by decide)),show k.min w = k from Nat.min_eq_left hw,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hh]

theorem join {d l : Nat} (hl : l < 128) : d*128 ||| l = d*128+l := by
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 7) (b := l) hl d
  rw [Nat.shiftLeft_eq] at this
  exact this.symm

theorem index_eval {ρ : Valuation} {d l : Nat} (hl : ρ l < 128) (small : ρ d*128 < 2^31) : (index d l).eval ρ = ρ d*128+ρ l := by
  simp only [index,Term.eval]
  rw [shift (by decide) _ (by decide) (by omega)]
  change ((ofInt 64 (toInt 32 (ρ d*128))) ||| ρ l) % 2^64 = _
  rw [small_int small,show ofInt 64 ((ρ d*128 : Nat) : Int) = ρ d*128 by unfold ofInt; omega,join hl]
  omega

theorem address_eval {ρ : Valuation} {w d l : Nat} (hl : ρ l < 128) (small : ρ d*128 < 2^31) :
    (address w d l).eval ρ = (ρ w + 4*(ρ d*128+ρ l)) % 2^64 := by
  simp only [address,Term.eval,index_eval hl small]
  rw [shift (by decide) _ (by decide) (by omega)]
  change (ρ w + (ρ d*128+ρ l)*2^2) % 2^64 = _
  omega

/-- Signed comparisons of small numbers. -/
theorem signed {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    (AluOp.setp .ge 32 true).apply [x,y] = (if y ≤ x then 1 else 0) ∧ (AluOp.setp .le 32 true).apply [x,y] = (if x ≤ y then 1 else 0) := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,ite_true,small_int hx,small_int hy,decide_eq_true_eq,Nat.cast_le,and_self]

/-- A place compared with what is left of a row. -/
theorem over {n q l : Nat} (hn : n < 2^31) (hq : q < 2^31) (hl : l < 128) :
    (AluOp.setp .ge 32 true).apply [l,(AluOp.sub 32).apply [n,q]] = if n ≤ q+l then 1 else 0 := by
  have diff : toInt 32 ((AluOp.sub 32).apply [n,q]) = (n : Int) - q := by
    change toInt 32 (ofInt 32 ((n : Int) - q)) = _
    unfold toInt ofInt
    split <;> omega
  simp only [AluOp.apply] at diff ⊢
  simp only [Cmp.on,Cmp.test,ite_true,diff,small_int (show l < 2^31 by omega),decide_eq_true_eq]
  by_cases le : n ≤ q+l
  · rw [ite_eq_left le,ite_eq_left (by omega)]
  rw [ite_eq_right le,ite_eq_right (by omega)]

theorem beyond_eval {ρ : Valuation} (hl : ρ 929 < 128) (row : ρ 193*128 < 2^31) (column : ρ 234*128 < 2^31) (m : ρ 11 < 2^31) (n : ρ 12 < 2^31) :
    beyond.eval ρ = 0 ↔ ρ 193*128 < ρ 11 ∧ ρ 234*128+ρ 929 < ρ 12 := by
  have same : (AluOp.cvt 32 64 false).apply [ρ 929] = ρ 929 := by
    change (ρ 929 % 2^64) % 2^32 = _
    omega
  simp only [beyond,Term.eval]
  rw [shift (n := ρ 193) (by decide) _ (by decide) (by omega),shift (n := ρ 234) (by decide) _ (by decide) (by omega),same,show 2^7 = 128 from rfl,(signed m row).2,over n column hl]
  by_cases one : ρ 11 ≤ ρ 193*128 <;> by_cases two : ρ 12 ≤ ρ 234*128+ρ 929 <;> simp only [one,two,ite_true,ite_false]
  · exact ⟨fun no => absurd no (by decide),fun p => by omega⟩
  · exact ⟨fun no => absurd no (by decide),fun p => by omega⟩
  · exact ⟨fun no => absurd no (by decide),fun p => by omega⟩
  exact ⟨fun _ => ⟨by omega,by omega⟩,fun _ => rfl⟩
end Lachesis.Gemm.Defined.Scale
