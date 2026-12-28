import Kernels.FA4SplitContext.CombineVector

/-! # The first three ring fills

The first one is unconditional after C269. The next two test d. The
control paths reconverge at their own commits, even if both copies were
skipped. Together with the log commit this makes exactly four groups
at the first wait.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W pc : Nat} {tail : List (Entry L)}
  {c : Call} {t sh d r h : Nat} {src dst : Nat → List L}

/-- The fixed row of the partial tensor and one private section of the ring.
Only a source vector below d is required to exist. -/
structure Vectors (e : Env Reg L) (c : Call) (t sh d r h : Nat)
    (src dst : Nat → List L) : Prop where
  positive : 1 ≤ d
  small : d ≤ 9
  room : ∀ s, sh+ring s t < 2^32
  fits : ∀ s < d, row_base c r h + (2048*c.queries*s+4*(t%32))*4 < 2^64
  read : ∀ s < d, e.bytes (.sp .global) 16 16
    (row_base c r h + (2048*c.queries*s+4*(t%32))*4) = some (src s)
  write : ∀ s, e.bytes (.sp .shared) 16 16 (sh+ring s t) = some (dst s)

def candidate (pc s d : Nat) (src dst : Nat → List L) : List (Entry L) :=
  if s < d then [transfer pc (src s) (dst s)] else []

def first_groups (d : Nat) (src dst : Nat → List L) : List (Entry L) :=
  transfer 223 (src 0) (dst 0) :: commit 224 ::
    (candidate 231 1 d src dst ++ commit 232 ::
      (candidate 240 2 d src dst ++ [commit 241,drain 242 3]))

variable (code : OfText e combine.line 567 W)

include code in
theorem copy_vector {b : Regs} {x y : Nat} {a z : Src Nat} {from_ to_ : List L}
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.cpAsync z a 16 (.imm 16)))
    (ha : opd W b a = some x) (hz : opd W b z = some y)
    (read : e.bytes (.sp .global) 16 16 x = some from_)
    (write : e.bytes (.sp .shared) 16 16 y = some to_)
    (next : Walk e n (pc+1) m b tail) :
    Walk e (n+1) pc m b (transfer pc from_ to_ :: tail) :=
  copy_step code hp line (.inr rfl) ha hz read write fun v =>
    ⟨some (transfer pc from_ to_),tail,⟨rfl,⟨v,rfl⟩,trivial,rfl⟩,next⟩

variable (V : Vectors e c t sh d r h src dst)
include V code

set_option maxHeartbeats 1200000 in
private theorem second_copy (next : Walk e n 243 m (working c t sh r h) tail) :
    Walk e (n+10) 233 m (before_first c t sh d r h)
      (candidate 240 2 d src dst ++ commit 241 :: drain 242 3 :: tail) := by
  have done : Walk e (n+2) 241 m (working c t sh r h) (commit 241 :: drain 242 3 :: tail) :=
    close_group code rfl rfl (wait_group code rfl rfl next)
  refine initial_choice (s:=2) (n:=n+7) code (.inr rfl) V.small rfl rfl ?_ ?_
  · intro live
    rw [candidate,if_pos live,List.singleton_append]
    have fit := V.fits 2 live
    let pitch := 2048*c.queries
    let col := 4*(t%32)
    let base := row_base c r h
    refine Go.alu (ns:=[pitch,1]) (w:=pitch*2) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_shl (P:=2) (by decide),Nat.mod_eq_of_lt (by unfold pitch; omega)]
    refine Go.alu (ns:=[pitch*2,col]) (w:=pitch*2+col) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_add,Nat.mod_eq_of_lt (by unfold pitch col; omega)]
    refine Go.alu (ns:=[pitch*2+col,2]) (w:=(pitch*2+col)*4) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by unfold pitch col; omega)]
    refine Go.alu (ns:=[base,(pitch*2+col)*4]) (w:=base+(pitch*2+col)*4) code rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
    refine copy_vector (pc:=240) code rfl rfl ?_ ?_ (V.read 2 live) (V.write 2) (Go.sel ?_ done)
    · exact address (x:=base+(pitch*2+col)*4) rfl (Int.add_zero _) fit
    · exact address (x:=sh+16*t) rfl (by unfold ring; omega) (V.room 2)
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro skip
    rw [candidate,if_neg (not_lt.mpr skip),List.nil_append]
    refine Go.mono (Go.sel ?_ done) (by omega)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1200000 in
private theorem first_copy (next : Walk e n 233 m (before_first c t sh d r h) tail) :
    Walk e (n+8) 225 m (before_first c t sh d r h)
      (candidate 231 1 d src dst ++ commit 232 :: tail) := by
  have done : Walk e (n+1) 232 m (before_first c t sh d r h) (commit 232 :: tail) :=
    close_group code rfl rfl next
  refine initial_choice (s:=1) (n:=n+5) code (.inl rfl) V.small rfl rfl ?_ ?_
  · intro live
    rw [candidate,if_pos live,List.singleton_append]
    have fit := V.fits 1 live
    let pitch := 2048*c.queries
    let col := 4*(t%32)
    let base := row_base c r h
    refine Go.alu (ns:=[pitch,col]) (w:=pitch*1+col) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_add,Nat.mul_one,Nat.mod_eq_of_lt (by unfold pitch col; omega)]
    refine Go.alu (ns:=[pitch*1+col,2]) (w:=(pitch*1+col)*4) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by unfold pitch col; omega)]
    refine Go.alu (ns:=[base,(pitch*1+col)*4]) (w:=base+(pitch*1+col)*4) code rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
    refine copy_vector (pc:=231) code rfl rfl ?_ ?_ (V.read 1 live) (V.write 1) (Go.sel ?_ done)
    · exact address (x:=base+(pitch*1+col)*4) rfl (Int.add_zero _) fit
    · exact address (x:=sh+16*t) rfl (by unfold ring; omega) (V.room 1)
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro skip
    rw [candidate,if_neg (not_lt.mpr skip),List.nil_append]
    refine Go.mono (Go.sel ?_ done) (by omega)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1200000 in
theorem fill_groups (next : Walk e n 243 m (working c t sh r h) tail) :
    Walk e (n+22) 221 m (before_first c t sh d r h) (first_groups d src dst ++ tail) := by
  have done := first_copy code V (second_copy code V next)
  have fit := V.fits 0 V.positive
  let col := 4*(t%32)
  let base := row_base c r h
  simp only [first_groups,List.cons_append,List.append_assoc,List.nil_append]
  refine Go.alu (ns:=[col,2]) (w:=col*4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by unfold col; omega)]
  refine Go.alu (ns:=[base,col*4]) (w:=base+col*4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.mod_eq_of_lt (by unfold base col; omega)]
  refine copy_vector (pc:=223) code rfl rfl ?_ ?_ (V.read 0 V.positive) (V.write 0) ?_
  · exact address (x:=base+col*4) rfl (by unfold base col; omega) fit
  · exact address (x:=sh+16*t+1152) rfl (by unfold ring; omega) (V.room 0)
  refine close_group (pc:=224) code rfl rfl (Go.sel ?_ done)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
