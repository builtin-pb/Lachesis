import Kernels.FA4SplitContext.MatrixIssue
import Kernels.FA4SplitContext.MatrixCommit
import Kernels.FA4SplitContext.MatrixBank

/-! # The unrolled inner products in forward

The four copies of each inline assembly sequence have different
register numbers. Each tactic uses the operands of the actual line.
The K descriptor steps by 512 per plane, against 1024 for Q. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {pc n m x : Nat} {r : Regs}
  {tail : List (Entry Location)}

def products (e : Env Reg Location) (winner : Fin 32) (pc x u st : Nat) :=
  (List.range' 0 12).flatMap fun i => only e winner (score (pc+i) x u st i)

def scores (e : Env Reg Location) (winner : Fin 32) (pc x u st : Nat) :=
  exchange e pc (fun _ => 0) :: fenceAt (pc+64) .tcAfter :: products e winner (pc+65) x u st

/-- The guard and the destination are fixed through all 12 issues. In
each descriptor bank the word after slice zero is a scratch register. -/
theorem issueProducts (text : OfText e forward.line 5309 0) (d : Device e x)
    {winner : Fin 32} {u st g : Nat} (hu : u < 2) (hst : st < 4)
    (hp : Nat.blt (pc+11) 5309 = true)
    (lines : ∀ i < 12, forward.line (pc+i) = (some (g,true),
      .mma .f16 (.reg (g+1)) 0 (.reg (if i=0 then 1177 else 1178+i)) none
        (.reg (if i=0 then g+6 else g+7+i)) (.reg 1190) [] none (.imm (if i=0 then 0 else 1))))
    (hg : r.lookup g = some (ind (winner = e.lane)))
    (dest : r.lookup (g+1) = some (64*u))
    (kind : r.lookup 1190 = some 0x8100490)
    (operands : ∀ i < 12, r.lookup (if i=0 then 1177 else 1178+i) = some (dQ u i) ∧
      r.lookup (if i=0 then g+6 else g+7+i) = some (dK st i))
    (next : Walk e n (pc+12) m r tail) :
    Walk e (n+12) pc m r (products e winner pc x u st ++ tail) := by
  have walk (count j : Nat) (stop : j+count=12) :
      Walk e (n+count) (pc+j) m r (((List.range' j count).flatMap fun i =>
        only e winner (score (pc+i) x u st i)) ++ tail) := by
    induction count generalizing j with
    | zero =>
      have : j = 12 := by omega
      subst j
      exact next
    | succ count ih =>
      have lt : j < 12 := by omega
      have inside : Nat.blt (pc+j) 5309 = true := Nat.blt_eq.mpr (by have := Nat.blt_eq.mp hp; omega)
      rw [List.range'_succ,List.flatMap_cons,List.append_assoc]
      refine qk text d inside (lines j lt) hg hu hst lt dest
        (operands j lt).1 (operands j lt).2 kind rfl ?_
      rw [Nat.add_assoc pc j 1]
      exact ih (j+1) (by omega)
  exact walk 12 0 rfl

def sums (e : Env Reg Location) (winner : Fin 32) (pc x u st par j : Nat) :=
  exchange e pc (fun _ => 0) :: fenceAt (pc+7) .tcAfter ::
    (only e winner (sum (pc+9) x u st 0 (decide (j ≠ 0))) ++
     only e winner (sum (pc+12) x u st 1 true) ++
     [observe (pc+13) (shared x (128+8*u) 8) (Phase.odd .parity par),fenceAt (pc+14) .tcAfter] ++
     only e winner (sum (pc+17) x u st 2 true) ++
     only e winner (sum (pc+20) x u st 3 true))

theorem extract (text : OfText e forward.line 5309 0) {a : Src Reg} {l h v u i : Nat}
    (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.unpack 32 [l,h] a))
    (ha : opd 0 r a = some v) (eq : Lachesis.bits v 0 32 = loQ u i ∧ Lachesis.bits v 32 32 = FA4Causal.hiDesc)
    (next : Walk e n (pc+1) m ((h,FA4Causal.hiDesc)::(l,loQ u i)::r) tail) :
    Walk e (n+1) pc m r tail := by
  refine Go.unpack text hp line ha ?_
  rw [eq.1,eq.2]
  exact next

/-- The five lines producing one Q descriptor and one K descriptor.
Their four occurrences differ in all the temporary register numbers.
Expose each input lookup separately, with the earlier writes in scope. -/
theorem prepareSlice (text : OfText e forward.line 5309 0)
    {u st i l h q k tmp : Nat} {a b c d f g j p v : Src Reg}
    (hu : u < 2) (hs : st < 4) (hi : i < 12)
    (hp : Nat.blt (pc+4) 5309 = true)
    (c0 : forward.line pc = (none,.unpack 32 [l,h] a))
    (c1 : forward.line (pc+1) = (none,.alu (.add 32) l [b,c]))
    (c2 : forward.line (pc+2) = (none,.alu (.add 32) tmp [d,f]))
    (c3 : forward.line (pc+3) = (none,.alu (.pack 32) q [g,j]))
    (c4 : forward.line (pc+4) = (none,.alu (.pack 32) k [p,v]))
    (unpack : opd 0 r a = some (dQ (1-u) i))
    (move : vals 0 ((h,FA4Causal.hiDesc)::(l,loQ (1-u) i)::r) [b,c] =
      some [loQ (1-u) i,if u = 0 then 4294964224 else 3072])
    (incr : vals 0 ((l,loQ u i)::(h,FA4Causal.hiDesc)::(l,loQ (1-u) i)::r) [d,f] =
      some [loK st,bump i])
    (query : vals 0 ((tmp,loK st + bump i)::(l,loQ u i)::(h,FA4Causal.hiDesc)::
      (l,loQ (1-u) i)::r) [g,j] = some [loQ u i,FA4Causal.hiDesc])
    (key : vals 0 ((q,dQ u i)::(tmp,loK st + bump i)::(l,loQ u i)::(h,FA4Causal.hiDesc)::
      (l,loQ (1-u) i)::r) [p,v] = some [loK st+bump i,FA4Causal.hiDesc])
    (next : Walk e n (pc+5) m ((k,dK st i)::(q,dQ u i)::(tmp,loK st + bump i)::
      (l,loQ u i)::(h,FA4Causal.hiDesc)::(l,loQ (1-u) i)::r) tail) :
    Walk e (n+5) pc m r tail := by
  have ok (j : Nat) (hj : j ≤ 4) : Nat.blt (pc+j) 5309 = true :=
    Nat.blt_eq.mpr (by have := Nat.blt_eq.mp hp; omega)
  refine extract text (ok 0 (by decide)) c0 unpack (unpackQ (1-u) (by omega) i hi) ?_
  refine Go.alu text (ok 1 (by decide)) c1 move rfl rfl (shiftQ u hu i hi) ?_
  refine Go.alu text (ok 2 (by decide)) c2 incr rfl rfl (addK st hs i hi) ?_
  refine Go.alu text (ok 3 (by decide)) c3 query rfl rfl (packQ u hu i hi) ?_
  exact Go.alu text hp c4 key rfl rfl (packK st hs i hi) next

macro "prepareQK " code:ident u:term:max st:term:max idx:term:max : tactic =>
  `(tactic| refine prepareSlice (u:= $u) (st:= $st % 4) (i:= $idx) $code
    (by decide) (Nat.mod_lt _ (by decide)) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_)

macro "issueQK " code:ident d:ident pick:ident winner:ident u:term:max st:term:max guardReg:term:max : tactic =>
  `(tactic| (
    refine elect $code rfl rfl $pick ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=FA4Causal.hiDesc) $code rfl rfl rfl rfl rfl rfl ?_
    refine extract $code rfl rfl rfl (unpackQ (1 - $u) (by decide) 0 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (shiftQ $u (by decide) 0 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packQ $u (by decide) 0 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packK ($st % 4) (Nat.mod_lt _ (by decide)) 0 (by decide)) ?_
    prepareQK $code $u $st 1
    prepareQK $code $u $st 2
    prepareQK $code $u $st 3
    prepareQK $code $u $st 4
    prepareQK $code $u $st 5
    prepareQK $code $u $st 6
    prepareQK $code $u $st 7
    prepareQK $code $u $st 8
    prepareQK $code $u $st 9
    prepareQK $code $u $st 10
    prepareQK $code $u $st 11
    refine Go.alu (w:=0) $code rfl rfl rfl rfl rfl rfl ?_
    refine plain_fence $code rfl rfl ?_
    refine issueProducts (g:= $guardReg) (winner:= $winner) (u:= $u) (st:= $st % 4) $code $d
      (by decide) (Nat.mod_lt _ (by decide)) rfl ?_ rfl rfl rfl ?_ ?_
    · intro i hi; interval_cases i <;> rfl
    · intro i hi; interval_cases i <;> exact ⟨rfl,rfl⟩ ))

macro "issuePV " code:ident d:ident pick:ident winner:ident u:term:max st:term:max j:ident : tactic =>
  `(tactic| (
    refine elect $code rfl rfl $pick ?_
    refine Go.alu (w:=0x8210490) $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=FA4Causal.hiDesc) $code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packV ($st % 4) (Nat.mod_lt _ (by decide)) 0 (by decide)) ?_
    refine plain_fence $code rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl rfl ?_
    refine pv (winner:= $winner) (u:= $u) (st:= $st % 4) (i:=0) $code $d rfl rfl rfl
      (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl (enabled $j) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (stepV ($st % 4) (Nat.mod_lt _ (by decide)) 0 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packV ($st % 4) (Nat.mod_lt _ (by decide)) 1 (by decide)) ?_
    refine pv (winner:= $winner) (u:= $u) (st:= $st % 4) (i:=1) $code $d rfl rfl rfl
      (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl rfl ?_
    refine wait $code rfl rfl rfl (Device.wait $d (128+8 * $u) (by decide) (by decide)) rfl ?_
    refine plain_fence $code rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (stepV ($st % 4) (Nat.mod_lt _ (by decide)) 1 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packV ($st % 4) (Nat.mod_lt _ (by decide)) 2 (by decide)) ?_
    refine pv (winner:= $winner) (u:= $u) (st:= $st % 4) (i:=2) $code $d rfl rfl rfl
      (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (stepV ($st % 4) (Nat.mod_lt _ (by decide)) 2 (by decide)) ?_
    refine Go.alu $code rfl rfl rfl rfl rfl (packV ($st % 4) (Nat.mod_lt _ (by decide)) 3 (by decide)) ?_
    refine pv (winner:= $winner) (u:= $u) (st:= $st % 4) (i:=3) $code $d rfl rfl rfl
      (by decide) (Nat.mod_lt _ (by decide)) (by decide) rfl rfl rfl rfl rfl rfl ?_ ))

end Lachesis.FA4SplitContext.Tile.Matrix
