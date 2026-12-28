import Kernels.FA4SplitContext.CorrActual
import Kernels.FA4SplitContext.CorrLogGate
import Kernels.FA4SplitContext.CorrLseValue

/-! # Exact log store domain
Each half has one candidate log store per correction lane. The two
signed comparisons distinguish valid request rows from padding. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {u tid : Nat} (B : Block c)

def laneRow (tid u : Nat) := 256*B.m+128*u+tid%128
abbrev live (tid u : Nat) := B.laneRow tid u < c.nq B.b

def logOff (tid u : Nat) := B.rows.logOffset tid + 4*(128*u)
def logLoc (k : KLaunch) (tid u : Nat) :=
  (arrayBytes c k .logs (B.logOff tid u) 4).map (some 1,·)
def putLog (k : KLaunch) (tid u : Nat) (F : Final) : List (Entry (Option Nat × Loc)) :=
  if B.live tid u then [Combine.store (5277+12*u) (B.logLoc k tid u) (F.log 0x3e47c895)]
  else []

theorem log_eq (K : Host c p f a) (tid u : Nat) :
    B.logOff tid u = 4*c.logIndex (c.q B.b+B.laneRow tid u) B.h B.s := by
  unfold logOff logOffset
  rw [B.split_eq,B.head_eq,B.base_eq K]
  unfold Call.logIndex laneRow
  ring

private theorem tiny {x : Nat} (h : x ≤ 1024) : toInt 64 x = x := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega),if_pos (by omega)]

theorem live_iff (K : Host c p f a) (bound : Nat)
    (eq : toInt 64 bound = toInt 64 B.rows.count - ↑(128*u : Nat)) :
    (¬nonneg B.rows.prefixQ B.rows.job.m ∨ toInt 64 bound ≤ toInt 64 (tid%128)) ↔
      ¬ B.live tid u := by
  have hi := (K.nq_bounds B.hb).2
  have lo := B.hm
  rw [eq,B.count_eq K,tiny (by omega),tiny (by omega)]
  simp only [B.sign_ok K,not_true_eq_false,false_or]
  unfold live laneRow
  omega

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem log_mem (good : B.live t.2.2.val u) :
    (S.prog.env t).bytes (.sp .global) 4 4
      (ofInt 64 ((B.rows.logBase t.2.2.val : Int) + ↑(4*(128*u) : Nat))) =
      some (B.logLoc p.ℓ t.2.2.val u) := by
  have room : B.logOff t.2.2.val u + 4 ≤ c.bytes .logs := by
    apply B.rows.log_fits
    rw [B.base_eq H.contract]
    have := B.room H.contract
    unfold live laneRow at good
    omega
  have left := Corr.below H (x:=.logs) (o:=B.rows.logOffset t.2.2.val)
    (by unfold logOff at room; omega)
  have right := Corr.below H (x:=.logs) (o:=B.logOff t.2.2.val u) (by omega)
  have bas : 4 ∣ c.base .logs := (H.contract.arrays .logs).1
  have hal : (c.base .logs + B.logOff t.2.2.val u)%4 = 0 := by
    unfold logOff logOffset
    omega
  unfold logOff at right
  rw [B.rows.log_shape _ (B.sign_ok H.contract),Nat.mod_eq_of_lt left,← Int.natCast_add,
    Nat.add_assoc,ofInt_nat right]
  have h := (H.array_bytes .logs t (sp:=.sp .global) (.inr rfl) (by decide) hal room).1
  rw [ht] at h
  exact h

theorem log_gate {pc d y m n l : Nat} {b : Regs} {tail : List (Entry (Option Nat × Loc))}
    {F : Final} (ok : F.log 0x3e47c895 l)
    (wherepc : pc+1 = 5277+12*u) (hp : Nat.blt pc 5309) (hs : Nat.blt (pc+1) 5309)
    (br : forward.line pc = (some (d,true),.bra (pc+2)))
    (st : forward.line (pc+1) =
      (none,.st .weak (.sp .global) 4 (.disp 5342 64 ↑(4*(128*u) : Nat)) [.reg y]))
    (skip : b.lookup d = some (ind (¬ B.live t.2.2.val u)))
    (addr : b.lookup 5342 = some (B.rows.logBase t.2.2.val))
    (src : vals 0 b [.reg y] = some [l])
    (next : Walk (S.prog.env t) n (pc+2) m b tail) :
    Walk (S.prog.env t) (n+2) pc m b (B.putLog p.ℓ t.2.2.val u F ++ tail) := by
  have code := Tile.text H ht
  unfold putLog
  by_cases yes : B.live t.2.2.val u
  · rw [if_pos yes,List.singleton_append,← wherepc]
    refine Go.past code hp br skip (ind_zero (not_not.mpr yes)) ?_
    refine Combine.enlarge (x:=Prepare.write (pc+1) (B.logLoc p.ℓ t.2.2.val u) l)
      (fun _ _ e => ⟨l,ok,e⟩) rfl rfl ?_
    exact put code hs st (by rw [opd,addr]; rfl) src (B.log_mem H ht yes) next
  rw [if_neg yes,List.nil_append]
  exact Go.taken code hp br skip (ind_ne.mpr yes) (Go.mono next (by omega))

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.log_gate
