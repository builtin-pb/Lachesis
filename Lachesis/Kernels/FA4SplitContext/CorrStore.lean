import Kernels.FA4SplitContext.CorrAddress

/-! # The individual store instructions

A four-stripe group uses a common address register and displacements
0, 128, 256, 384. The last vector is sixteen bytes. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Combine.Control (targets)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n pc d addr k off width o : Nat}
  {b : Regs} {x : Buffer} {xs : List (Src Reg)}

theorem below (H : History c S p f a) (hk : o < c.bytes x) : c.base x + o < 2^64 := by
  obtain ⟨A,hA,_,hi⟩ := (H.contract.arrays x).2
  have := H.first_admits.below A hA
  omega

variable (ht : t.1.val = 1)
include ht

theorem store (hp : Nat.blt pc 5309)
    (code : forward.line pc = (none,.st .weak (.sp .global) k (.disp d 64 off) xs))
    (data : b.lookup d = some addr) (len : k*xs.length = width) (pos : 0 < width)
    (side : x = Buffer.part ∨ x = Buffer.logs)
    (shape : addr = (c.base x + o)%2^64) (room : o+off+width ≤ c.bytes x)
    (next : Proof H t n (pc+1) b) : Proof H t n pc b := by
  intro s eq kn i m z le path
  have line := (Tile.text H ht).code (pc:=pc) hp
  rw [code,← eq] at line
  cases path with
  | done =>
    intro g k' ptr ys fetch
    cases Option.some.inj (line.symm.trans fetch)
    refine ⟨x,o+off,side,?_,by rwa [len]⟩
    have bound := below H (x:=x) (o:=o+off) (by omega)
    rw [TState.val,kn data,shape,Nat.mod_eq_of_lt (show c.base x + o < 2^64 by omega)]
    change some (ofInt 64 (((c.base x+o : Nat) : Int)+off)) = _
    rw [ofInt_add (by omega) bound]
  | @step _ _ _ _ y _ h _ rest =>
    obtain ⟨jump,keep⟩ := Tile.edge H ht line h
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at jump
    rcases jump with go|end_
    · refine next (s:=y) (by omega) ?_ (Nat.le_of_succ_le le) rest
      intro reg v hv
      rw [keep reg (by simp [Instr.dsts])]
      exact kn hv
    exact end_code ht end_ rest

def stripe (d off y z : Nat) : Flow.Line :=
  (none,.st .weak (.sp .global) 8 (.disp d 64 off) [.reg y,.reg z])

theorem four {r : Rows c} {stage : Nat}
    {u v w x y z q l : Nat}
    (hp : Nat.blt (pc+3) 5309)
    (s0 : forward.line pc = stripe d 0 u v) (s1 : forward.line (pc+1) = stripe d 128 w x)
    (s2 : forward.line (pc+2) = stripe d 256 y z) (s3 : forward.line (pc+3) = stripe d 384 q l)
    (data : b.lookup d = some (r.group t.2.2.val stage off))
    (st : stage = 0 ∨ stage = 128) (pos : nonneg r.prefixQ r.job.m)
    (row : r.base + (stage+off+Rows.bank t.2.2.val) < c.queries)
    (next : Proof H t n (pc+4) b) : Proof H t n pc b := by
  have shape := r.part_shape t.2.2.val stage off st pos
  have bound := r.part_fits t.2.2.val stage off row
  have : pc + 3 < 5309 := Nat.blt_eq.mp hp
  refine store (off:=0) (width:=16) ht (Nat.blt_eq.mpr (by omega)) s0 data rfl
    (by decide) (.inl rfl) shape (by omega) ?_
  refine store (off:=128) (width:=16) ht (Nat.blt_eq.mpr (by omega)) s1 data rfl
    (by decide) (.inl rfl) shape (by omega) ?_
  refine store (off:=256) (width:=16) ht (Nat.blt_eq.mpr (by omega)) s2 data rfl
    (by decide) (.inl rfl) shape (by omega) ?_
  exact store (off:=384) (width:=16) ht hp s3 data rfl
    (by decide) (.inl rfl) shape (by omega) next

end Lachesis.FA4SplitContext.Corr
