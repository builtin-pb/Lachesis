import Kernels.FA4SplitContext.CombineHistory
import Kernels.FA4SplitContext.CombineFeeds
import Kernels.FA4SplitContext.TileParam
import Kernels.FA4SplitContext.PrepareFields

/-! # Combine parameters as the host supplied them

C48 and C51 each load a pair. Both words occupy distinct byte ranges
in an eight-byte aligned field. The script fixes both register values.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
  {pc n m : Nat} {regs : Regs} {tail : List (Entry (Option Nat × Loc))}

include H in
theorem kernel : a.d = combine.program := by
  have ds := H.ds
  simp only [programs,List.cons.injEq] at ds
  exact ds.2.2.1.symm

noncomputable def param (t : S.Thread) (a : Launched) (pc i o k : Nat) :=
  read pc (paramBytes (S:=S) t.1 (argVar combine.program i) o k) ((a.ℓ.arg i).field o k)

noncomputable def pair (t : S.Thread) (a : Launched) (pc i : Nat) :=
  let data := paramBytes (S:=S) t.1 (argVar combine.program i)
  twins pc (data 8 4) (data 12 4) ((a.ℓ.arg i).field 8 4) ((a.ℓ.arg i).field 12 4)

noncomputable def args (t : S.Thread) (a : Launched) :=
  [param t a 0 0 40 8,
   param t a 1 0 32 8,
   param t a 2 0 24 8,
   param t a 3 0 16 4,
   param t a 4 0 0 8,
   param t a 5 1 32 8,
   param t a 6 1 24 8,
   param t a 7 1 0 8,
   param t a 8 2 24 8,
   param t a 9 2 16 8,
   pair t a 10 2,
   param t a 11 2 0 8,
   param t a 12 3 16 8,
   pair t a 13 3,
   param t a 14 3 0 8,
   param t a 15 4 0 8,
   param t a 16 5 0 8,
   param t a 17 11 0 4,
   param t a 18 13 0 8]

include H ht

theorem param_mem {i o k : Nat}
    (decl : combine.program.params[i]? = some (argVar combine.program i))
    (fits : 0 < k ∧ (argVar combine.program i).align % k = 0 ∧ o % k = 0 ∧
      o+k ≤ (argVar combine.program i).size) :
    (S.prog.env t).bytes (.sp .param) k k ((argVar combine.program i).base+o) =
      some (paramBytes (S:=S) t.1 (argVar combine.program i) o k) := by
  obtain ⟨hk,al,ho,he⟩ := fits
  have mem : argVar combine.program i ∈ S.launches[t.1].d.params := by
    rw [H.third ht,kernel H]
    exact List.mem_of_getElem? decl
  exact H.param_bytes t mem hk al ho he

theorem pair_mem {i : Nat} (hi : i = 2 ∨ i = 3) :
    (S.prog.env t).elems (.sp .param) 4 2 ((argVar combine.program i).base + 8) =
      some [paramBytes (S:=S) t.1 (argVar combine.program i) 8 4,
        paramBytes (S:=S) t.1 (argVar combine.program i) 12 4] := by
  let v := argVar combine.program i
  have mem : v ∈ S.launches[t.1].d.params := by
    rw [H.third ht,kernel H]
    unfold v
    rcases hi with rfl|rfl
    · exact List.mem_of_getElem? (i:=2) rfl
    · exact List.mem_of_getElem? (i:=3) rfl
  have align : v.align = 8 ∧ 16 ≤ v.size := by
    unfold v
    rcases hi with rfl|rfl <;> decide
  obtain ⟨hal,hsize⟩ := align
  have l := H.param_bytes t mem (by decide : 0 < 4) (by rw [hal])
    (by decide : 8 % 4 = 0) (by omega)
  have r := H.param_bytes t mem (by decide : 0 < 4) (by rw [hal])
    (by decide : 12 % 4 = 0) hsize
  have both := H.param_bytes t mem (by decide : 0 < 8) (by rw [hal])
    (by decide : 8 % 8 = 0) hsize
  exact Tile.pair_bytes both l r

private theorem param_step {i o k x : Nat}
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.ld .weak (.sp .param) k [x]
      (.imm ((argVar combine.program i).base + o))))
    (decl : combine.program.params[i]? = some (argVar combine.program i))
    (fits : 0 < k ∧ (argVar combine.program i).align % k = 0 ∧ o % k = 0 ∧
      o+k ≤ (argVar combine.program i).size)
    (next : Walk (S.prog.env t) n (pc+1) m ((x,(a.ℓ.arg i).field o k)::regs) tail) :
    Walk (S.prog.env t) (n+1) pc m regs (param t a pc i o k :: tail) := by
  exact getN (H.combine_text ht) hp line rfl (param_mem H ht decl fits)
    (field_small _ _ _) next

private theorem pair_step {i x y : Nat}
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.ld .weak (.sp .param) 4 [x,y]
      (.imm ((argVar combine.program i).base + 8))))
    (hi : i = 2 ∨ i = 3)
    (next : Walk (S.prog.env t) n (pc+1) m
      ((y,(a.ℓ.arg i).field 12 4)::(x,(a.ℓ.arg i).field 8 4)::regs) tail) :
    Walk (S.prog.env t) (n+1) pc m regs (pair t a pc i :: tail) := by
  exact get2N (H.combine_text ht) hp line (pair_mem H ht hi)
    (field_small _ _ _) (field_small _ _ _) next

omit ht in
theorem batch_field : (a.ℓ.arg 11).field 0 4 = a.ℓ.arg 11 := by
  have ha : a.ℓ.Admits a.d := (H.accepts.2.1 _ (by rw [H.launches]; simp)).2.1
  rw [kernel H] at ha
  exact KLaunch.field_arg ha (i:=11) (q:=argVar combine.program 11) rfl

def initial (tid x : Nat) : Regs := [(0,tid),(1,x),(2,tid%32)]

def frame (c : FA4SplitContext.Call) : Regs :=
  [(3,128),(4,2048*c.queries),(5,2048),(6,16),(7,c.base .part),(8,c.queries),
   (9,16*c.queries),(10,c.base .logs),(11,128),(12,2048),(13,c.queries),(14,16),
   (15,c.base .out),(16,c.queries),(17,c.queries),(18,16),(19,c.base .lse),
   (20,c.base .cuQ),(21,c.base .counts),(22,c.batch),(23,c.base .cuQ)]

def loaded (c : FA4SplitContext.Call) (tid x : Nat) := frame c ++ initial tid x

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem load_args
    (next : Walk (S.prog.env t) n 19 m (loaded c t.2.2.val t.2.1.val) tail) :
    Walk (S.prog.env t) (n+19) 0 m (initial t.2.2.val t.2.1.val) (args t a ++ tail) := by
  refine param_step (pc:=0) (i:=0) (o:=40) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=1) (i:=0) (o:=32) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=2) (i:=0) (o:=24) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=3) (i:=0) (o:=16) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=4) (i:=0) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=5) (i:=1) (o:=32) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=6) (i:=1) (o:=24) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=7) (i:=1) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=8) (i:=2) (o:=24) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=9) (i:=2) (o:=16) H ht rfl rfl rfl (by decide) ?_
  refine pair_step (pc:=10) (i:=2) H ht rfl rfl (.inl rfl) ?_
  refine param_step (pc:=11) (i:=2) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=12) (i:=3) (o:=16) H ht rfl rfl rfl (by decide) ?_
  refine pair_step (pc:=13) (i:=3) H ht rfl rfl (.inr rfl) ?_
  refine param_step (pc:=14) (i:=3) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=15) (i:=4) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=16) (i:=5) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=17) (i:=11) (o:=0) H ht rfl rfl rfl (by decide) ?_
  refine param_step (pc:=18) (i:=13) (o:=0) H ht rfl rfl rfl (by decide) ?_
  obtain ⟨part,heads,f0,f1,f2,logs,g0,g1,out,rows,cols,k0,k1,lse,lr,lh,ls,q,d,batch,q'⟩ :=
    H.contract.combineArgs
  rw [batch_field H,part,heads,f0,f1,f2,logs,g0,g1,out,rows,cols,k0,k1,lse,lr,lh,ls,q,d,batch,q']
  exact Go.sel (b':=loaded c t.2.2.val t.2.1.val) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ next

end Lachesis.FA4SplitContext.CScan
