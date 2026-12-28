import Kernels.FA4SplitContext.PrepareFields
import Kernels.FA4SplitContext.TileParam
import Kernels.FA4SplitContext.TilePrologue

/-! # The actual forward parameters, F51–75

Paired loads fix both words even when only the first is subsequently used. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def arguments {S : Launches} (c : FA4SplitContext.Call) (t : S.Thread) :=
  [read 0 (field t 3 32 8) ((S.launches[t.1].ℓ.arg 3).field 32 8),
   read 1 (field t 3 24 8) ((S.launches[t.1].ℓ.arg 3).field 24 8),
   read 2 (field t 3 16 4) ((S.launches[t.1].ℓ.arg 3).field 16 4),
   twins 3 (field t 3 8 4) (field t 3 12 4) ((S.launches[t.1].ℓ.arg 3).field 8 4) ((S.launches[t.1].ℓ.arg 3).field 12 4),
   read 4 (field t 3 0 8) ((S.launches[t.1].ℓ.arg 3).field 0 8),
   read 5 (field t 4 16 8) ((S.launches[t.1].ℓ.arg 4).field 16 8),
   twins 6 (field t 4 8 4) (field t 4 12 4) ((S.launches[t.1].ℓ.arg 4).field 8 4) ((S.launches[t.1].ℓ.arg 4).field 12 4),
   read 7 (field t 4 0 8) ((S.launches[t.1].ℓ.arg 4).field 0 8),
   read 8 (field t 5 40 8) ((S.launches[t.1].ℓ.arg 5).field 40 8),
   read 9 (field t 5 32 8) ((S.launches[t.1].ℓ.arg 5).field 32 8),
   read 10 (field t 5 24 8) ((S.launches[t.1].ℓ.arg 5).field 24 8),
   twins 11 (field t 5 8 4) (field t 5 12 4) ((S.launches[t.1].ℓ.arg 5).field 8 4) ((S.launches[t.1].ℓ.arg 5).field 12 4),
   read 12 (field t 5 0 8) ((S.launches[t.1].ℓ.arg 5).field 0 8),
   read 13 (field t 6 32 8) ((S.launches[t.1].ℓ.arg 6).field 32 8),
   read 14 (field t 6 24 8) ((S.launches[t.1].ℓ.arg 6).field 24 8),
   twins 15 (field t 6 8 4) (field t 6 12 4) ((S.launches[t.1].ℓ.arg 6).field 8 4) ((S.launches[t.1].ℓ.arg 6).field 12 4),
   read 16 (field t 6 0 8) ((S.launches[t.1].ℓ.arg 6).field 0 8),
   read 17 (field t 7 0 8) ((S.launches[t.1].ℓ.arg 7).field 0 8),
   read 18 (field t 8 0 8) ((S.launches[t.1].ℓ.arg 8).field 0 8),
   read 22 (field t 20 0 8) (c.base .cuQ),
   read 23 (field t 21 0 8) (c.base .counts),
   read 24 (field t 22 0 8) (c.base .counter)]

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 16384 in
theorem load_args {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 25 0 (loaded c t.2.2.val t.2.1.val) tail) :
    Walk (S.prog.env t) (n+25) 0 0 (initial t.2.2.val t.2.1.val c.grid) (arguments c t ++ tail) := by
  have code := text H ht
  have G := layout H ht
  have B := H.contract.selection.1
  have q := (G.data .cuQ (by simp) 0 (by change 4 ≤ 4*(c.batch+1); omega)).2
  have d := (G.data .counts (by simp) 0 (by change 4 ≤ 4*c.batch; omega)).2
  have a := (G.data .counter (by simp) 0 le_rfl).2
  refine getN (pc:=0) code rfl rfl rfl
    (at_field H ht (j:=3) (off:=32) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=1) code rfl rfl rfl
    (at_field H ht (j:=3) (off:=24) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=2) code rfl rfl rfl
    (at_field H ht (j:=3) (off:=16) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine get2From (pc:=3) code rfl rfl rfl (pair_bytes
    (at_field H ht (j:=3) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=3) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=3) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)) (field_small _ _ _) (field_small _ _ _) ?_
  refine getN (pc:=4) code rfl rfl rfl
    (at_field H ht (j:=3) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=5) code rfl rfl rfl
    (at_field H ht (j:=4) (off:=16) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine get2From (pc:=6) code rfl rfl rfl (pair_bytes
    (at_field H ht (j:=4) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=4) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=4) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)) (field_small _ _ _) (field_small _ _ _) ?_
  refine getN (pc:=7) code rfl rfl rfl
    (at_field H ht (j:=4) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=8) code rfl rfl rfl
    (at_field H ht (j:=5) (off:=40) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=9) code rfl rfl rfl
    (at_field H ht (j:=5) (off:=32) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=10) code rfl rfl rfl
    (at_field H ht (j:=5) (off:=24) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine get2From (pc:=11) code rfl rfl rfl (pair_bytes
    (at_field H ht (j:=5) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=5) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=5) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)) (field_small _ _ _) (field_small _ _ _) ?_
  refine getN (pc:=12) code rfl rfl rfl
    (at_field H ht (j:=5) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=13) code rfl rfl rfl
    (at_field H ht (j:=6) (off:=32) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=14) code rfl rfl rfl
    (at_field H ht (j:=6) (off:=24) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine get2From (pc:=15) code rfl rfl rfl (pair_bytes
    (at_field H ht (j:=6) (off:=8) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=6) (off:=8) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)
    (at_field H ht (j:=6) (off:=12) (width:=4) (by decide) (by decide) rfl rfl (by decide) rfl)) (field_small _ _ _) (field_small _ _ _) ?_
  refine getN (pc:=16) code rfl rfl rfl
    (at_field H ht (j:=6) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=17) code rfl rfl rfl
    (at_field H ht (j:=7) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine getN (pc:=18) code rfl rfl rfl
    (at_field H ht (j:=8) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) (field_small _ _ _) ?_
  refine Go.alu (pc:=19) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=20) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=21) code rfl rfl rfl rfl rfl rfl ?_
  refine getN (pc:=22) (v:=c.base .cuQ) code rfl rfl rfl
    (at_field H ht (j:=20) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) q ?_
  refine getN (pc:=23) (v:=c.base .counts) code rfl rfl rfl
    (at_field H ht (j:=21) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) d ?_
  refine getN (pc:=24) (v:=c.base .counter) code rfl rfl rfl
    (at_field H ht (j:=22) (off:=0) (width:=8) (by decide) (by decide) rfl rfl (by decide) rfl) a ?_
  refine Go.sel ?_ next
  simp only [show S.launches[t.1].ℓ.arg = f.ℓ.arg from congrArg (fun a : Launched => a.ℓ.arg) (second H ht)]
  obtain ⟨v,v0,v1,v2,s0,s1,w,n,columns,stride,o,r,u,h,z,l,q0,q1,q2,cq,ck,_⟩ := H.contract.forwardArgs
  simp only [v,v0,v1,v2,s0,s1,w,n,columns,stride,o,r,u,h,z,l,q0,q1,q2,cq,ck]
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.load_args
