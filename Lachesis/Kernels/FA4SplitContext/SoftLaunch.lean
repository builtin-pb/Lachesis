import Kernels.FA4SplitContext.SoftConfigure
import Kernels.FA4SplitContext.SoftIdle
import Kernels.FA4SplitContext.SoftDrive
import Kernels.FA4SplitContext.SoftMail
import Kernels.FA4SplitContext.CombinePoint

/-! # The softmax warp's script from stream entry through exit -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 1300000
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n : Nat} {tail : List (Entry Location)}

noncomputable def initialScan (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  startup c f t (t.2.2.val/32) ++
    scan (S.prog.env t) c t.2.2.val (some 1,.wg t.2.1.val (t.2.2.val/128))
      (words c p.ℓ) (params t)

noncomputable def standby (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  initialScan c p f t ++ closing t 1

noncomputable def priorBlock (p f : Launched) (t : S.Thread) (B : Block c) :=
  initialScan c p f t ++ choices (S.prog.env t) c (params t) B.b ++
    read 2352 (params t 12) 0x3e47c895 :: prefixes p B

noncomputable def trace (p f : Launched) (t : S.Thread) (B : Block c) (D : Transcript) :=
  priorBlock p f t B ++ blocks f t B D 0 0 ++ pickup t c.batch 0 (0+size B)

def fuel (B : Block c) := 18+340*(size B-1)+927

variable (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
include H ht hw

theorem start_path
    (next : Walk (S.prog.env t) n 2229 (meets t.2.2.val+9)
      (endsAt c (S.prog.env t).lane t.2.1.val (.soft t.2.2.val)) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (Prepare.script (S.prog.env t)) (n+255)
      (S.prog.env t).start (initialScan c p f t ++ tail) := by
  rw [initialScan,List.append_assoc]
  refine begin_walk H ht hw ?_
  exact initial (Tile.text H ht) H.contract (Tile.layout H ht) hw (lane t)
    (units H ht).2.2 (units H ht).1 next

theorem standby_path (ended : c.tickets c.batch ≤ t.2.1.val) :
    ∃ z, Nonempty (Combine.Path H t (standby c p f t) z 290) := by
  obtain ⟨z,steps⟩ := H.issued.1 t
  exact ⟨z,segment (start_path H ht hw (idle (n:=0) H ht hw ended)) steps⟩

theorem path (B : Block c) (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val)
    (D : Transcript) :
    ∃ st, Nonempty (Combine.Path H t (trace p f t B D) st (fuel B)) := by
  obtain ⟨st,steps⟩ := H.issued.1 t
  refine ⟨st,segment ?_ steps⟩
  have code := Tile.text H ht
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner] at ticket
  obtain ⟨lo,hi,_,_,s⟩ := ticket
  simp only [trace,priorBlock,List.append_assoc,List.cons_append]
  refine start_path H ht hw ?_
  refine select code H.contract (Tile.layout H ht) B.hb lo hi ?_
  refine divide code H.contract hw B.hb lo hi ?_
  rw [s]
  refine configure H ht hw ?_
  refine bounds H ht ?_
  refine process (n:=15) H ht hw ?_
  exact receive (n:=0) H ht hw

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.path
