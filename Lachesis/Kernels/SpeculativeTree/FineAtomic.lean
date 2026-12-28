import Kernels.SpeculativeTree.FineMin
import Kernels.SpeculativeTree.FineEdge

/-! # PC 582–594. One atomic minimum per change of the comparison. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

structure Proposals where
  old : Nat → Val
  sync : Told

def minSteps (x : Batch) (t : S.Thread) (c : Nat) :=
  let f := fun i => more (changeAt x t.2.1.val c (base c t.2.2.val+i))
  9+f 0+f 1+f 2+f 3

def Proposals.events (d : Proposals) (x : Batch) (t : S.Thread) (c j : Nat) :=
  let z := base c t.2.2.val
  let f := fun i => changeAt x t.2.1.val c (z+i)
  let p := fun i j => propose t j (z+i) (f i) (d.old i)
  let k := j+1+more (f 0)
  let l := k+3+more (f 1)
  let m := l+2+more (f 2)
  let r := m+2+more (f 3)
  p 0 j ++ p 1 (k+2) ++ p 2 (l+1) ++ p 3 (m+1) ++
    [(r,Dispatch.barrier (S:=S) t (warpMeets t+2) 594 d.sync)]

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
include H

theorem atomics (ht : t.1.val%3 = 2) (hc : c < (calls (t.1.val/3)).chunks)
    (ok : BarAt (S:=S) t (warpMeets t+2) 594 allow)
    (p : T.Walk j j 582 (warpMeets t+2) (at582 (calls (t.1.val/3)) t c y) []) :
    let x := calls (t.1.val/3)
    ∃ d : Proposals, T.Walk j (j+minSteps x t c) 595 (warpMeets t+3) (at595 x t c y)
      (d.events x t c j) := by
  intro x
  let b := t.2.1.val
  let u := t.2.2.val
  let z := base c u
  let f := fun i => changeAt x b c (z+i)
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hz : 4096*c ≤ z := by unfold z base;omega
  have hv : z+3 < 2^32 := ((H.inputs t.1).vector_lt hc hu).1
  have h := H.final_text (t:=t) ht
  obtain ⟨a,q⟩ := conditional H ht (z:=z) (change:=f 0) p rfl rfl rfl rfl (by omega) rfl rfl
  have q := q.alu (ns:=[ind (hit x b c (z+1)),ind (hit x b c z)]) h rfl rfl rfl rfl rfl
    (xor_step x b hz)
  have q := q.alu (ns:=[ind (f 1)]) h rfl rfl rfl rfl rfl ind_not
  obtain ⟨b',q⟩ := conditional H ht (z:=z+1) (change:=f 1) q rfl rfl rfl rfl (by omega) rfl rfl
  have q := q.alu (ns:=[ind (f 2)]) h rfl rfl rfl rfl rfl ind_not
  obtain ⟨c',q⟩ := conditional H ht (z:=z+2) (change:=f 2) q rfl rfl rfl rfl (by omega) rfl rfl
  have q := q.alu (ns:=[ind (f 3)]) h rfl rfl rfl rfl rfl ind_not
  obtain ⟨d,q⟩ := conditional H ht (z:=z+3) (change:=f 3) q rfl rfl rfl rfl hv rfl rfl
  obtain ⟨bar,q⟩ := barrier q h rfl rfl ok
  refine ⟨⟨fun i => [a,b',c',d].getD i (.num 0),bar⟩,?_⟩
  rw [show j+minSteps x t c =
      j+1+more (f 0)+3+more (f 1)+2+more (f 2)+2+more (f 3)+1 by
    unfold minSteps
    change j+(9+more (f 0)+more (f 1)+more (f 2)+more (f 3)) = _
    omega]
  exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
