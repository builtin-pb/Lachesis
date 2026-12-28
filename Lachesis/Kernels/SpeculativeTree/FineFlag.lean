import Kernels.SpeculativeTree.FineTests

/-! # PC 568–572. Exchange the comparison of each thread's last token. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow Lachesis.Float
open Chunk (base weights)
open CoarseStage (scaled)
open FinalShared (dynName)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

def back (x : Batch) (b c u : Nat) := ind (hit x b c (base c u+3))

def byte (t : S.Thread) (u : Nat) :=
  AllReduce.sharedBytes t.1.val t.2.1.val dynName (1024+u) 1

def flagWrite (t : S.Thread) (v : Nat) : Record :=
  ⟨[[.acc ⟨byte t t.2.2.val,.write .weak v⟩]],[]⟩

def flagEvents (x : Batch) (t : S.Thread) (c j : Nat) (d : Told) :=
  [(j+19,flagWrite t (back x t.2.1.val c t.2.2.val)),
   (j+20,Dispatch.barrier (S:=S) t (warpMeets t) 572 d)]

def at573 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  (523,7184+t.2.2.val)::at568 x t c y

theorem back_lt (x : Batch) (b c u : Nat) : back x b c u < 2^(8*1) := by
  unfold back ind
  split <;> decide

include H
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem flags (ht : t.1.val%3 = 2)
    (hy : f32.ex false y = f32.ex false (scaled x t.2.1.val))
    (ok : BarAt (S:=S) t (warpMeets t) 572 allow)
    (p : T.Walk j j 552 (warpMeets t) (at552 x t c y) []) :
    ∃ d, T.Walk j (j+21) 573 (warpMeets t+1) (at573 x t c y) (flagEvents x t c j d) := by
  let b := t.2.1.val
  let u := t.2.2.val
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have h := H.final_text (t:=t) ht
  have q := comparisons H ht hy p
  have q := q.alu (ns:=[1,0,back x b c u]) (w:=back x b c u) h rfl rfl rfl rfl rfl
    (a_sel_ind ..)
  have q := q.alu (ns:=[7184]) h rfl rfl rfl rfl rfl (a_mov _)
  have q := q.alu (ns:=[7184,u]) (w:=7184+u) h rfl rfl rfl rfl rfl
    (by rw [a_add];omega)
  have mem : (S.prog.env t).elems (.sp .shared) 1 1 (7184+(1024+u)) =
      some [byte t u] := FinalShared.dynamic H ht (k:=1) (u:=1) (o:=1024+u)
      (by decide) (by omega) (Nat.mod_one _) rfl
  have q := q.put (xs:=[back x b c u]) h rfl rfl
    (by exact congrArg some (ofInt_add (a:=7184+u) (j:=1024) (w:=32) (by omega) (by omega))) rfl mem
  obtain ⟨d,q⟩ := barrier q h rfl rfl ok
  refine ⟨d,?_⟩
  simp only [writeVec,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
    Nat.mod_eq_of_lt (back_lt x b c u)] at q
  exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
