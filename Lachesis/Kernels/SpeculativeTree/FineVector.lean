import Kernels.SpeculativeTree.FineRead
import Kernels.SpeculativeTree.LoopCore

/-! # PC 308–324. A full accepted path never touched this draft row,
so the zero initialized registers do the job of the omitted load. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path arrayIndex token tokens weights fourRead)
open FinalShared (dynName scalarName read write)
open CoarseStage (best pref scaled crossing limit)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j k m c : Nat} {x : Batch}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def raw (x : Batch) (b c u : Nat) (a : Tensor) (i : Nat) :=
  if base c u < x.vocab then token x b a (base c u+i) else 0

def at325 (x : Batch) (t : S.Thread) (c : Nat) : Regs :=
  let u := t.2.2.val
  let f := raw x t.2.1.val c u
  [(231,f .target 0),(232,f .target 1),(233,f .target 2),(234,f .target 3),
    (226,f .draft 0),(225,f .draft 1),(224,f .draft 2),(223,f .draft 3),
    (229,base c u),(221,c),(2,u%32)] ++ lastRegs x t

def vectorEvents (x : Batch) (t : S.Thread) (c j : Nat) :=
  let b := t.2.1.val
  let u := t.2.2.val
  let i := arrayIndex x b c u
  if base c u < x.vocab then
    argEvents (S:=S) t.1 2 j 1 ++
    [(j+11,fourRead (S:=S) x t .target i (tokens x b c u .target))] ++
    if x.depth-1 = (path x b).accepted.length then []
    else argEvents (S:=S) t.1 3 (j+13) 1 ++ [(j+16,fourRead (S:=S) x t .draft i (tokens x b c u .draft))]
  else []

def cost (x : Batch) (b c u : Nat) :=
  if base c u < x.vocab then
    if x.depth-1 = (path x b).accepted.length then 13 else 17
  else 0

include H

theorem vector (ht : t.1.val%3 = 2) (hc : c < (calls (t.1.val/3)).chunks)
    (ok : VectorReads (S:=S) (calls (t.1.val/3)) t c allow)
    (params : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
    (P : T.Walk j j (if base c t.2.2.val < (calls (t.1.val/3)).vocab then 308 else 325) 2
      (at308 (calls (t.1.val/3)) t c) []) :
    let x := calls (t.1.val/3)
    T.Walk j (j+cost x t.2.1.val c t.2.2.val) 325 2 (at325 x t c) (vectorEvents x t c j) := by
  intro x
  let b := t.2.1.val
  let u := t.2.2.val
  let r := row x b*x.vocab
  let i := arrayIndex x b c u
  let m := (path x b).accepted.length
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  obtain ⟨hb,hu⟩ := (H.thread_lt t).2.2 ht
  change b < x.size at hb
  change u < 1024 at hu
  change c < x.chunks at hc
  change T.Walk j j (if base c u < x.vocab then 308 else 325) 2 (at308 x t c) [] at P
  by_cases active : base c u < x.vocab
  case neg =>
    rw [ite_eq_right active] at P
    simp only [at325,raw,cost,vectorEvents,show ¬base c t.2.2.val < x.vocab from active,↓reduceIte]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [ite_eq_left active] at P
  have hd : 0 < x.depth ∧ x.depth < 2^32 := ⟨hx.depth.1,hx.depth.2.1⟩
  have hm : m ≤ x.depth-1 := (Chunk.path_info hx hb).2.1
  have hr : r < 2^32 := Chunk.off_lt hx hb
  have hv : 4096*c+4*u+3 < 2^32 := (hx.vector_lt hc hu).1
  have hi : i < x.rows*x.vocab :=
    lt_of_lt_of_le (show i < i+4 by omega) (Chunk.index_lt (a:=.target) hx hb hc hu active (.inl rfl))
  have hi' : i < 2^32 := hi.trans_le (hx.rows32.trans (by decide))
  have ha := H.addr_lt64 t .target i hi
  have ha' := H.addr_lt64 t .draft i hi
  have P := H.args (a:=2) (l:=1) (r:=235) (t:=t) P h (by decide)
    (by rw [H.final_program ht];exact finalText.at308) params
  have arg : S.launches[t.1].ℓ.arg 2 = x.ptr .target := by
    rw [KLaunch.arg,(H.final_shape ht).2.2.2]
    rfl
  change T.Walk j (j+1) 309 2 ((235,S.launches[t.1].ℓ.arg 2)::at308 x t c)
    (argEvents (S:=S) t.1 2 j 1) at P
  rw [arg] at P
  have P := P.alu (ns:=[x.depth,4294967295]) (w:=x.depth-1) h rfl rfl rfl rfl rfl
    (by rw [a_add];omega)
  have P := P.alu (ns:=[x.depth-1,m]) (w:=ind (x.depth-1=m)) h rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt (by omega : x.depth-1 < 2^32),Nat.mod_eq_of_lt (by omega : m < 2^32)])
  have P := P.alu (ns:=[4096*c]) (w:=4096*c) h rfl rfl rfl rfl rfl
    (by rw [a_cvt];omega)
  have P := P.alu (ns:=[4*u]) (w:=4*u) h rfl rfl rfl rfl rfl
    (by rw [a_cvt];omega)
  have P := P.alu (ns:=[r,4294967295]) (w:=r) h rfl rfl rfl rfl rfl
    (by rw [a_low (w:=64) (y:=4294967295) (k:=32) rfl (by decide),Nat.mod_eq_of_lt hr])
  have P := P.alu (ns:=[r,4*u]) (w:=r+4*u) h rfl rfl rfl rfl rfl
    (by rw [a_add];omega)
  have P := P.alu (ns:=[r+4*u,4096*c]) (w:=i) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)];unfold i arrayIndex base r;omega)
  have P := P.alu (ns:=[x.ptr .target]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[i,2]) h rfl rfl rfl rfl rfl (Loop.shift2 hi')
  have P := P.alu (ns:=[x.ptr .target,4*i]) (w:=x.addr .target i) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt ha)
  have P := loadFour H ht hc ok (a:=.target) (.inl rfl) active P rfl rfl (Loop.disp rfl ha)
  have P := P.branch (w:=ind (x.depth-1=m)) h rfl rfl rfl
  have a : base c t.2.2.val < x.vocab := active
  simp only [cost,at325,raw,vectorEvents,a,↓reduceIte]
  by_cases full : x.depth-1=m
  · rw [ind_one full,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    have he : x.depth-1=(path x t.2.1.val).accepted.length := full
    rw [ite_eq_left he,ite_eq_left he,List.append_nil]
    simp only [Chunk.draft_zero (b:=t.2.1.val) hx hb full]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ind_zero full,ite_eq_left rfl] at P
    have P := H.args (a:=3) (l:=1) (r:=246) (t:=t) P h (by decide)
      (by rw [H.final_program ht];exact finalText.at321) params
    have arg3 : S.launches[t.1].ℓ.arg 3 = x.ptr .draft := by
      rw [KLaunch.arg,(H.final_shape ht).2.2.2]
      rfl
    simp only [argRegs,show List.range 1 = [0] from rfl,List.foldl_cons,List.foldl_nil,
      Nat.add_zero,arg3] at P
    have P := P.alu (ns:=[x.ptr .draft]) h rfl rfl rfl rfl rfl (a_mov _)
    have P := P.alu (ns:=[x.ptr .draft,4*i]) (w:=x.addr .draft i) h rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt ha')
    have P := loadFour H ht hc ok (a:=.draft) (.inr rfl) active P rfl rfl (Loop.disp rfl ha')
    have he : ¬x.depth-1=(path x t.2.1.val).accepted.length := full
    rw [ite_eq_right he,ite_eq_right he]
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
