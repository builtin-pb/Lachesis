import Kernels.FA4SplitContext.FTileBytes
import Kernels.FA4SplitContext.MatrixOrigins

/-! # Bulk destinations, zero fill and completion avoid tensor memory -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb : Nat}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht
set_option maxHeartbeats 1400000 in
theorem bulk_far (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Absent r := by
  refine ⟨?_,?_⟩
  · intro st hst b he
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  intro us hu x hx l hl
  have glob {fp : List Location} {a} (read : (S.prog.env t).bytes (.sp .global) 128 128 a = some fp)
      (hit : l ∈ fp) : Away l := by
    obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,loc⟩ := mapM_mem mem _ hit
    exact global_outside H loc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a,b,cm,lm,eq,_,hb,hcm,hlm,_,step⟩ := bulk_unit h hi
  obtain ⟨mb,_,rfl⟩ := Option.map_eq_some_iff.mp (by simpa using hb : ((s.val (S.prog.env t) sig).map some) = some b)
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,hp,hls,hld,hlf,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact glob (hlm _ rfl).1 hl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  have place {qs : List (Option Nat × Nat)} {fp : List Location}
      (read : (qs.mapM fun p => (some p.2).bind ((S.prog.env t).locate (.sp .shared) 1)) = some fp)
      (hit : l ∈ fp) : Away l := by
    obtain ⟨p,hp',loc⟩ := mapM_mem read _ hit
    obtain ⟨_,_,rfl⟩ := window H ht (.inl rfl) loc
    simp [Away]
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · simp only [List.mem_map, Option.mem_toList] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    exact glob (hlm _ rfl).1 hl
  · obtain ⟨_,_,loc⟩ := mapM_mem hls l hl
    exact global_outside H loc
  · exact place hld hl
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,loc⟩ := mapM_mem mem _ hl
    obtain ⟨_,_,rfl⟩ := window H ht (.inl rfl) loc
    simp [Away]
  exact place hlf hl

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
