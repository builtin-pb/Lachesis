import Kernels.FA4SplitContext.FTileBytes
import Kernels.FA4SplitContext.MatrixKeep

/-! # Bulk destinations, zero fill and completion avoid the announcement -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb : Nat}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}
  (H : History c S p f a) (ht : t.1.val = 1)

private theorem copies {ps m a} {e : Env Reg Location}
    (h : e.copies s (.sp .shared) (.sp .global) addr a m (.tile bs) = some ps)
    (floor : 3456 ≤ addr) : ∀ p ∈ ps, 3456 ≤ p.2 := by
  simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,↓reduceIte] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  exact rows_floor floor h

include H ht
set_option maxHeartbeats 1400000 in
theorem bulk_far (hd : s.val (S.prog.env t) dst = some addr)
    (hm : s.val (S.prog.env t) sig = some mb) (floor : 3456 ≤ addr) (out : avoids mb 8)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Only keep r := by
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
      (hit : l ∈ fp) : Outside keep l := by
    obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,loc⟩ := mapM_mem mem _ hit
    exact global_outside H loc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a,b,cm,lm,eq,_,hb,hcm,hlm,_,step⟩ := bulk_unit h hi
  cases hd.symm.trans eq
  have at_ : b = some mb := by simpa [hm] using hb.symm
  subst b
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,hp,hls,hld,hlf,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact glob (hlm _ rfl).1 hl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  have place {qs : List (Option Nat × Nat)} {fp : List Location}
      (read : (qs.mapM fun p => (some p.2).bind ((S.prog.env t).locate (.sp .shared) 1)) = some fp)
      (part : ∀ p ∈ qs, p ∈ ps) (hit : l ∈ fp) : Outside keep l := by
    obtain ⟨p,hp',loc⟩ := mapM_mem read _ hit
    have := copies hp floor p (part _ hp')
    exact away_loc H ht (.inl rfl) loc (.inr (by omega))
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · simp only [List.mem_map, Option.mem_toList] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    exact glob (hlm _ rfl).1 hl
  · obtain ⟨_,_,loc⟩ := mapM_mem hls l hl
    exact global_outside H loc
  · exact place hld (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1) hl
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    exact away_bytes H ht (.inl rfl) read out l hl
  exact place hlf (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1) hl

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
