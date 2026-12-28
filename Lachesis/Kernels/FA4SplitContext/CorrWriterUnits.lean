import Kernels.FA4SplitContext.CorrWriters

/-! # Only the bulk copy units write the region above the statistics arrays -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Output
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb pc : Nat}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht
set_option maxHeartbeats 1400000 in
theorem bulk
    (hd : s.val (S.prog.env t) dst = some addr) (floor : 3456 ≤ addr)
    (hm : s.val (S.prog.env t) sig = some mb) (out : control mb 8)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Writers t pc r := by
  refine ⟨?_,?_⟩
  · intro st hst b he
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  intro us hu x hx wr cta j yes hit
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a,b,cm,lm,eq,_,hb,hcm,hlm,_,step⟩ := bulk_unit h hi
  cases hd.symm.trans eq
  have at_ : b = some mb := by simpa [hm] using hb.symm
  subst b
  cases hcm
  rcases step with ⟨fp,rfl,rfl⟩|⟨w,ad,lb,ps,ls,ld,lf,hw,hp,hls,hld,hlf,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    cases wr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  have place {qs : List (Option Nat × Nat)} {fp : List Location}
      (read : (qs.mapM fun p => (some p.2).bind ((S.prog.env t).locate (.sp .shared) 1)) = some fp)
      (part : ∀ p ∈ qs, p ∈ ps) (hit : atByte cta j ∈ fp) : t.2.1.val=cta ∧ 2432 ≤ j := by
    obtain ⟨p,hp',loc⟩ := mapM_mem read _ hit
    have high := Tile.copies hp floor p (part _ hp')
    obtain ⟨j',eq,same⟩ := window H ht (.inl rfl) loc
    simp only [atByte,Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true] at same
    exact ⟨same.1.symm,by omega⟩
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · simp only [List.mem_map, Option.mem_toList] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    cases wr
  · cases wr
  · exact place hld (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1) hit
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    exact (outside yes (ctrl_bytes H ht (.inl rfl) read out _ hit)).elim
  exact place hlf (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1) hit

set_option maxHeartbeats 1100000 in
theorem matrix
    {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)}
    (hs : Instr.step (S.prog.env t) s u v (.mma .f16 rd o ra aT rb ri ms none en) =
      some (r,z)) : Writers t pc r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := hs
  refine ⟨?_,?_⟩
  · intro st hst b hb
    obtain rfl := List.mem_singleton.mp hst
    simp at hb
  intro bs hb e he wr cta j yes hit
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,hr,d,which,_,hd,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
    cases wr
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? which)
  unfold Env.mmaCells at hd
  obtain ⟨_,_,q⟩ := mapM_mem hd _ hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at q
  obtain ⟨_,loc,same⟩ := q
  apply False.elim
  apply outside (x:=cta) yes
  rw [← same]
  exact tensor_outside loc

end Lachesis.FA4SplitContext.Corr.Fix.Output
