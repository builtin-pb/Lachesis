import Kernels.FA4SplitContext.SoftRange
import Kernels.FA4SplitContext.FBulk
import Kernels.FA4SplitContext.FMma
import Kernels.FA4SplitContext.FAlloc

/-! # The only asynchronous writes below 272 are signals -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb pc : Nat}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht
theorem away_loc {w : Win} {l : Location} {al : Nat} (win : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).locate w al addr = some l)
    (clear : 1296 ≤ addr) : Outside keep l := by
  obtain ⟨j,eq,rfl⟩ := window H ht win loc
  intro x i bad neq
  simp at neq
  have yes : keep (1024+i) := by
    simp only [keep,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq]
    omega
  rw [yes] at bad
  contradiction

theorem away_elems {k m : Nat} {fp : List Location} {fps : List (List Location)}
    (loc : (S.prog.env t).elems (.sp .shared) k m addr = some fps) (clear : 1296 ≤ addr)
    (hf : fp ∈ fps) : ∀ l ∈ fp, Outside keep l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨i,hi,h⟩ := mapM_mem mem _ hf
  obtain ⟨j,hj,here⟩ := mapM_mem h l hl
  have lt := List.mem_range.mp hj
  have le := Nat.mul_le_mul_right k (show i+1 ≤ m from List.mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm m] at le
  exact away_loc H ht (.inl rfl) here (by omega)

set_option maxHeartbeats 1400000 in
theorem bulk_far (hd : s.val (S.prog.env t) dst = some addr)
    (hm : s.val (S.prog.env t) sig = some mb) (floor : 3456 ≤ addr) (out : valid false mb)
    (h : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Route t.2.1.val pc r := by
  refine ⟨?_,?_⟩
  · intro k st hs b he _
    have hst := List.mem_of_getElem? hs
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  have fired : Fired pc r := by
    obtain ⟨⟨rest,own,_⟩,_⟩ := cpBulk_own h
    refine ⟨_,_,own,?_⟩
    intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl rfl
  intro us hu x hx wr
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
      (part : ∀ p ∈ qs, p ∈ ps)  : ∀ l ∈ fp, Outside keep l := by
    intro l hit
    obtain ⟨p,hp',loc⟩ := mapM_mem read _ hit
    have := copies hp floor p (part _ hp')
    exact away_loc H ht (.inl rfl) loc (by omega)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hx
  rcases hx with ((hx|rfl|rfl)|hx)|⟨_,rfl⟩
  · simp only [List.mem_map, Option.mem_toList] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    cases wr
  · cases wr
  · left; exact place hld (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1)
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hx
    obtain ⟨fp,rfl,rfl⟩ := hx
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    obtain ⟨off,al,rfl,side⟩ := valid_word H ht (.inl rfl) out read
    exact .inr ⟨off,_,_,_,al,side.resolve_right (by decide),fired,rfl⟩
  left; exact place hlf (by intro p hp; rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.mp hp).1)

theorem commit_far {d : Src Reg} (zone : armed pc) (ha : s.val (S.prog.env t) d = some addr) (out : valid false addr)
    (step : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) : Route t.2.1.val pc r := by
  simp only [Instr.step,ha,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,us,hu,rfl,_⟩ := step
  have fired : Fired pc ⟨[us.map fun _ => .issue .commit],us⟩ := by
    refine ⟨_,_,rfl,?_⟩
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact .inr ⟨rfl,zone⟩
  refine ⟨?_,?_⟩
  · intro k st h b hb _
    have hs := List.mem_of_getElem? h
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  intro bs hbs b hb _
  obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
  obtain rfl := List.mem_singleton.mp hd
  simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨fp,hf,rfl⟩ := read
  obtain rfl := List.mem_singleton.mp hb
  obtain ⟨off,al,rfl,side⟩ := valid_word H ht (.inr rfl) out hf
  exact .inr ⟨off,_,_,_,al,side.resolve_right (by decide),fired,rfl⟩


omit H ht in
private theorem tensor {x : Mma} {k h} {ds : List Location}
    (hd : (S.prog.env t).mmaCells x some k h = some ds) : ∀ l ∈ ds, Outside keep l := by
  intro l hl
  unfold Env.mmaCells at hd
  obtain ⟨_,_,he⟩ := mapM_mem hd _ hl
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,loc,rfl⟩ := he
  exact tensor_outside loc

set_option maxHeartbeats 1100000 in
theorem mma_apart
    {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)}
    (hs : Instr.step (S.prog.env t) s u v (.mma .f16 rd o ra aT rb ri ms none en) =
      some (r,z)) : Route t.2.1.val pc r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := hs
  refine ⟨?_,?_⟩
  · intro k st h b hb _
    have hst := List.mem_of_getElem? h
    obtain rfl := List.mem_singleton.mp hst
    simp at hb
  intro bs hb e he wr
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,hr,d,which,_,hd,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
    contradiction
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? which)
  exact .inl (tensor hd)

end Lachesis.FA4SplitContext.Tile.Low
