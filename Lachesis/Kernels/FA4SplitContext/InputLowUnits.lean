import Kernels.FA4SplitContext.InputLowSites
import Kernels.FA4SplitContext.FVerified

/-! # Footprints of the low barriers and asynchronous writes

The only exceptions for an ordinary access are the two handle
instructions. Unit reads that do not write are treated separately
using the actual matrix operands. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb pc : Nat}
  {d dst src sig : Src Reg} {bs : List (List (Src Reg))}

structure Apart (pc : Nat) (r : Record) : Prop where
  own : pc=1362 ∨ pc=1364 ∨
    ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, Outside keep l
  unit : ∀ st ∈ r.unit, ∀ b ∈ st, b.op.writes → ∀ l ∈ b.fp, Outside keep l

theorem Apart.only (h : Only keep r) : Apart pc r :=
  ⟨.inr (.inr h.own), fun st hs b hb _ => h.unit st hs b hb⟩

theorem Apart.fail (h : Apart pc r) : Apart pc r.fail := by
  refine ⟨h.own.imp_right fun a => a.imp_right ?_,h.unit⟩
  intro own st hs b hb
  rcases List.mem_append.mp hs with yes|no
  · exact own st yes b hb
  obtain rfl := List.mem_singleton.mp no
  simp at hb

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem away_loc {w : Win} {l : Location} {al : Nat} (win : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).locate w al addr = some l)
    (clear : keep addr) : Outside keep l := by
  obtain ⟨j,eq,rfl⟩ := window H ht win loc
  intro x i bad neq
  simp at neq
  rw [eq,show j=i by omega,bad] at clear
  contradiction

theorem away_bytes {w : Win} {fp : List Location} {al : Nat}
    (win : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).bytes w al 8 addr = some fp) (clear : whole addr) :
    ∀ l ∈ fp, Outside keep l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨j,hj,here⟩ := mapM_mem mem l hl
  have lt := List.mem_range.mp hj
  apply away_loc H ht win here
  simp only [keep,whole,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at clear ⊢
  omega

theorem away_elems {k m : Nat} {fp : List Location} {fps : List (List Location)}
    (loc : (S.prog.env t).elems (.sp .shared) k m addr = some fps) (clear : 1340 ≤ addr)
    (hf : fp ∈ fps) : ∀ l ∈ fp, Outside keep l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨_,_,h⟩ := mapM_mem mem _ hf
  obtain ⟨_,_,here⟩ := mapM_mem h l hl
  exact away_loc H ht (.inl rfl) here (Bool.or_eq_true_iff.mpr (.inr (Nat.ble_eq.mpr (by omega))))

theorem commit (ha : s.val (S.prog.env t) d = some addr) (out : whole addr)
    (step : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) : Only keep r := by
  simp only [Instr.step,ha,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,us,hu,rfl,_⟩ := step
  refine ⟨?_,?_⟩
  · intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  intro bs hbs b hb
  obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
  obtain rfl := List.mem_singleton.mp hd
  simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨fp,hf,rfl⟩ := read
  obtain rfl := List.mem_singleton.mp hb
  exact away_bytes H ht (.inr rfl) hf out

set_option maxHeartbeats 1400000 in
theorem bulk (hd : s.val (S.prog.env t) dst = some addr)
    (hm : s.val (S.prog.env t) sig = some mb) (floor : 3456 ≤ addr) (out : whole mb)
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
    exact away_loc H ht (.inl rfl) loc (Bool.or_eq_true_iff.mpr (.inr (Nat.ble_eq.mpr (by omega))))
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
      some (r,z)) : Apart pc r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := hs
  refine ⟨.inr (.inr ?_),?_⟩
  · intro st hst b hb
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
  exact tensor hd

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.bulk
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.mma_apart
