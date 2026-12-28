import Kernels.FA4SplitContext.InputMailProtectPadding

/-! # Unit writes miss the padding
A matrix product writes tensor memory. Each bulk copy writes its
swizzled destination and its signal, on opposite sides of the gap. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Padding
open Front Flow
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr mb : Nat}
  {dst src sig : Src Reg} {bs : List (List (Src Reg))}

def Miss (fp : List Location) := ∀ ⦃x j⦄, 2400≤j → j<2432 → atByte x j ∉ fp

structure Clear (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → Miss a.fp
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → Miss b.fp

theorem miss {fp} (h : ∀ l ∈ fp, Outside ctrls l) : Miss fp := by
  intro x j lo hi hit
  refine h _ hit x j ?_ rfl
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [ctrls,control,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at yes
  omega

theorem Clear.only (h : Only ctrls r) : Clear r :=
  ⟨fun st hs a ha => miss (h.own st hs a ha),fun us hu b hb _ => miss (h.unit us hu b hb)⟩

theorem Clear.fail (h : Clear r) : Clear r.fail := by
  refine ⟨?_,h.unit⟩
  intro st hs a ha
  rcases List.mem_append.mp hs with good|bad
  · exact h.own st good a ha
  obtain rfl := List.mem_singleton.mp bad
  simp at ha

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 1400000 in
theorem bulk (hd : s.val (S.prog.env t) dst = some addr) (floor : 3456 ≤ addr)
    (hm : s.val (S.prog.env t) sig = some mb) (out : control mb 8)
    (step : Instr.step (S.prog.env t) s u v
      (.cpBulk (.sp .shared) (.sp .global) dst src (.tile bs) (some sig) none false) =
      some (r,z)) : Clear r := by
  constructor
  · intro st hs b hb
    obtain ⟨⟨_,own,tail⟩,_⟩ := cpBulk_own step
    rw [own] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp hb
      cases bad
    rw [tail st hs,List.mem_singleton] at hb
    cases hb
  intro us hu b hb wr
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨_,_,flag,_,_,eq,_,hf,hcm,_,_,sh⟩ := bulk_unit step hi
  cases hd.symm.trans eq
  obtain rfl : flag=some mb := by simpa [hm] using hf.symm
  cases hcm
  rcases sh with ⟨_,rfl,rfl⟩|⟨_,_,_,ps,_,_,_,hw,hp,_,hld,hlf,_,bar,rfl⟩
  · obtain rfl := List.mem_singleton.mp hb
    cases wr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? hw))
  have place {qs : List (Option Nat × Nat)} {fp : List Location}
      (read : (qs.mapM fun p => (some p.2).bind ((S.prog.env t).locate (.sp .shared) 1))=some fp)
      (part : ∀ p ∈ qs, p ∈ ps) : Miss fp := by
    intro x j lo hi hit
    obtain ⟨p,hp',loc⟩ := mapM_mem read _ hit
    have high := Tile.copies hp floor p (part _ hp')
    obtain ⟨_,_,same⟩ := window H ht (.inl rfl) loc
    simp [atByte] at same
    omega
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at hb
  rcases hb with ((hb|rfl|rfl)|hb)|⟨_,rfl⟩
  · simp only [List.mem_map,Option.mem_toList] at hb
    obtain ⟨_,rfl,rfl⟩ := hb
    cases wr
  · cases wr
  · exact place hld (by intro p h; rw [List.partition_eq_filter_filter] at h; exact (List.mem_filter.mp h).1)
  · simp only [Option.mem_toList,Option.map_eq_some_iff] at hb
    obtain ⟨fp,rfl,rfl⟩ := hb
    obtain ⟨_,_,eq,read,he⟩ := bar fp rfl
    cases eq
    simp at he
    subst_vars
    exact miss (ctrl_bytes H ht (.inl rfl) read out)
  exact place hlf (by intro p h; rw [List.partition_eq_filter_filter] at h; exact (List.mem_filter.mp h).1)

set_option maxHeartbeats 1100000 in
theorem matrix {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)}
    (hs : Instr.step (S.prog.env t) s u v (.mma .f16 rd o ra aT rb ri ms none en) =
      some (r,z)) : Clear r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨_,_,_,rfl,_,_,_,_,_,hu,rfl,_⟩ := hs
  constructor
  · intro st hst b hb
    obtain rfl := List.mem_singleton.mp hst
    simp at hb
  intro bs hb e he wr
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,_,_,which,_,hd,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp he
    cases wr
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? which)
  apply miss
  intro l hl
  unfold Env.mmaCells at hd
  obtain ⟨_,_,q⟩ := mapM_mem hd _ hl
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at q
  obtain ⟨_,loc,rfl⟩ := q
  exact tensor_outside loc

end Lachesis.FA4SplitContext.Tile.Input.Padding
#print axioms Lachesis.FA4SplitContext.Tile.Input.Padding.bulk
#print axioms Lachesis.FA4SplitContext.Tile.Input.Padding.matrix
