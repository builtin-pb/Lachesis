import Kernels.FA4SplitContext.MatrixOrigins
import Kernels.FA4SplitContext.FMma

/-! # A register load cannot be a tensor operand of a matrix product -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

open Warp

set_option maxHeartbeats 1700000 in
private theorem multiple
    {x : Mma} {h : Nat} {rs : List (List Location × AsyncOperand)} {l : Location}
    (hk : x.kind = .f16) (ho : x.ok 1) (plain : x.scales = none)
    (hm : (S.prog.env t).mmaReads x [.own] h = some rs) :
    ([l],.tmem) ∉ rs := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind,hk,List.length_singleton,Nat.div_one,plain] at hm
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain rfl : d = .own := by simpa using List.mem_of_getElem? hd
  have full {lanes : List Nat} {fp : List Location}
      (eq : (((lanes.flatMap fun r => (List.range 8).map (tmemAt x.a r)).mapM
        ((S.prog.env t).locate (.sp .tmem) 1)).bind fun ls => ls.mapM some) = some fp) :
      [l] ≠ fp := by
    rintro rfl
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp eq
    obtain rfl := Option.some.inj ((mapM_some_self _).symm.trans hm)
    have len := (mapM_getElem? hcs).1
    simp only [List.length_flatMap,List.length_map,List.length_range,List.length_singleton,
      Function.comp_def,List.map_const',List.sum_replicate_nat] at len
    omega
  intro hit
  split at hm
  all_goals
    obtain ⟨as,has,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨bs,hbs,hm⟩ := Option.bind_eq_some_iff.mp hm
    split at hm
  all_goals
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp hm
    simp only [Option.pure_def,Option.bind_some,Option.some.injEq,List.append_nil] at hm
    subst rs
    rcases List.mem_cons.mp hit with eq|hit
    · subst as
      obtain ⟨_,hfp,eq⟩ := Option.map_eq_some_iff.mp has
      cases eq <;> exact full hfp rfl
    rcases List.mem_append.mp hit with hit|hit
    · obtain ⟨_,_,b⟩ := mapM_mem hbs _ hit
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp b
      cases eq
    first
      | (obtain ⟨ds,_,rfl⟩ := Option.map_eq_some_iff.mp hcs
         split at hit <;> simp at hit)
      | (cases hcs; contradiction)

set_option maxHeartbeats 1100000 in
theorem mma (H : History c S p f a) (ht : t.1.val = 1)
    {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)}
    (hs : Instr.step (S.prog.env t) s u v (.mma .f16 rd o ra aT rb ri ms none en) =
      some (r,z)) : Origin t.2.1.val s.pc r := by
  have sides : (S.prog.env t).sides = some [.own] := by
    unfold Env.sides
    rw [(plain H ht).1]
  simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := hs
  have ⟨hk,hs⟩ : x.kind = .f16 ∧ x.scales = none := by
    simp only [Env.mmaOf,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,_,_,_,_,_,rfl⟩ := hx
    exact ⟨rfl,rfl⟩
  refine ⟨?_,?_⟩
  · intro st hst b hb
    obtain rfl := List.mem_singleton.mp hst
    simp at hb
  intro bs hb e he c i j mem
  obtain ⟨_,_,eq⟩ := mapM_mem hu bs hb
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,hr,d,which,_,hd,rfl⟩ := eq
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp he
    refine ⟨(fun hw => by cases hw),?_⟩
    intro w eq
    cases eq
    exact (multiple hk ho hs hr (List.fst_mem_of_mem_zipIdx hz)).elim
  split at he
  · contradiction
  obtain rfl := List.mem_singleton.mp he
  exact ⟨fun _ => ⟨_,rfl⟩, by intro v bad; cases bad⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.mma
