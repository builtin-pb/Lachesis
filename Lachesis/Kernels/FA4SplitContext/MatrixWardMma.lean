import Kernels.FA4SplitContext.MatrixShield
import Kernels.FA4SplitContext.FMma
import Kernels.FA4SplitContext.FAlloc

/-! # An MMA produces only cell writes and a commit updates its checked target -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem commit_far (ha : s.val (S.prog.env t) d = some addr) (out : avoids addr 8)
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
      some (r,z)) : Covered x r := by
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

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.mma_apart
