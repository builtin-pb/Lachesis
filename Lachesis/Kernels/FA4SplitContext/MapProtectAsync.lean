import Kernels.FA4SplitContext.MapProtectLocal

/-! # Every TMA target, completion and MMA result is outside global memory -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec Warp
open Dispatch (Location Record)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {i : Instr Reg} {v : Pick} {u : Told}

def asyncSite : Instr Reg → Bool
  | .mma .. | .commit .. | .cpBulk (.sp .shared) .. => true
  | _ => false

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

private theorem bulk {sw dst src sz mb cm g}
    (h : Instr.step (S.prog.env t) s u v (.cpBulk (.sp .shared) sw dst src sz mb cm g) =
      some (r,z)) :
    OK S (.cpBulk (.sp .shared) sw dst src sz mb cm g) r := by
  constructor
  · intro b mem
    obtain ⟨st,hst,he⟩ := List.mem_flatten.mp mem
    obtain ⟨⟨rest,own,hf⟩,_⟩ := cpBulk_own h
    rw [own] at hst
    rcases List.mem_cons.mp hst with rfl|hst
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp he
      cases bad
    rw [hf st hst,List.mem_singleton] at he
    cases he
  intro us hu b hb wr l hl
  obtain ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,_,_,hw,ans⟩ := bulk_access h hu hb
  · cases wr
  · cases wr
  have dest := dests_win _ hw
  rcases ans with ⟨_,_,_,_,_,rfl,hm⟩|⟨hd,_⟩
  · exact bytes H ht dest hm l hl
  obtain ⟨_,_,_,loc⟩ := hd l hl
  exact shared H ht dest loc

private theorem signal {mb cm}
    (h : Instr.step (S.prog.env t) s u v (.commit mb cm) = some (r,z)) :
    OK S (.commit mb cm) r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,us,hus,rfl,_⟩ := h
  refine ⟨by simp [Own],?_⟩
  intro row hrow b hb _ l hl
  obtain ⟨⟨⟨_,_⟩,_⟩,hx,he⟩ := mapM_mem hus row hrow
  have dest := dests_win _ (List.fst_mem_of_mem_zipIdx hx)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨_,_,_,mem,rfl⟩ := he
  obtain rfl := List.mem_singleton.mp hb
  exact bytes H ht (.inr (dest.elim id id)) mem _ hl

theorem asyncStep (yes : asyncSite i)
    (h : Instr.step (S.prog.env t) s u v i = some (r,z)) : OK S i r := by
  unfold asyncSite at yes
  split at yes
  · have hss : (S.prog.env t).sides = some [.own] := by
      simp [Env.sides,(plain H ht).1]
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,hss',_,_,_,_,us,hus,rfl,_⟩ := h
    rw [hss] at hss'
    cases hss'
    refine ⟨by simp [Own],?_⟩
    intro row hrow b hb wr l hl
    obtain ⟨_,_,he⟩ := mapM_mem hus row hrow
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
    obtain ⟨rs,_,side,hc,ds,hds,rfl⟩ := he
    obtain rfl : side = .own := by simpa using List.mem_of_getElem? hc
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp hb
      cases wr
    split at hb
    · contradiction
    obtain rfl := List.mem_singleton.mp hb
    unfold Env.mmaCells at hds
    obtain ⟨_,_,loc⟩ := mapM_mem hds l hl
    simp only [Side.own,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at loc
    obtain ⟨_,hcell,rfl⟩ := loc
    exact tmem hcell
  · exact signal H ht h
  · exact bulk H ht h
  contradiction

end Lachesis.FA4SplitContext.Tile.Effect
