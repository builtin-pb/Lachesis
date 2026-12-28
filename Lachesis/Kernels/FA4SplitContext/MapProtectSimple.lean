import Kernels.FA4SplitContext.MapProtectMeet

/-! # Synchronous operations outside the tensor allocator -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec
open Dispatch (Location Record)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {i : Instr Reg} {v : Pick} {u : Told}

def simple : Instr Reg → Bool
  | .policy .. | .mapa .. | .ld .. | .alu .. | .approx .. | .unpack .. | .bra .. | .exit | .fence .. | .test ..
  | .waitLoop .. | .groupCommit .. | .asyncWait .. | .prefetchMap .. | .tmapAcquire .. | .trap
  | .tmapReplace (.sp .global) .. | .st .weak (.sp .global) .. | .atom .. => true
  | _ => false

set_option maxHeartbeats 1500000 in
theorem direct (yes : simple i)
    (h : Instr.step (S.prog.env t) s u v i = some (r,z)) : OK S i r := by
  unfold simple at yes
  split at yes <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    try contradiction
    try cases_type* Exists And
    try subst_vars
  all_goals first
    | solve | simp [OK,Own,Op.writes,external,MapProtect.modifies]
    | solve
      | refine ⟨?_,by simp⟩
        intro b mem
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
        obtain ⟨_,_,hb⟩ := List.mem_map.mp mem
        cases hb
        simp [Op.writes,external,MapProtect.modifies]

def sharedSite : Instr Reg → Bool
  | .st _ (.sp .shared) .. | .mbInit .. | .arrive _ (.sp .shared) .. => true
  | _ => false

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem localStore (yes : sharedSite i)
    (h : Instr.step (S.prog.env t) s u v i = some (r,z)) : OK S i r := by
  unfold sharedSite at yes
  split at yes <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  · obtain ⟨_,_,_,elems,_,_,rfl,_⟩ := h
    refine ⟨?_,by simp⟩
    intro b mem
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
    obtain ⟨pair,hp,hb⟩ := List.mem_map.mp mem
    cases hb
    refine ⟨by simp,fun _ l hl => ?_⟩
    obtain ⟨_,_,_,_,loc⟩ := Env.elems_loc elems (List.of_mem_zip hp).1 hl
    exact .inl (shared H ht (.inl rfl) loc)
  · obtain ⟨_,_,_,mb,_,_,_,_,rfl,_⟩ := h
    refine ⟨?_,by simp⟩
    intro b mem
    simp at mem
    subst b
    exact ⟨fun _ _ => rfl,fun _ _ hl => .inl (bytes H ht (.inl rfl) mb _ hl)⟩
  obtain ⟨_,_,_,mb,_,_,_,_,_,_,rfl,_⟩ := h
  refine ⟨?_,by simp⟩
  intro b mem
  simp at mem
  subst b
  exact ⟨by simp,fun _ _ hl => .inl (bytes H ht (.inl rfl) mb _ hl)⟩

end Lachesis.FA4SplitContext.Tile.Effect
