import Kernels.FA4SplitContext.MapProtectMeet

/-! # The allocator and the synchronous Tensor Memory transfers -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec
open Dispatch (Location Record)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {i : Instr Reg} {v : Pick} {u : Told}

def tensorSite : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .tcSt .. => true
  | _ => false

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

set_option maxHeartbeats 1100000 in
private theorem request {x k}
    (h : Instr.step (S.prog.env t) s u v (.alloc x k) = some (r,z)) :
    OK S (.alloc x k) r := by
  let e := S.prog.env t
  have hp : e.pair = none := (plain H ht).1
  have hss : e.sides = some [.own] := by simp [Env.sides,hp]
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,la,hla,_,_,ld,hld,ss,hss',h⟩ := h
  rw [hss] at hss'
  cases hss'
  have al := allocation hla
  have hl := bytes H ht (.inl rfl) hld
  refine tensor h ?_ (by simp [Own,Op.writes])
  intro st hs
  have side : ((S.prog.env t).side == 1) = false := by
    simp [Env.side,(plain H ht).1]
  simp only [side,(plain H ht).1,Bool.false_eq_true,↓reduceIte,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
  obtain ⟨_,_,cs,hcs,rfl⟩ := hs
  have cells : ∀ l ∈ cs.flatten, CScan.localLoc S l := by
    intro l hlr
    obtain ⟨row,hrow,hrowl⟩ := List.mem_flatten.mp hlr
    obtain ⟨d,hd,hrw⟩ := mapM_mem hcs row hrow
    rw [List.mem_singleton] at hd
    subst d
    simp only [Option.bind_eq_some_iff] at hrw
    obtain ⟨sp,hsp,hrw⟩ := hrw
    obtain ⟨_,hl',he⟩ := mapM_mem hrw l hrowl
    cases he
    exact span hsp hl'
  intro b mem
  simp only [Option.toList_none,List.map_nil,List.append_nil,ite_self,
    List.flatten_cons,List.flatten_nil,List.append_assoc,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq,List.flatten_append] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · simp [al]
  · exact ⟨by simp,fun _ _ h => .inl (cells _ h)⟩
  · exact ⟨by simp,fun _ _ h => .inl (hl _ h)⟩
  simp [meet]

set_option maxHeartbeats 1100000 in
theorem tensorStep (yes : tensorSite i)
    (h : Instr.step (S.prog.env t) s u v i = some (r,z)) : OK S i r := by
  have hp := (plain H ht).1
  cases i <;> simp only [tensorSite,Bool.false_eq_true] at yes
  case alloc => exact request H ht h
  all_goals
    simp only [Instr.step,Env.peerWait_unpaired hp,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  case dealloc =>
    obtain ⟨_,_,_,_,_,_,_,al,h⟩ := h
    refine tensor h ?_ (by simp [Own])
    intro st hs
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
    obtain ⟨_,mem,rfl⟩ := hs
    intro b hb
    simp at hb
    rcases hb with rfl|rfl
    · simp [allocation al]
    exact ⟨by simp,fun _ _ h => .inl (span mem h)⟩
  case relinquish =>
    obtain ⟨_,al,h⟩ := h
    refine tensor h ?_ (by simp [Own])
    rintro st hs
    cases hs
    intro b mem
    simp at mem
    subst b
    exact ⟨by simp,fun _ l hl => .inl (by rw [List.mem_singleton.mp hl]; exact allocation al)⟩
  case tcLd =>
    obtain ⟨_,_,_,_,h⟩ := h
    refine issue h ?_
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp [Op.writes]
  case tcSt =>
    obtain ⟨_,_,_,hl,_,_,h⟩ := h
    refine issue h ?_
    intro b hb
    obtain ⟨⟨_,_⟩,hm,rfl⟩ := List.mem_map.mp hb
    intro _ l mem
    obtain rfl := List.mem_singleton.mp mem
    exact cells hl (List.of_mem_zip hm).1

end Lachesis.FA4SplitContext.Tile.Effect
