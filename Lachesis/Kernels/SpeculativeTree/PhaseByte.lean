import Kernels.SpeculativeTree.PhaseCode

/-! # Identifying an arbitrary shared-byte writer by instruction -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow

def Written (r : Record) (l : Location) :=
  ∃ a : Access Location Empty .thread, .acc a ∈ r.own.flatten ∧ a.op.writes ∧ l ∈ a.fp

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {s z : State} {r : Record}
  {g : Guard Reg} {i : Instr Reg} {κ b o : Nat} {name : String} {l : Location}

theorem unfail (h : Written r.fail l) : Written r l := by
  simpa [Written,StepOut.fail] using h

private theorem global_miss {p : Nat} (h : (S.prog.env t).locate (.sp .global) 1 p =
    some (some κ,.byte name (some (b,none)) o)) : False := by
  rw [History.locate] at h
  obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  simp only [KLaunch.locate,Vars.locateIn] at h
  split at h
  next he =>
    cases h
    obtain ⟨v,hv,he⟩ := List.exists_of_findSome?_eq_some he
    rw [show v.space = .global from beq_iff_eq.mp (List.mem_filter.mp hv).2] at he
    split at he <;> cases he
  next =>
    unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨⟨a,k⟩,_,h⟩ := List.exists_of_findSome?_eq_some h
      simp at h
    · contradiction

theorem store_at {u : Told} {c : Pick} {w sp k a xs}
    (h : Instr.step (S.prog.env t) s u c (.st w sp k a xs) = some (r,z))
    (hw : Written r l) :
    ∃ p, s.val (S.prog.env t) a = some p ∧
      ∃ i < xs.length, ∃ j < k, (S.prog.env t).locate sp 1 (p+i*k+j) = some l := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨p,hp,ls,hl,vs,_,he⟩ := h
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨a,ha,_,hm⟩ := hw
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
  obtain ⟨⟨fp,v⟩,hv,eq⟩ := ha
  cases eq
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
  obtain ⟨_,_,hl⟩ := hl
  obtain ⟨i,hi,hl⟩ := mapM_mem hl fp (List.of_mem_zip hv).1
  obtain ⟨j,hj,hl⟩ := mapM_mem hl l hm
  exact ⟨p,hp,i,List.mem_range.mp hi,j,List.mem_range.mp hj,hl⟩

private theorem warp_miss {u : Told} {c : Pick} {v : Nat} {ok : Bool}
    {post : Option State}
    (h : meetStep (S.prog.env t) s i v false u c [] post ok = some (r,z))
    (hw : Written r (some κ,.byte name (some (b,none)) o)) : False := by
  obtain ⟨_,he,_⟩ := meetStep_read h
  subst r
  split at hw
  · cases post <;> simp [Written,syncEvs,meetEv,History.meet,StepOut.fail] at hw
  · simp [Written,meetEv,StepOut.fail] at hw

theorem quiet_miss (H : History S programs n calls)
    (hc : (S.prog.env t).code[s.pc]? = some (g,i)) (hi : quiet i)
    (val : Valid (S.prog.env t) s r z)
    (hw : Written r (some κ,.byte name (some (b,none)) o)) : False := by
  rw [Valid,hc] at val
  rcases post_of_step val with ⟨_,_,_,h⟩|⟨_,rfl,_⟩
  · cases i <;> simp only [quiet,Bool.false_eq_true] at hi
    case alu =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
      obtain ⟨_,_,_,_,he⟩ := h
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
      simp [Written] at hw
    case bra => cases h; simp [Written] at hw
    case exit => cases h; simp [Written] at hw
    case ld =>
      rw [Instr.step] at h
      obtain ⟨_,_,_,_,_,rfl,_⟩ := loadStep_cases h
      obtain ⟨a,ha,hw,_⟩ := hw
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
      obtain ⟨⟨_,_,_⟩,_,h⟩ := ha
      cases h
      contradiction
    case st =>
      obtain rfl := of_decide_eq_true hi
      obtain ⟨_,_,_,_,_,_,h⟩ := store_at h hw
      exact global_miss h
    case bar =>
      rcases Meet.line H hc with eq|bad|bad
      · cases eq
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h <;> cases h <;>
          simp [Written,Dispatch.Bar.arrival,Dispatch.Bar.failed,syncEvs,meetEv,barEvs,
            History.meet,History.bar] at hw
      all_goals contradiction
    case shfl =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,_,_,_,h⟩ := h
      exact warp_miss h hw
    case redux =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,h⟩ := h
      exact warp_miss h hw
  · simp [Written] at hw

end Lachesis.SpeculativeTree.Phase
