import Proofs.Kit.Warp.Later

/-!
# Issuing past a deallocation

A deallocation writes no register. Even the other possible successor of its
line, a retry after a meeting fault, therefore keeps the same operand. If it
advances, the caller supplies the proof for the fall-through from those registers.
-/

namespace Lachesis.Warp

open Front Prog

variable {env : Env Reg Loc} {s u : TState Reg} {r : StepOut Loc}
  {g : Guard Reg} {a n : Src Reg}

theorem dealloc_step (hc : env.code[s.pc]? = some (g,.dealloc a n)) (hv : Valid env s r u) :
    (r = ⟨[],[]⟩ ∧ u = s.adv) ∨
    ∃ x ins, argOf env s (.dealloc a n) = some x ∧
      ((r = ⟨[[meetEv env s x ins]],[]⟩ ∧ u = { s with fault := true }) ∨
       (ArgOk x ins ∧ ∃ v,
        (r.own[0]?).bind (·[0]?) = some (meetEv env s x ins) ∧
        (r.own[1]?).bind (·[0]?) = some (.acc ⟨[env.meet s.meets],.read .weak (.wait (.reached env.peers)) v⟩) ∧
        u = { s with meets := s.meets + 1 }.adv)) := by
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨_,⟨mt,v,w,z,b⟩,h⟩ | ⟨_,hr,hu⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨t,ht,k,hk,_,_,_,_,h⟩ := h
    obtain ⟨_,_,h⟩ := tcStep_cases h
    refine .inr ⟨Nat.pair k t,mt.1,by simp [argOf,ht,hk],?_⟩
    rcases h with ⟨ok,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact .inr ⟨(Bool.and_eq_true_iff.mp ok).2,mt.2.2,rfl,rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨hr,hu⟩

private theorem dealloc_pc (hc : env.code[s.pc]? = some (g,.dealloc a n)) (hv : Valid env s r u) :
    u.pc = s.pc ∨ u.pc = s.pc+1 := by
  rcases dealloc_step hc hv with ⟨_,rfl⟩ | ⟨_,_,_,⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩⟩ <;> simp [TState.adv]

private theorem past_dealloc (hc : env.code[s.pc]? = some (g,.dealloc a n)) (hp : Past env s u) :
    u = s.clearFault ∨ u = s.clearFault.adv := by
  obtain ⟨eq,pc,_,_,hc',-,regs⟩ := hp
  cases hc.symm.trans hc'
  have hr : u.regs = s.regs := funext regs
  have hpc : u.pc = s.pc ∨ u.pc = s.pc+1 := by
    rcases pc with h | ⟨y,_,z,hpc,hv,r⟩
    · exact .inr h
    · rw [r,← hpc]
      exact dealloc_pc (hpc.symm ▸ hc) hv
  rw [hr] at eq
  rcases hpc with h | h <;> rw [h] at eq
  · exact .inl eq
  · exact .inr eq

/-- Any non-silent record issued from this line is a step on the same
registers. A live lane with no valid step cannot start issuing one by retrying. -/
theorem dealloc_later {rs : List (StepOut Loc)} (hc : env.code[s.pc]? = some (g,.dealloc a n))
    (fall : ∀ u : TState Reg, u.pc = s.pc+1 → u.fault = false → u.regs = s.regs →
      ∀ tail, Later env u tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩)
    (hl : Later env s rs) (hr : r ∈ rs) :
    (r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) ∨
      ∃ y z, y.pc = s.pc ∧ y.regs = s.regs ∧ (NoStep env s → s.fault = true) ∧ Valid env y r z := by
  induction rs generalizing s with
  | nil => contradiction
  | cons b rs ih =>
    obtain ⟨z,v,h,tail⟩ := hl
    have ht : Later env v rs := ⟨z,tail⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · rcases h with hv | ⟨_,rfl,_⟩
      · exact .inr ⟨_,_,rfl,rfl,fun no => (no.2 _ _ hv).elim,hv⟩
      · exact .inl (.inl rfl)
    rcases h with hv | ⟨no,_,past⟩
    · have hf := (stepFacts hv).1
      rcases dealloc_step hc hv with ⟨_,rfl⟩ | ⟨_,_,_,⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩⟩
      · exact .inl (fall s.adv rfl hf rfl _ ht _ hmem)
      · have := ih (s := { s with fault := true }) hc fall ht hmem
        rcases this with h | ⟨y,w,hp,hr,_,hy⟩
        · exact .inl h
        exact .inr ⟨y,w,hp,hr,fun no => (no.2 _ _ hv).elim,hy⟩
      · exact .inl (fall { s with meets := s.meets + 1 }.adv rfl hf rfl _ ht _ hmem)
    · rcases past_dealloc hc past with rfl | rfl
      · rcases ih (s := s.clearFault) hc fall ht hmem with h | ⟨y,w,hp,hr,eq,hy⟩
        · exact .inl h
        refine .inr ⟨y,w,hp,hr,fun hn => ?_,hy⟩
        cases hf : s.fault
        · have hs : s.clearFault = s := by cases s; simp_all [TState.clearFault]
          rw [hs] at eq
          exact hf.symm.trans (eq hn)
        · rfl
      · exact .inl (fall s.clearFault.adv rfl rfl rfl _ ht _ hmem)

theorem dealloc_arg (env : Env Reg Loc) (a n : Src Reg) (h : u.regs = s.regs) :
    argOf env u (.dealloc a n) = argOf env s (.dealloc a n) := by
  have he : u.val env = s.val env := by
    funext z
    cases z <;> simp [TState.val,h]
  simp [argOf,he]

/-- At a deallocation whose instance cannot agree, a lane that meets stops
on the same line with the same address. -/
theorem dealloc_fault {l : Loc} {o : Offer} {ins : Offers} (hv : Valid env s r u)
    (hm : MeetR r l o ins) (hc : env.code[o.site]? = some (g,.dealloc a n))
    (reject : ∀ x v, MeetR r l ⟨o.site,x⟩ v → ArgOk x v → False) :
    s.pc = o.site ∧ l = env.meet s.meets ∧ argOf env s (.dealloc a n) = some o.arg ∧
      u = { s with fault := true } := by
  obtain ⟨_,g',i,hi,h⟩ := stepFacts hv
  obtain ⟨_,_,hl,hpc,ho⟩ := h.meet _ _ _ hm
  rw [hpc] at hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hc))
  refine ⟨hpc.symm,hl,ho rfl,?_⟩
  rcases dealloc_step hc hv with ⟨rfl,_⟩ | ⟨x,v,_,⟨_,hu⟩ | ⟨ha,_,he,_⟩⟩
  · obtain ⟨_,_,hh⟩ := hm
    simp at hh
  · exact hu
  · exact (reject x v (by rw [hl,hpc]; exact ⟨0,0,he⟩) ha).elim

end Lachesis.Warp
