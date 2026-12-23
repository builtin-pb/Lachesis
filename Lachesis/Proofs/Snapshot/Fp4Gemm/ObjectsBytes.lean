import Proofs.Snapshot.Fp4Gemm.RingEvents

/-! # Which bytes the kernel's calls name

The kernel declares one shared array and its parameters, no other variable, so every byte an access reaches is one of theirs
(`Did.names`), and a parameter's is only read. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {n : String} {pl : Option (Nat × Option Nat)} {o u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## Variables -/

set_option maxRecDepth 100000 in
theorem all_variables : (program.V.vars.all fun q => q.space == .param || q.space == .shared && q.name == "__dynamic_shmem__0") = true := by by_reduction

/-- A byte of a variable, by whom it belongs to. -/
def Declared (n : String) (pl : Option (Nat × Option Nat)) (param : Bool) : Prop :=
  if param then pl = none ∧ ∃ q ∈ program.V.vars, q.name = n else n = "__dynamic_shmem__0" ∧ ∃ c, pl = some (c,none)

theorem located_var {w : Win} {al a : Nat} (hit : (Eₜ).locate w al a = some (.byte n pl o)) : ∃ b, Declared n pl b ∧ (b = true → w = .sp .param) := by
  have one {c' t' p : Nat} {sp : Space} (loc : (program.vars ℓ.dyn).locate c' t' sp al p = some (.byte n pl o)) :
      ∃ b, Declared n pl b ∧ (b = true → sp = .param) := by
    obtain ⟨q,hq,eq⟩ := List.exists_of_findSome?_eq_some loc
    obtain ⟨mem,at_⟩ := List.mem_filter.mp hq
    obtain ⟨q',hq',same⟩ := List.mem_map.mp mem
    have both : q.space = q'.space ∧ q.name = q'.name := by rw [← same]; split <;> exact ⟨rfl,rfl⟩
    have ok := List.all_eq_true.mp all_variables q' hq'
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,← both.1,← both.2] at ok at_
    split at eq
    swap; · cases eq
    simp only [Option.some.injEq,Loc.byte.injEq] at eq
    obtain ⟨rfl,where',_⟩ := eq
    rcases ok with sp' | ⟨sp',name⟩ <;> rw [sp'] at where' at_
    · exact ⟨true,⟨where'.symm,q',hq',both.2.symm⟩,fun _ => at_.symm⟩
    · exact ⟨false,⟨name,_,where'.symm⟩,by simp⟩
  have var : (program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 w al a = some (.byte n pl o) → ∃ b, Declared n pl b ∧ (b = true → w = .sp .param) := by
    intro h
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> (obtain ⟨b,d,sp⟩ := one h; exact ⟨b,d,fun e => by cases sp e⟩)
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first
      | cases h
      | exact absurd rfl hg
      | (obtain ⟨b,d,sp⟩ := one h; exact ⟨b,d,fun e => by cases sp e <;> rfl⟩)
  change ℓ.locate program t.1 t.2 w al a = _ at hit
  simp only [KLaunch.locate] at hit
  split at hit <;> first
    | exact var hit
    | (split at hit
       · cases hit; exact var ‹_›
       · obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte hit
         cases eq)

/-- No call stores a parameter. -/
theorem call_writes {ℓ : KLaunch} {rank tid z i k p : Nat} {x : Nat → Nat} : writesParam (call ℓ rank tid z i k x p) = false := by
  by_lines rfl

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {p : Spot} {m : Nat} {r : StepOut Loc} {w : Bool}

/-- **Every byte a record reaches is of the shared array, or of a parameter, which it only reads.** -/
theorem Did.names (D : Did T t p m r) (hit : Touch r (.byte n pl o) w) : ∃ b, Declared n pl b ∧ (b = true → w = false) := by
  obtain ⟨x,step⟩ := D.took
  have fp := instr_fp step
  have key {wr} (P : Placed (Eₜ) (callAt t p (data ((v.run t).st m))) wr (.byte n pl o)) : ∃ b, Declared n pl b ∧ (b = true → wr = false) := by
    rcases P with ⟨w,k,a,loc,par⟩ | ⟨_,he⟩ | ⟨_,he⟩ | he | he | ⟨q,pair,here⟩
    · obtain ⟨b,d,sp⟩ := located_var loc
      refine ⟨b,d,fun e => ?_⟩
      cases wr with
      | false => rfl
      | true => have := par rfl (sp e); rw [callAt,call_writes] at this; cases this
    · cases he
    · cases he
    · cases he
    · cases he
    · obtain rfl := Option.some.inj ((show (Eₜ).pair = some (pairOf ℓ.clusters t.1) from ite_eq_left (e := none) grouped).symm.trans pair)
      rcases here with he | ⟨a,he⟩
      · cases he
      · cases a <;> simp [pairOf] at he
  obtain ⟨unit,pre,mid,post,own,shape,before,after⟩ := fp
  rcases hit with ⟨hs,ha,mem,rfl⟩ | ⟨hu,ha,mem,rfl⟩
  · have beside {sy la a} (b : Beside (Eₜ) ((v.run t).st m) (callAt t p (data ((v.run t).st m))) sy la (.acc a)) (mem : .byte n pl o ∈ a.fp) :
        ∃ b, Declared n pl b ∧ (b = true → a.op.writes = false) := by
      rcases b with all | ⟨_,_,e,_⟩
      · exact key (all _ mem)
      · rw [e] at mem; cases List.mem_singleton.mp mem
    rw [own,List.mem_append,List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact beside (before _ hs _ ha) mem
    · rcases shape with rfl | ⟨_,_,_,rfl⟩
      · cases hs
      simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl <;> simp at ha <;> subst ha <;> cases List.mem_singleton.mp mem
    · exact beside (after _ hs _ ha) mem
  · exact key (unit _ hu _ ha _ mem)

end Lachesis.Fp4
