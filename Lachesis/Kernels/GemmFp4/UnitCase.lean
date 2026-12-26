import Kernels.GemmFp4.OtherUnits
import Kernels.GemmFp4.CellsSites

/-! # All units have a typed data footprint or signal a barrier -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {env : Env Reg Loc} {i : Instr Nat} {p : Spot}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

def Directed (r : StepOut Loc) : Prop :=
  ∀ u ∈ r.unit, ∀ b ∈ u, (Moved b ∧ ∀ j, b.op = .copy j →
    ∃ a x, u[j]? = some a ∧ a.op = .read .weak (.feed .src) x) ∨
    ∃ v o n d y, b = Access.signal (bytes v o 8) (.mb n d) y ∧ o + 8 ≤ 104

theorem Moves.directed (m : Moves r) : Directed r := fun u hu b hb => .inl (m.2 u hu b hb)

theorem Gives.directed (h : Contract ℓ text.program) (g : Gives t p i)
    (run : Took Eₜ s i r z) : Directed r := by
  cases g with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    simp [Directed]
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    intro u hu b hb
    rcases List.mem_cons.mp hu with rfl|hu
    · cases List.mem_singleton.mp hb
      exact .inr ⟨_,_,_,_,_,rfl,(Word.bounds real).2⟩
    cases List.mem_singleton.mp hu
    cases List.mem_singleton.mp hb
    exact .inr ⟨_,_,_,_,_,rfl,(Word.bounds real).2⟩
  | load hi big pay brings into placed box =>
    obtain ⟨ls,ld,lf,_,_,rfl,hs,dst,_⟩ := h.box_record hi into placed box run
    have size := (Word.bounds (w := .full (pair t) _) (ℓ := ℓ) ⟨big,hi⟩).2
    have soft : ∀ l ∈ ld ++ lf, Soft l := by
      intro l hl
      obtain ⟨j,_,rfl⟩ := (dst l).mp hl
      exact buffer_soft (by omega)
    have distinct (l : List Loc) (incl : ∀ x ∈ l, x ∈ ld ++ lf) :
        ∀ i j, Loc.heap i j ∈ l → l.Nodup := by
      intro i j mem
      obtain ⟨_,_,bad⟩ := (dst _).mp (incl _ mem)
      cases bad
    intro u hu b hb
    cases List.mem_singleton.mp hu
    rcases List.mem_append.mp hb with mem|fill
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · refine .inl ⟨⟨rfl,.inl ⟨fun l hl => ?_,nofun,nofun,nofun⟩⟩,nofun⟩
        obtain ⟨_,_,_,e⟩ := hs l hl
        obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap e
        trivial
      · exact .inl ⟨⟨rfl,.inl ⟨fun l hl => soft l (List.mem_append_left _ hl),nofun,nofun,fun _ => distinct ld (fun _ => List.mem_append_left _)⟩⟩,
          fun j e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩
      exact .inr ⟨_,_,_,_,_,rfl,size⟩
    split at fill
    · contradiction
    cases List.mem_singleton.mp fill
    exact .inl ⟨⟨rfl,.inl ⟨fun l hl => soft l (List.mem_append_right _ hl),nofun,nofun,fun _ => distinct lf (fun _ => List.mem_append_right _)⟩⟩,nofun⟩


def solo : Instr Reg → Bool
  | .ld .. | .st .. | .exit | .mapa .. | .policy .. | .prefetchMap .. | .createPolicy ..
  | .groupCommit .. | .asyncWait .. | .mbInit .. | .fence .. | .waitLoop .. | .bar _ _ .sync
  | .cluWait | .cluArrive .. | .elect .. | .shfl .. | .tcWait .. => true
  | _ => false

theorem solo_no_unit (can : solo i) (v : Took env s i r z) : r.unit = [] := by
  obtain ⟨told,pick,step⟩ := v
  cases i <;> try contradiction
  case bar b n f =>
    cases f <;> try contradiction
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,rfl,step⟩ := step
    rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    try cases_type* And Exists
  all_goals first
    | subst_vars; rfl
    | rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
    | rename_i met
      obtain ⟨_,eq,_⟩ := meetStep_read met
      rw [← eq]
      dsimp only
      split_ifs <;> rfl

theorem directed (h : Contract ℓ text.program) (made : Made t (wins ℓ t) p)
    (run : Took Eₜ s (callAt t p (data s)) r z) : Directed r := by
  by_cases pay : p.pc ∈ payLines
  · exact (gives h made pay).directed h run
  by_cases manage : p.pc ∈ Stall.tensorLines
  · obtain ⟨zero,rfl|rfl|rfl⟩ := (steps_iff manage).mp made
    · simp [Directed,(take_record h zero run).1]
    · simp [Directed,(leave_record h zero (.inl rfl) run).1]
    · simp [Directed,(leave_record h zero (.inr rfl) run).1]
  by_cases work : p.pc ∈ feeds
  · obtain ⟨_,_,_,eq⟩ := (feeds_iff work).mp made
    rw [eq] at run
    rcases List.mem_append.mp work with fill|sum
    · obtain ⟨f,hf⟩ := List.mem_iff_getElem?.mp fill
      rw [fill_call hf] at run
      exact (factor_kind h (List.getElem?_eq_some_iff.mp hf).1 run).directed
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp sum
    have lt : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
    rw [sum_call hj] at run
    exact (multiply_kind h (Nat.mod_lt _ (by decide)) lt (by omega) (by omega) run).directed
  by_cases out : p.pc = 830
  · unfold callAt call at run
    simp only [out,show ¬830 < 189 by decide,show ¬830 < 378 by decide, show ¬830 < 643 by decide,ite_false] at run
    exact (store_kind h (Nat.mod_lt _ (by decide)) run).directed
  by_cases read : p.pc = 734
  · unfold callAt call at run
    simp only [read,show ¬734 < 189 by decide,show ¬734 < 378 by decide, show ¬734 < 643 by decide,ite_false] at run
    exact fun u hu b hb => .inl (load_kind run u hu b hb)
  suffices solo (callAt t p (data s)) by simp [Directed,solo_no_unit this run]
  unfold callAt
  by_lines first | rfl | (rename_i e; first | exact (manage (by rw [e]; decide)).elim | exact (pay (by rw [e]; decide)).elim | exact (work (by rw [e]; decide)).elim | exact (read e).elim | exact (out e).elim)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.directed
