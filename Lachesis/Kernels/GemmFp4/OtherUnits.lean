import Kernels.GemmFp4.OutputOnce
import Kernels.GemmFp4.CellKind
import Kernels.GemmFp4.PhaseWindow
import Proofs.Kit.Copy

/-! # Unit accesses outside the multiply and the scale copies -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-- An address in launch arguments or global memory. -/
def Outside : Loc → Prop
  | .byte _ none _ | .heap .. => True
  | _ => False

theorem Outside.soft {l : Loc} (outer : Outside l) : Soft l := by
  cases l <;> try contradiction
  case byte v p o => cases p <;> trivial
  trivial

theorem locate_outer {V : Vars} {c t al n : Nat} {sp : Space} {l : Loc} (outer : sp = .param ∨ sp = .global) (h : V.locate c t sp al n = some l) : Outside l := by
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  have space : v.space = sp := by simpa using (List.mem_filter.mp hv).2
  split at h
  · obtain rfl := Option.some.inj h
    rw [space]
    rcases outer with rfl | rfl <;> trivial
  · cases h

theorem param_outer {al n : Nat} {l : Loc} (h : ((ℓ.prog text.program).env t).locate (.sp .param) al n = some l) : Outside l := locate_outer (.inl rfl) h

theorem global_outer {al n : Nat} {l : Loc} (h : ((ℓ.prog text.program).env t).locate (.sp .global) al n = some l) : Outside l := by
  change (match (text.program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 (.sp .global) al n with | some l => some l | none => ℓ.allocLoc al n) = some l at h
  split at h
  · rename_i l' e
    obtain rfl := Option.some.inj h
    exact locate_outer (.inr rfl) e
  · obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
    trivial

/-- The store of a strip from its stage. -/
theorem store_kind (h : Contract ℓ text.program) {i x y : Nat} (hi : i < 4) (run : Took Eₜ s (.cpBulk (.sp .global) (.sp .shared) (.imm 4398049394688) (.imm (place (rank t) (stagedAt i)))
      (.tile [[.imm x,.imm y]]) none none false) r z) : Moves r := by
  have look := h.maps'.2.2.2.2
  have st : stagedAt i % 512 = 0 ∧ 104 ≤ stagedAt i ∧ stagedAt i + 8192 ≤ 228352 := by unfold stagedAt; omega
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨m,ps,ls,ld,v,hm,hps,hs,hd,rfl,_⟩ := step_cpTileStore (by change (ℓ.maps.lookup 4398049394688).isSome; rw [look]; rfl) step
  obtain rfl := Option.some.inj (look.symm.trans hm)
  refine worked (n := 1) fun u hu a ha => ?_
  obtain rfl := List.mem_singleton.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨⟨rfl,.inl ⟨fun l hl => ?_,nofun,nofun,nofun⟩⟩,nofun⟩
    obtain ⟨q,hq,e⟩ := mapM_mem hs _ hl
    obtain ⟨x,hx,e'⟩ := List.mem_filterMap.mp hq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e'
    obtain ⟨j,hj,rfl⟩ := ((output_lays (by change place (rank t) (stagedAt i) % 512 = 0; unfold place; omega)).mem hps).mp hx
    change (Eₜ).locate (.sp .shared) 1 (place (rank t) (stagedAt i) + j) = _ at e
    rw [place_add,h.located .own (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    exact Option.some.inj e ▸ buffer_soft (by omega)
  · refine ⟨⟨rfl,.inl ⟨fun l hl => ?_,nofun,nofun,?_⟩⟩,fun s e => by cases e; exact ⟨_,_,rfl,rfl⟩⟩
    · obtain ⟨_,_,e⟩ := mapM_mem hd _ hl
      exact (global_outer e).soft
    intro _ _ _ _
    refine mapM_once (fun m n => ?_) hd (box_once hps (by
      change place (rank t) (stagedAt i) % 512 = 0
      unfold place; omega))
    rw [output_loc] at m n
    exact KLaunch.allocLoc_inj m n


theorem load_kind {sh : TcShape} {pk : Bool} {ds : List Nat} {u : Src Nat} {o m : Nat}
    (run : Took Eₜ s (.tcLd sh pk ds u o m) r z) :
    ∀ us ∈ r.unit, ∀ a ∈ us, Moved a ∧ ∀ s, a.op = .copy s → ∃ b v, us[s]? = some b ∧ b.op = .read .weak (.feed .src) v := by
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨_,_,ls,found,issue⟩ := tcLdStep_cases step
  have unit : r.unit = [ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩] := by
    rcases tcIssue_cases issue with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  rw [unit]
  intro us hu a ha
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨⟨l,c⟩,mem,rfl⟩ := List.mem_map.mp ha
  refine ⟨⟨rfl,.inr ⟨fun l' hl => ?_,nofun⟩⟩,nofun⟩
  obtain rfl := List.mem_singleton.mp hl
  unfold Env.tcCells at found
  obtain ⟨n,_,e⟩ := mapM_mem found _ (List.fst_mem_of_mem_zipIdx mem)
  split at e
  · change (text.program.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 (.sp .tmem) 1 n = _ at e
    simp only [Vars.locateIn] at e
    split at e <;> cases e
    exact ⟨_,_,_,rfl⟩
  cases e

end Lachesis.GemmFp4
