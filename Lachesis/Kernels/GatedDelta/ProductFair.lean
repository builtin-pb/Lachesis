import Kernels.GatedDelta.ProductLoop
import Kernels.GatedDelta.ProductSteps
import Kernels.GatedDelta.Roles

/-! # The service warps' nodes in a fair path, and the marks of a list of steps -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i pc : Nat} {q q' : Tree}

/-- The record writes shared memory only. -/
theorem Unmapped.shared {r : Rec} {c : Nat}
    (h : ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ l ∈ a.fp, ∃ o, l = sm c o) : Unmapped t r := by
  intro a ha hw j _ l hl hg
  obtain ⟨o,rfl⟩ := h a ha hw l hl
  obtain ⟨_,_,hg⟩ := mem_gl hg
  obtain ⟨_,_,_,_,_,hg⟩ := allocLoc_byte hg
  cases hg

/-- A meeting that is neither a load or store of matrices nor the barrier behind the maps. -/
noncomputable def plainMeet (pc : Nat) : Bool := Site.matrices pc == 0 && !Tree.published pc

namespace Tree.Fair

theorem fence {f : Fence} (sub : Fair t i q) : Fair t i (Tree.fence f q) :=
  record (fun _ => ⟨rfl,.shared (c := 0) (by simp)⟩) sub

theorem quit : Fair t i Tree.quit := record (fun _ => ⟨rfl,.shared (c := 0) (by simp)⟩) .done

theorem wait {c : Nat} {w : MbWord} {phase : Nat} (sub : Fair t i q) : Fair t i (Tree.wait c w phase q) :=
  record (fun _ => ⟨rfl,.shared (c := c) (by simp [mb])⟩) sub

theorem arrive {c : Nat} {w : MbWord} {phase seat : Nat} (sub : Fair t i q) :
    Fair t i (Tree.arrive c w phase seat q) :=
  record (fun _ => ⟨rfl,.shared (c := c) (by simp [mb])⟩) sub

theorem commit {c : Nat} {w : MbWord} {phase seat : Nat} (sub : Fair t i q) :
    Fair t i (Tree.commit c w phase seat q) := record (fun _ => ⟨rfl,.shared (c := 0) (by simp)⟩) sub

theorem product {c : Nat} {x : Slice} (sub : Fair t i q) : Fair t i (Tree.product c x q) :=
  .step rfl (fun _ u v r hr => by
    rw [show r = x.record c u v from hr]
    exact ⟨rfl,trivial,.shared (c := 0) (by simp [Slice.record])⟩) fun _ _ => sub

/-- A meeting that asks nothing of the other lanes. -/
theorem join {ord : Bool} {tail : Told → Pick → List (List (Ev Loc))} (hm : Site.matrices pc = 0) {arg : Nat}
    (safe : ∀ u v, (⟨tail u v,[]⟩ : Rec).fails = false)
    (sub : Fair t (if published pc then i+1 else i) q) :
    Fair t i (.ask (meeting t pc arg ord (fun _ => true) tail (fun _ _ => true) (fun _ _ => True)) fun _ _ => q) :=
  .meet (fun h => by omega) (fun _ _ => rfl) (fun _ _ _ => ⟨rfl,trivial⟩) safe fun _ _ => sub

theorem elect (hp : plainMeet pc = true) (sub : Fair t i q) : Fair t i (Tree.elect t pc q) := by
  simp only [plainMeet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp
  exact join hp.1 (fun _ _ => rfl) (by rw [hp.2]; exact sub)

theorem whenElected (hp : plainMeet pc = true) (yes : Fair t i q) (no : Fair t i q') :
    Fair t i (Tree.whenElected t pc q q') := elect hp (by split <;> assumption)

theorem barWarp (hm : Site.matrices pc = 0) (sub : Fair t (if published pc then i+1 else i) q) :
    Fair t i (Tree.barWarp t pc q) := join hm (fun _ _ => rfl) sub

theorem bar {x : Bar} (hp : plainMeet pc = true) (ha : Site.agreed pc = true) (sub : Fair t i q) :
    Fair t i (Tree.bar t pc x q) := by
  simp only [plainMeet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp
  exact .meet (fun h => by omega) (fun ins h => List.all_eq_true.mpr fun q _ => by
    cases ho : ins q with
    | none => rfl
    | some o => exact beq_iff_eq.mpr ((h q o ho).2.1 ha))
    (fun _ _ _ => ⟨rfl,trivial⟩) (fun _ _ => rfl) fun _ _ => by rw [hp.2]; exact sub

/-- Lane 0's number is this lane's own. -/
theorem shfl {y : Nat} (hp : plainMeet pc = true) (ha : Site.agreed pc = true) (sub : Fair t i q) :
    Fair t i (Tree.shfl t pc y y q) := by
  simp only [plainMeet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp
  exact .meet (fun h => by omega) (fun _ _ => rfl) (fun u _ h => by
    obtain ⟨o,ho,-,hy,-⟩ := h 0
    simp only [ho,Option.isSome_some,Option.map_some,hy ha,and_self]) (fun _ _ => rfl)
    fun _ _ => by rw [hp.2]; exact sub

theorem tiles (sub : Fair t i q) : Fair t i (Tree.tiles k q) := .arg (v := pars[23]) rfl (by decide) sub

theorem bounds {s : Nat} (hs : s < B k) (sub : Fair t i q) : Fair t i (Tree.bounds k s q) := by
  have given {s : Nat} (hs : s ≤ B k) : Given k (Arr.cu.addr k + 4*s) :=
    ⟨.cu,by decide,by omega,by simp only [Arr.size]; omega⟩
  exact .given (given hs.le) rfl (.given (given hs) rfl sub)

end Tree.Fair

namespace Step

theorem fair {ss : List Step} {j n : Nat} (hv : ss.all (fun s => s.vote.all plainMeet) = true)
    (sub : Tree.Fair t i q) : Tree.Fair t i (ss.foldr (Step.tree t j n) q) := by
  induction ss with
  | nil => exact sub
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    have act {q : Tree} (sub : Tree.Fair t i q) : Tree.Fair t i (s.act.tree t.1 j n q) := by
      cases s.act
      exacts [.wait sub,.commit sub,.fence sub,.product sub]
    have sub := ih hv.2
    unfold Step.tree at *
    rw [List.foldr_cons]
    split
    · exact act sub
    · rename_i pc e; exact .whenElected (by simpa [e] using hv.1) (act sub) sub

theorem project {ss : List Step} {j n : Nat} {ops : List MbOp} (sub : Tree.Projects q ops) :
    Tree.Projects (ss.foldr (Step.tree t j n) q) (ss.flatMap (Step.ticks (decide (elected t)) j n) ++ ops) := by
  induction ss with
  | nil => exact sub
  | cons s ss ih =>
    have act {q : Tree} {ops : List MbOp} (sub : Tree.Projects q ops) :
        Tree.Projects (s.act.tree t.1 j n q) ((s.act.tick j n).toList ++ ops) := by
      cases s.act
      exacts [.ask fun _ _ _ => sub,.ask fun _ _ _ => sub,.silent rfl sub,.silent rfl sub]
    rw [List.flatMap_cons,List.append_assoc,List.foldr_cons]
    generalize ss.foldr (Step.tree t j n) q = q at ih ⊢
    generalize ss.flatMap _ ++ ops = ops at ih ⊢
    unfold Step.tree Step.ticks
    cases s.vote with
    | none => exact act ih
    | some pc =>
      refine .whenElected (fun e => ?_) fun e => ?_
      · simpa [e] using act ih
      · simpa [e] using ih

end Step
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Step.fair
#print axioms Lachesis.GatedDelta.Step.project
