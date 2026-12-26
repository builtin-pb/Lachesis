import Kernels.GemmFp4.CellStays

/-! # A written byte of global memory occurs once in its writer's footprint -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


theorem output_once {l : Loc} (wr : X.Writes w) (mem : X.In w l) (sp : X.space l = .global) :
    (X.wv w).obj = false ∧ (X.fp w).Nodup := by
  have soft : Soft l := by
    rw [hx.space] at sp
    cases l with
    | heap => trivial
    | byte _ o _ => rcases o with _ | ⟨_,_ | _⟩ <;> [trivial; cases sp; cases sp]
    | _ => cases sp
  refine ⟨soft_write a h hr hx ad soft mem wr,?_⟩
  by_cases ini : X.IsInit w
  · obtain ⟨_,_,ev⟩ := ini
    rw [fp,ev]
    exact List.nodup_singleton _
  obtain ⟨j,_,loc⟩ := confined rfl h hr hx wr ini mem sp
  obtain ⟨i,b,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
  cases ev : X.ev w with
  | init => exact (ini ⟨_,_,ev⟩).elim
  | unit g z =>
    simp only [Exec.In,fp,ev] at mem ⊢
    rcases unit_kind a h hr hx ad ev with ⟨_,⟨_,_,_,once⟩|⟨cell,_⟩⟩|⟨_,_,eq,_⟩
    · exact once (by simpa [Writes,acc?,ev] using wr) _ _ mem
    · obtain ⟨_,_,_,bad⟩ := cell _ mem; cases bad
    rw [eq] at mem
    obtain ⟨_,_,bad⟩ := mem_bytes.mp mem
    cases bad
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨ls,o⟩ := b
      have wo : o.writes := by simpa [Writes,acc?,ev,writes_mapR] using wr
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      obtain ⟨_,tag⟩ := owned_event a h hr hx ad ev
      cases tag with
      | data at_ =>
        rcases at_ _ mem with ⟨_,off,_⟩|⟨_,bad,_⟩
        · cases wo.symm.trans off
        cases bad
      | word => simp at mem
      | sync count => cases List.mem_singleton.mp mem; exact count.elim
      | cells cs => obtain ⟨_,_,_,bad⟩ := cs _ mem; cases bad
      | _ => cases List.mem_singleton.mp mem
    | _ => simp [Writes,acc?,ev] at wr

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.output_once
