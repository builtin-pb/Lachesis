import Kernels.GemmFp4.Moving

/-! # Separation of synchronization words from data -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

def BarrierArea (l : Loc) : Prop := ∃ u o, l = octet u o ∧ o < 104

def Stored (l : Loc) : Prop :=
  Soft l ∨ Cell l ∨ ∃ u, l = Loc.hand u ∨ l = .alloc u 2

theorem soft_out {u o : Nat} (lo : o < 104) (soft : Soft (octet u o)) : False := soft lo

private theorem word_byte {u o : Nat} (hi : o + 8 ≤ 104) {l : Loc} (here : l ∈ bytes u o 8) :
    BarrierArea l := by
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp here
  exact ⟨_,_,rfl,by omega⟩

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e : E} {l : Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad

theorem area (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (mem : X.In e l) :
    Stored l ∨ Counter l ∨ BarrierArea l := by
  cases ev : X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit g b =>
    simp only [Exec.In,fp,ev] at mem
    rcases unit_kind a h hr hx ad ev with ⟨_,⟨soft,_⟩|⟨cell,_⟩⟩ | ⟨_,_,eq,lo,_⟩
    · exact .inl (.inl (soft l mem))
    · exact .inl (.inr (.inl (cell l mem)))
    rw [eq] at mem
    exact .inr (.inr (word_byte lo mem))
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨ls,o⟩ := b
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      obtain ⟨_,tag⟩ := owned_event a h hr hx ad ev
      cases tag with
      | data soft => exact .inl (.inl (soft l mem).soft)
      | word lo => exact .inr (.inr (word_byte lo mem))
      | sync count => cases List.mem_singleton.mp mem; exact .inr (.inl count)
      | pool => exact .inl (.inr (.inr ⟨_,.inr (List.mem_singleton.mp mem)⟩))
      | hand => exact .inl (.inr (.inr ⟨_,.inl (List.mem_singleton.mp mem)⟩))
      | cells cells => exact .inl (.inr (.inl (cells l mem)))
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at hm

theorem phase_access {u o : Nat} (lo : o < 104) (hi : ¬X.IsInit e) (hm : X.IsMemOp e)
    (mem : X.In e (octet u o)) :
    X.obj e ∨ ∃ t q k ls c, X.ev e = .own t q k (.acc ⟨ls,.fresh c⟩) := by
  cases ev : X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit g b =>
    simp only [Exec.In,fp,ev] at mem
    rcases unit_kind a h hr hx ad ev with ⟨_,⟨soft,_⟩|⟨cell,_⟩⟩ | ⟨_,_,eq,_,obj⟩
    · exact (soft_out lo (soft _ mem)).elim
    · obtain ⟨_,_,_,bad⟩ := cell _ mem; cases bad
    exact .inl (by rw [Exec.obj,acc?,ev]; exact obj)
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨ls,o'⟩ := b
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      obtain ⟨_,tag⟩ := owned_event a h hr hx ad ev
      cases tag with
      | data soft => exact (soft_out lo (soft _ mem).soft).elim
      | word _ kind =>
        rcases kind with obj | ⟨c,rfl⟩
        · exact .inl (by simpa [Exec.obj,acc?,ev] using obj)
        exact .inr ⟨_,_,_,_,_,rfl⟩
      | sync count => cases List.mem_singleton.mp mem; exact count.elim
      | cells cells => obtain ⟨_,_,_,bad⟩ := cells _ mem; cases bad
      | _ => cases List.mem_singleton.mp mem
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at hm

end Lachesis.GemmFp4
