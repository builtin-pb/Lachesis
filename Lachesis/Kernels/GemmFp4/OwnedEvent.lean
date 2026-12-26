import Kernels.GemmFp4.OwnedAt
/-! # A numeric write in program order is to bytes -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ} {m : Nat} {r : StepOut Loc} {e : E}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)

include a h hr hx ad

theorem owned_event {q k} {b : Access Loc Empty .thread} (ev : X.ev e = .own t q k (.acc b)) :
    ∃ pc, Own pc t.1.val b.fp b.op := by
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨m,j,_,_,hit⟩ := Prog.own_name named ev
  obtain ⟨r,row,at_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨pc,tag⟩ := record_cases a h hr hx ad (fun r => ∃ pc, Owned pc t.1.val r)
    ⟨0,by simp [Owned]⟩ (fun made run ok => ⟨_,owned h made run ok⟩) row
  exact ⟨pc,tag st (List.mem_of_getElem? hs) b (List.mem_of_getElem? hb)⟩

omit a h hr hx ad in
theorem Own.cell {owner pc : Nat} {ls : List Loc} {o : Op Empty .thread} {l : Loc}
    (form : Own pc owner ls o) (mem : l ∈ ls) (cell : Cell l) :
    (∃ b y, o = Op.rmw .weak (.alloc b 16) none y) ∨ ∃ i y, o = Op.rmw .weak (.dealloc i 0 16) none y := by
  obtain ⟨u,i,j,rfl⟩ := cell
  cases form with
  | data soft _ => exact (soft _ mem).soft.elim
  | word => obtain ⟨_,_,bad⟩ := mem_bytes.mp mem; cases bad
  | sync count => cases List.mem_singleton.mp mem; exact count.elim
  | cells _ _ edit => exact edit
  | _ => cases List.mem_singleton.mp mem

theorem thread_store (valid : ¬X.Invalid) {y : E} {l : Loc} {n : Nat}
    (po : X.po y e) (wr : X.Writes e) (here : X.In e l) (num : X.wv e = .num n) : (X.space l).bits = 8 := by
  apply byte_wide hx
  intro cell
  obtain ⟨t,r,q,j,k,x,y,_,ev,_⟩ := po
  cases y with
  | acc b =>
    obtain ⟨fp,o⟩ := b
    rw [Exec.In,Exec.fp,ev] at here
    have good : o.defined := by
      by_contra bad
      exact valid (.inl ⟨e,⟨_,o.mapR Empty.elim⟩,by rw [acc?,ev]; rfl,by simpa using bad⟩)
    rcases (owned_event a h hr hx ad ev).choose_spec.cell here cell with ⟨b,y,rfl⟩ | ⟨i,y,rfl⟩ <;>
      cases y <;> simp [wv,acc?,ev,Op.defined,Upd.eval] at good num
    all_goals split at num <;> simp_all
  | _ => simp [Writes,acc?,ev] at wr

end Lachesis.GemmFp4
