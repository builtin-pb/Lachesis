import Kernels.GemmFp4.OwnedEvent

/-! # What moves data and what changes an object -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem moves_mapR {R R' : Type} {p : Perf} (f : R → R') (o : Op R p) : moves (o.mapR f) = moves o := by
  cases o with
  | read _ u _ => cases u with
    | feed o => cases o <;> rfl
    | _ => rfl
  | _ => rfl


theorem Own.empty {owner pc : Nat} {fp : List Loc} {o : Op Empty .thread} (form : Own pc owner fp o) (empty : fp = []) : moves o := by
  cases form with
  | data _ mv => exact mv
  | cells _ has => exact (has empty).elim
  | word => cases empty
  | _ => cases empty

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e : E}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)

include a h hr hx ad

theorem unit_kind {g : E} {b : Access Loc E .unit} (ev : X.ev e = .unit g b) :
    Moved b ∨ ∃ u o, b.fp = bytes u o 8 ∧ o + 8 ≤ 104 ∧ b.op.obj := by
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨t,m,u,j,r,b',_,row,there,_,eq⟩ := Prog.unit_name named ev
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨fp,ops⟩ := Access.mk.inj eq
  rcases record_directed a h hr hx ad row us (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hb) with
    ⟨moved,_⟩|⟨_,_,_,_,_,rfl,hi⟩
  · have mv : moves b.op = moves b'.op := by rw [← moves_mapR nm,ops,moves_mapR]
    have oper : b.op.operand? = b'.op.operand? := by rw [← Op.operand?_mapR b.op nm,ops,Op.operand?_mapR]
    have wr : b.op.writes = b'.op.writes := by rw [← writes_mapR nm,ops,writes_mapR]
    exact .inl (by rw [Moved,mv,oper,fp,wr]; exact moved)
  refine .inr ⟨_,_,fp,hi,?_⟩
  rw [← Op.obj_mapR b.op nm,ops,Op.obj_mapR]
  rfl

theorem empty_safe (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (empty : X.fp e = [])
    (ans : ∀ y, NumericRead X y) :
    (∀ op ∈ X.acc? e, op.2.defined) ∧ (X.Writes e → (X.wv e).owed = false) := by
  cases ev : X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨ls,o⟩ := b
      have move := (owned_event a h hr hx ad ev).choose_spec.empty (by simpa [fp,ev,Ev.fp] using empty)
      cases o with
      | read s u v =>
        cases u <;> try contradiction
        obtain ⟨n,val⟩ := ans e (by simp [Reads,acc?,ev,Op.reads]) (by simp [obj,acc?,ev,Op.obj])
        simp [rv,acc?,ev] at val
        simp [acc?,ev,val,Writes,Op.defined,Op.writes,Val.obj]
      | write => simp [acc?,ev,wv,Op.defined,Val.owed]
      | _ => contradiction
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at hm
  | unit g b =>
    obtain ⟨ls,o⟩ := b
    rcases unit_kind a h hr hx ad ev with ⟨mv,_⟩|⟨u,j,ls',_,_⟩
    swap
    · rw [fp,ev] at empty
      cases ls'.symm.trans empty
    change moves o = true at mv
    cases o with
    | read s u v =>
      cases u with
      | feed =>
        obtain ⟨n,val⟩ := ans e (by simp [Reads,acc?,ev,Op.reads]) (by simp [obj,acc?,ev,Op.obj])
        simp [rv,acc?,ev] at val
        simp [acc?,ev,val,Writes,Op.defined,Op.writes,Val.obj]
    | write => simp [acc?,ev,wv,Op.defined,Val.owed]
    | copy src =>
      obtain ⟨_,_,read⟩ := copy_source a h hr hx ad ev
      obtain ⟨n,val⟩ := ans src (by simp [Reads,acc?,read,Op.reads]) (by simp [obj,acc?,read,Op.obj])
      simp [acc?,ev,wv,Op.defined,val,Val.owed]
    | _ => contradiction

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.empty_safe
