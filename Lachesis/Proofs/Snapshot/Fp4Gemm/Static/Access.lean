import Proofs.Kit.Facts

/-! # What a thread's access is as an event -/
namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {e : E} {t : I.Th} {q : I.Rec} {k : Nat}

theorem own_facts {a : Access I.Loc Empty .thread} (ev : G.ev e = .own t q k (.acc a)) : G.acc? e = some ⟨.thread,a.op.mapR Empty.elim⟩ ∧ G.fp e = a.fp ∧
    (G.Writes e ↔ a.op.writes = true) ∧ (G.Reads e ↔ a.op.reads = true) ∧ G.obj e = a.op.obj ∧ ¬G.IsInit e := by
  obtain ⟨fp,op⟩ := a
  refine ⟨by rw [acc?,ev],by simp [Exec.fp,ev,Ev.fp],?_,?_,?_,by rintro ⟨_,_,h⟩; cases ev.symm.trans h⟩
  · rw [Writes,acc?,ev]; cases op <;> exact Iff.rfl
  · rw [Reads,acc?,ev]; cases op <;> exact Iff.rfl
  · rw [obj,acc?,ev]; cases op with | read _ u _ => cases u <;> rfl | _ => rfl

/-- A read-modify-write reads `y` and leaves its update of it. -/
theorem update_own {fp : List I.Loc} {s : Strength (Rd × Wr)} {u : Upd} {b : Option (Use .thread)} {y : Val}
    (ev : G.ev e = .own t q k (.acc ⟨fp,.rmw s u b y⟩)) : G.Reads e ∧ G.Writes e ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧ G.rv e = y ∧ G.wv e = (u.eval y).getD y :=
  ⟨(own_facts ev).2.2.2.1.mpr rfl,(own_facts ev).2.2.1.mpr rfl,(own_facts ev).2.2.2.2.2,by simp [IsNc,ev],by simp [rv,acc?,ev,Op.mapR,Op.rv?],
    by simp [wv,acc?,ev,Op.mapR]⟩

theorem read_own {fp : List I.Loc} {s : Strength Rd} {u : Use .thread} {y : Val} (ev : G.ev e = .own t q k (.acc ⟨fp,.read s u y⟩)) : G.Reads e ∧ G.rv e = y :=
  ⟨(own_facts ev).2.2.2.1.mpr rfl,by simp [rv,acc?,ev,Op.mapR,Op.rv?]⟩

/-- What writes, and is no initial value, is an access. -/
theorem access_of (mem : G.IsMemOp e) (real : ¬G.IsInit e) : ∃ x, G.acc? e = some x := by
  cases h : G.acc? e with
  | some x => exact ⟨x,rfl⟩
  | none =>
    cases ev : G.ev e with
    | init => exact (real ⟨_,_,ev⟩).elim
    | _ => simp [IsMemOp,Reads,Writes,ev,h] at mem

end Lachesis.Exec
