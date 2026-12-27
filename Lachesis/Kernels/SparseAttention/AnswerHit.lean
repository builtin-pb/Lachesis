import Kernels.SparseAttention.AnswerNumber

/-! # Read the phase and seat of a scheduler action from an executed prefix -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Progress Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n p : Nat} {op : MbOp} {r : Rec} {C : Clock H H.start}

private theorem conflict (tag : Bank.Tag t.1 op r) (high : 229624 ≤ op.offset) :
    ¬ Clear r := by
  intro clear
  have hp : Protected op.offset := .inl ⟨high,by have := tag.word.2.1;omega⟩
  rcases tag.visible with ⟨st,hs,a,ha,hl⟩|⟨st,hs,a,ha,hl⟩
  · exact ((clear.own st hs a ha _ hl).1 t.1 _ rfl).1 hp
  have wr : a.op.writes = true := by
    cases tag with
    | request =>
      simp [askRec] at hs
      subst st
      simp at ha
      rcases ha with rfl|rfl <;> rfl
    | _ => simp [MbOp.offset] at high <;> first | omega | cases hs
  exact ((clear.unit st hs a ha _ hl).2 wr t.1 _ rfl).1 hp

theorem marked (C : Clock H H.start) (past : H.Past t i) (tick : H.AtTick t i op)
    (high : 229624 ≤ op.offset) :
    ∃ r n p, (H.runs t)[i]? = some r ∧ Bank.Tag t.1 op r ∧
      C.Hit t i n p ∧ Mark t n p r ∧ Numbered t (if 5 ≤ p then n+1 else n) op := by

  obtain ⟨r,hr,tag,_⟩ := (Bank.clock H).tag tick
  have le : H.start t ≤ i := by
    by_contra! early
    rcases (C.pre past early hr).2 with h|⟨b,rfl⟩
    · have hp : Protected op.offset := .inl ⟨high,by have := tag.word.2.1;omega⟩
      rcases tag.visible with ⟨st,hs,a,ha,hl⟩|⟨st,hs,a,ha,hl⟩
      · exact h.1 st hs a ha _ _ hl hp
      · exact h.2 st hs a ha _ _ hl hp
    · exact tag.old (offset b,CLC.count b) rfl
  have site : C.Site t i := ⟨past,le,(List.getElem?_eq_some_iff.mp hr).1⟩
  rcases site.classified hr with ⟨cl,_⟩|⟨n,p,_,hit,hm,_⟩
  · exact (conflict tag high cl).elim
  exact ⟨_,_,_,hr,tag,hit,hm,hit.number tick high⟩

end Lachesis.SparseAttention.CLC.Clock

