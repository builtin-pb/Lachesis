import Kernels.MegaMoeEightGpus.Ring2.Last

/-! # A blocked object wait in the full trace, using only the admitted cut

At a token wait its phase lacks a seat. At a parity wait for n either
phase n−1 lacks a seat or phase n has already completed. The latter
possibility must be excluded using the reuse path for the word. -/
namespace Lachesis.Exec.Ring2.Plan
variable {I : Ids} {E W : Type} {X : Exec I E} {D : E → Prop}
  {G : Exec I {e // D e}} {P : Plan W {e // D e}} {w : W}
  {z s : {e // D e}} {b : E} {n m : Nat} {S : Finset Nat}
  {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sm : Strength Rd} {v : Val}
  (h : G.Admitted) (hw : P.Word G w z)
  (blocked : X.Blocked D G b) (hit : ∀ l, X.In b l ↔ G.In z l)

include h hw blocked hit

theorem Last.denied (hl : P.Last G w z s n S)
    (ans : ((X.acc? b).map fun a => (a.2.withVal ((P.mode w n).state n S)).answers) = some true) :
    False := by
  obtain ⟨l,hz⟩ := hw.byte
  have inside := (hl.same l).mpr hz
  have solved : X.AnswersLast G b := by
    refine ⟨_,Mode.state_obj ..,⟨s,l,(hit l).mpr hz,hl.writes,inside,?_⟩,?_,ans⟩
    · intro e wr at_ next
      rcases hl.maximal e wr ⟨l,at_,hz⟩ with rfl|back
      · exact h.wf.co_irrefl _ next
      exact h.wf.co_irrefl s (h.wf.co_trans _ _ _ next back ⟨l,inside,inside⟩)
    intro e y ok wr there last
    have same := (hit y).mp ok
    rcases hl.maximal e wr ⟨y,there,same⟩ with rfl|back
    · exact hl.value
    exact (last s hl.writes ((hl.same y).mpr same) back).elim
  exact solved.not_blocked blocked

theorem Rules.parity_halt (H : P.Rules G) (plain : (P.mode w 0).named = false)
    (ev : X.ev b = .own t r k (.acc ⟨fp,.read sm (.wait (.parity (m%2 == 0))) v⟩)) :
    (∃ j, m=j+1 ∧ ¬ P.Filled w j) ∨ P.Filled w m := by
  by_contra bad
  push Not at bad
  obtain ⟨done,late⟩ := bad
  obtain ⟨s,n,S,hl⟩ := hw.last H h
  have upper := Nat.le_of_not_lt (mt (hl.complete_iff H hw m).mpr late)
  have lower : m ≤ n := by
    cases m with
    | zero => omega
    | succ j => exact (hl.complete_iff H hw j).mp (done j rfl)
  have eq : m=n := by omega
  subst n
  apply hl.denied h hw blocked hit
  have same := (H.named w m).trans plain
  cases hm : P.mode w m <;> simp only [hm,Mode.named,Bool.true_eq_false] at same
  simp only [acc?,ev,Op.mapR,Option.map_some,Op.withVal,Op.answers,Mode.state,Cond.eval]
  rcases Nat.mod_two_eq_zero_or_one m with eq|eq <;> simp [eq]

theorem Rules.token_halt (H : P.Rules G) (bar : (P.mode w 0).named = true)
    (ev : X.ev b = .own t r k (.acc ⟨fp,.read sm (.wait (.past m)) v⟩)) :
    ¬ P.Filled w m := by
  intro full
  obtain ⟨s,n,S,hl⟩ := hw.last H h
  have lower := (hl.complete_iff H hw m).mp full
  apply hl.denied h hw blocked hit
  have same := (H.named w n).trans bar
  cases hm : P.mode w n <;> simp only [hm,Mode.named,Bool.false_eq_true] at same
  simp [acc?,ev,Op.mapR,Op.withVal,Op.answers,Mode.state,Cond.eval,BarState.phase,lower]

end Lachesis.Exec.Ring2.Plan
#print axioms Lachesis.Exec.Ring2.Plan.Rules.parity_halt
#print axioms Lachesis.Exec.Ring2.Plan.Rules.token_halt
