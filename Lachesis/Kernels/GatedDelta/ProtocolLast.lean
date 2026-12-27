import Kernels.GatedDelta.ProtocolSound
import Kernels.FA4Causal.Ring.Last

/-! # The parity of a stalled word

A tested word is already initialized even if its first acquisition
has not happened. The last state can be read at the boundary between
a filled phase and an unfilled phase. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring
open scoped Classical

/-- A successful test of the last state, stated on the admitted
restriction alone. -/
def Answer {I : Ids} {E : Type} (G : Exec I E) (fp : List I.Loc) (m : Nat) : Prop :=
  ∃ v : Val, v.obj = true ∧
    (∃ w l, l ∈ fp ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ∧
    (∀ w l, l ∈ fp → G.Writes w → G.In w l →
       (∀ w', G.Writes w' → G.In w' l → ¬G.co w w') → G.wv w = v) ∧
    (Cond.parity (m % 2 == 0)).eval v = some true

theorem Answer.answersLast {I : Ids} {E : Type} {D : E → Prop}
    {X : Exec I E} {Y : Exec I {e // D e}} {b : E} {m : Nat} {fp : List I.Loc}
    (ok : Answer Y fp m) (same : X.fp b = fp)
    (wait : Acquire X b (.parity (m % 2 == 0))) : X.AnswersLast Y b := by
  subst fp
  obtain ⟨v,obj,ex,all,h⟩ := ok
  refine ⟨v,obj,ex,all,?_⟩
  obtain ⟨_,_,_,_,_,_,he⟩ := wait
  simp [Exec.acc?,he,Op.withVal,Op.answers,h]

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {x : MbWord} {m : Nat}

/-- Every seat of phase m is present in the admitted execution. -/
def Journal.Filled (J : Journal H c) (x : MbWord) (m : Nat) : Prop :=
  ∀ p, p < x.mode.slots → ∃ a, J.happened (.arrive x m p) a

theorem ReturnWord.filled (W : ReturnWord J) (rules : J.plan.Rules H.X) (m : Nat) :
    J.Filled returned m ↔ 128 * (m+1) ≤ W.arrivals.card := by
  rw [← show (W.returns rules).arrivals = W.arrivals from rfl,
    ← Returns.complete_iff H.ok (W.anchored rules)]
  constructor
  · intro h p
    obtain ⟨a,h⟩ := h p.val p.isLt
    exact ⟨a,(W.members a).mpr ⟨_,_,h⟩,Fin.ext h.slot.1,h.slot.2⟩
  · intro h p hp
    obtain ⟨a,ha,who,turn⟩ := h ⟨p,hp⟩
    change (J.slot a).1 = _ at who
    change (J.slot a).2 = m at turn
    have post := W.posted ha
    rw [who,turn] at post
    exact ⟨a,post⟩

theorem ReturnWord.answer (W : ReturnWord J) (rules : J.plan.Rules H.X)
    (done : ∀ j, m = j+1 → J.Filled returned j)
    (missing : ¬J.Filled returned m) : Answer H.X (mb c returned.off) m := by
  have passed : W.arrivals.card / 128 = m := by
    have small := mt (W.filled rules m).mpr missing
    cases m with
    | zero => omega
    | succ j =>
      have big := (W.filled rules j).mp (done j rfl)
      omega
  obtain ⟨l,hl⟩ := W.word.byte
  obtain ⟨⟨w,hw⟩,_⟩ := Exec.MbWord.last H.ok W.word hl
  refine ⟨.mbar (MbState.after 128 W.arrivals.card),rfl,
    ⟨w,l,(W.bytes l).mp hl,hw⟩,fun _ y hy => ?_,?_⟩
  · exact (Exec.MbWord.last H.ok W.word ((W.bytes y).mpr hy)).2 _
  · simp [Cond.eval,MbState.after,passed]
    split <;> omega

theorem Journal.Sound.answer (ok : J.Sound) (now : J.present x)
    (done : ∀ j, m = j+1 → J.Filled x j)
    (missing : ¬J.Filled x m) : Answer H.X (mb c x.off) m := by
  by_cases old : ordinary x
  · obtain ⟨z,word,fp⟩ := ok.word x now old
    obtain ⟨s,n,S,hl⟩ := word.last (fun _ => trivial) ok.rules H.ok
    have iff : ∀ j, J.Filled x j ↔ j < n := by
      intro j
      rw [← hl.complete_iff ok.rules word]
      simp [Filled,Plan.Filled,plan,old]
    have eq : n = m := by
      have small := mt (iff m).mpr missing
      cases m with
      | zero => omega
      | succ j =>
        have big := (iff j).mp (done j rfl)
        omega
    subst n
    obtain ⟨l,hl'⟩ := word.byte
    refine ⟨_,Mode.state_obj x.mode m S,⟨s,l,(fp l).mp hl',hl.writes,
      (hl.same l).mpr hl',?_⟩,?_,?_⟩
    · intro a ha hal hco
      rcases hl.maximal a ha ⟨l,hal,hl'⟩ with rfl | has
      · exact H.ok.wf.co_irrefl _ hco
      exact H.ok.co_cycle hco has
    · intro a y hy ha hay last
      have hzy := (fp y).mpr hy
      rcases hl.maximal a ha ⟨y,hay,hzy⟩ with rfl | has
      · exact hl.value
      exact (last _ hl.writes ((hl.same y).mpr hzy) has).elim
    · unfold MbWord.mode
      split <;> simp [Mode.state,Cond.eval] <;> split <;> omega
  obtain rfl := nonordinary now.live old
  obtain ⟨W⟩ := ok.state now
  exact W.answer ok.rules done missing

end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.Journal.Sound.answer
