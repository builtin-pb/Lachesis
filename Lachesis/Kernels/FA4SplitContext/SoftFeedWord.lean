import Kernels.FA4SplitContext.SoftFeedLaw
import Kernels.FA4SplitContext.SoftRing

/-! # Isolation of the three shared words

The low-region classification supplies the creator and the two
possible kinds of writers. The softmax script classifies every
thread contribution below lane 256. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n o d : Nat}
  {e q : H.E} {w : Port}

structure Producers (H : History c S p f a) (x u : Nat) : Prop where
  commit : ∀ ⦃w : Port⦄ ⦃e⦄, Low.Emission H x (w.base+8*u) e →
    w=.score ∧ ∃ j, Commit H x u j e
  correct : ∀ ⦃w : Port⦄ ⦃t : S.Thread⦄ ⦃i n tx v e⦄, t.1.val=1 → t.2.1.val=x →
    256 ≤ t.2.2.val → Link.Stage H t i 0 (w.fp x u)
      (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e →
    w=.lower ∧ t.2.2.val/128=2 ∧ ∃ j, CorrPost H t u j e

theorem classified (C : Certified H) (hu : u<2) (B : Producers H x u)
    (signal : Low.Sender H x (w.base+8*u) e) :
    (plan H x u).Arr w e := by
  rcases signal with ⟨t,i,n,tx,v,ht,hx,_,st⟩|bulk
  · rcases lt_or_ge t.2.2.val 256 with hw|rest
    · subst x
      have small : w.base+8*u ≤ 136 := by cases w <;> simp only [Port.base] <;> omega
      obtain ⟨_,_,j,⟨eq,sent⟩|⟨eq,won,sent⟩⟩ := label C ht hw small st
      · unfold flag stage at eq
        have yes : w=.lower ∧ t.2.2.val/128=u := by
          cases w <;> simp only [Port.base] at eq <;> first | omega | exact ⟨rfl,by omega⟩
        obtain ⟨rfl,same⟩ := yes
        exact ⟨j,_,Offer.low ⟨ht,rfl,same⟩ rfl sent⟩
      unfold flag stage at eq
      have yes : w=.upper ∧ t.2.2.val/128=u := by
        cases w <;> simp only [Port.base] at eq <;> first | omega | exact ⟨rfl,by omega⟩
      obtain ⟨rfl,same⟩ := yes
      exact ⟨j,_,Offer.high ⟨ht,rfl,same⟩ rfl won sent⟩
    obtain ⟨rfl,hc,j,sent⟩ := B.correct (w:=w) ht hx rest st
    exact ⟨j,_,Offer.corrected ⟨ht,hx,hc⟩ rfl sent⟩
  obtain ⟨rfl,j,sent⟩ := B.commit (w:=w) bulk
  exact ⟨j,0,Offer.commit rfl sent⟩

theorem Offer.uses (h : Offer H x u j d e w) :
    H.X.fp e=w.fp x u ∧ H.X.Reads e ∧ H.X.obj e := by
  cases h with
  | commit _ sent =>
    obtain ⟨_,_,_,_,_,_,_,A⟩ := sent
    refine ⟨?_,?_,?_⟩
    · rw [fp_unit A.event]
      simp only [Access.signal,Port.fp,Port.base,shared,List.map_map]
      rfl
    · rw [Exec.Reads,acc?,A.event]; rfl
    rw [obj,acc?,A.event]; rfl
  | low lane _ sent | high lane _ _ sent =>
    obtain ⟨_,_,_,A⟩ := sent
    obtain ⟨_,rfl,rfl⟩ := lane
    exact ⟨W15.shared_fp A.event,by rw [Exec.Reads,acc?,A.event]; rfl,
      by rw [obj,acc?,A.event]; rfl⟩
  | corrected lane _ sent =>
    obtain ⟨_,_,_,A⟩ := sent
    rw [← lane.cta]
    exact ⟨W15.shared_fp A.event,by rw [Exec.Reads,acc?,A.event]; rfl,
      by rw [obj,acc?,A.event]; rfl⟩

theorem Take.uses (h : Take H x u n e w) :
    H.X.fp e=w.fp x u ∧ H.X.Reads e ∧ H.X.obj e := by
  cases h with
  | soft lane _ heard =>
    obtain ⟨_,_,_,A⟩ := heard
    obtain ⟨_,rfl,rfl⟩ := lane
    exact ⟨W15.shared_fp A.event,by rw [Exec.Reads,acc?,A.event]; rfl,
      by rw [obj,acc?,A.event]; rfl⟩
  | matrix _ _ got =>
    obtain ⟨_,_,_,_,_,A⟩ := got
    exact ⟨W15.shared_fp A.event,by rw [Exec.Reads,acc?,A.event]; rfl,
      by rw [obj,acc?,A.event]; rfl⟩

theorem isolated (F : Frame H) (C : Certified H) (hu : u<2) (B : Producers H x u)
    (active : (plan H x u).Active w ∨ ∃ e, H.X.fp e=w.fp x u ∧ H.X.Reads e ∧ H.X.obj e) :
    ∃ z, H.X.fp z=w.fp x u ∧ (plan H x u).Word H.X w z := by
  have ok : Low.slot (w.base+8*u) := by
    cases w <;> simp only [Low.slot,Port.base] <;> omega
  refine Low.word F (Tile.barriers F) ok ?_ ?_ (fun _ h _ => classified C hu B h) active
  · change (Mode.ring (List.replicate w.seats 0) []).state 0 ∅ = _
    have cap : (Low.site (w.base+8*u)).2.val=w.seats := by
      cases w <;> interval_cases u <;> rfl
    simp [Mode.state,Mode.came,Mode.debt,Mode.told,Mode.brought,MbState.fresh,cap]
  rintro e (⟨_,_,h⟩|⟨_,h⟩)
  · exact Offer.uses h
  exact Take.uses h

theorem rules (F : Frame H) (C : Certified H) (hu : u<2) (B : Producers H x u)
    (M : Driver H x u) (R : Recycled H x u) :
    (plan H x u).Rules H.X :=
  law C hu M R (fun w active => by
    obtain ⟨z,_,good⟩ := isolated F C hu B (w:=w) (.inl active)
    exact ⟨z,good⟩)

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.rules
