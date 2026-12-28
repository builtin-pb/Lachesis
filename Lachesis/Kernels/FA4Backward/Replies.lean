import Kernels.FA4Backward.Joined
import Kernels.FA4Backward.Positions

/-! # No completed shuffle can be the first bad control answer

A complete event graph sees every offer. In the admitted restriction
of a hang a different site would leave a failure, which cannot be done.
In both cases a completed shuffle has read its counter and all 32
offers are real. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Script Lachesis.Flow

variable {S : Launches} {H : History S} {t : S.Thread} {m i pc x : Nat} {q : Fin 32}
  {u : Told} {κ : Fin S.launches.length} {site : Nat → Nat} {r : Record}

namespace History

def Covered (H : History S) (t : S.Thread) (i : Nat) :=
  ∀ ⦃k j y⦄, ownAt H.runs t i k j = some y → ∃ a, H.X.ev a = .own t (t,i) k y

def Sound (H : History S) := S.prog.Executes H.runs H.X ∨ ¬H.X.Failed

theorem Present.before {j : Nat} (h : H.Present t j) (lt : i < j) : H.Covered t i := by
  obtain ⟨_,_,_,he⟩ := h
  exact fun _ _ _ => H.earlier he (.inl lt)

theorem full_peers (hw : (job t).ℓ.nthreads % 32 = 0) :
    (S.prog.env t).peers full = 32 := by
  have h := Warp.peers (d:=(job t).d) hw t.2
  obtain ⟨k,c,i⟩ := t
  simp only [Launches.prog]
  split <;> exact h

end History

namespace Slots

theorem ready
    (h : H.Sound) (a : Aligned H t.1 (block t) (warp t) m pc)
    (hr : (H.runs t)[i]? = some (shuffleRecord t m pc x q u))
    (hc : H.Covered t i) :
    MeetOk ({ pc := pc, meets := m } : State) u.ins = true := by
  rcases h with all | ok
  · simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _
    cases hs : u.ins j with
    | none => rfl
    | some o =>
      obtain ⟨v,n,k,b,ins,ho,-⟩ := (H.issued.2.1 _ _ _ _ _ _ _ (shuffle_offer hr) j o).mp hs
      obtain ⟨e,he⟩ := all.own_event ho
      obtain ⟨s,hv,hj⟩ := Option.bind_eq_some_iff.mp ho
      rw [shuffle_slot] at hj
      have hm : MeetR s (some t.1.val,.meet (block t) (warp t) full m) o ins := ⟨k,b,hj⟩
      obtain ⟨y,p,z,rfl⟩ := a hv ⟨e,_,_,he⟩ hm
      rw [(offer hm).2.1]
      simp
  cases ht : MeetOk ({ pc := pc, meets := m } : State) u.ins with
  | true => rfl
  | false =>
    have he : ownAt H.runs t i 1 0 = some .fail := by
      rw [ownAt,hr,shuffleRecord]
      simp only [ht,Bool.false_eq_true,↓reduceIte]
      rfl
    obtain ⟨e,he'⟩ := hc he
    exact (ok ⟨e,_,_,_,he'⟩).elim

theorem answered (D : Setup S) (h : H.Sound)
    (hw : (job t).ℓ.nthreads % 32 = 0)
    (a : Aligned H t.1 (block t) (warp t) m pc)
    (hr : (H.runs t)[i]? = some (shuffleRecord t m pc x q u))
    (hc : H.Covered t i) :
    ShflReply (shuffleRecord t m pc x q u) := by
  have yes := ready h a hr hc
  have hw' : ownAt H.runs t i 1 0 = some (.acc ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached 32)) (u.own 1)⟩) := by
    rw [ownAt,hr,shuffleRecord,← History.full_peers hw]
    simp only [yes,↓reduceIte]
    split <;> rfl
  obtain ⟨e,he⟩ := hc hw'
  rw [shuffle_slot] at he
  apply shuffle_full H.issued.2.1 hr
  intro j
  obtain ⟨v,hv,hj⟩ := lanes D a he j
  obtain ⟨t',i',y,d,w,hr',eq,hl,_⟩ := arrival D a hv
  exact ⟨_,_,_,_,_,hr',eq.trans (shuffle_slot t m).symm,hl.symm.trans hj⟩

end Slots
end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.answered
