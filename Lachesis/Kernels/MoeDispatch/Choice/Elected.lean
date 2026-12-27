import Kernels.MoeDispatch.Choice.Offers
import Kernels.MoeDispatch.Choice.Mask

/-! # The winning lane for a destination

Interpret the four replies at each lane independently of which other
lanes have left the vote. For a valid expert this lane is itself in the
mask, so the first-bit instruction succeeds. The earlier set bits
are exactly the earlier IDs belonging to the same owner.
-/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send

variable {S : Launches} {C : Calls} {H : History S C} {t v : S.Thread} {e f : H.E}
    {x y : Ev Location} {i k a b s m q : Nat} (D : H.Sends) (ids : H.IDReads)
    (hk : t.1.val/8%6 = 1) (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (hu : t.2.2.val < 8) (ev : H.X.ev e = .own t (t,i) k x)
    (lt : (D.plan t hk).offerAt 3 < i)
include ids hn ev

theorem ballot_agree (hu : t.2.2.val < 32) (hv : v.1.val/8%6 = 1) (lv : v.2.2.val < 32)
    (idx : v.1.val = t.1.val) (cta : v.2.1.val = t.2.1.val)
    (fv : H.X.ev f = .own v (v,a) b y) (hm : m < 4)
    (tt : (D.plan t hk).offerAt m < i) (vt : (D.plan v hv).offerAt m < a) :
    ((D.plan t hk).a.lane.votes.atVote m).ins = ((D.plan v hv).a.lane.votes.atVote m).ins := by
  funext l
  rw [D.ballot_value ids hk hn hu ev hm tt,
    D.ballot_value ids hv (by rw [idx]; exact hn) lv fv hm vt,idx,cta]

include lt hu

theorem mask_at (hq : q < 8) (hs : s < 32) :
    ((D.plan t hk).a.lane.votes.same q).testBit s = true ↔
      s < 8 ∧ owner C (t.1.val/48) (t.1.val%8) t.2.1.val s = some q := by
  have args := fun m (hm : m < 4) =>
    D.ballot_value ids hk hn (by omega) ev hm (((D.plan t hk).offer_le hm).trans_lt lt) ⟨s,hs⟩
  rw [Ballots.voted _ hs hq args]
  by_cases h : s < 8
  · rw [ite_eq_left h,owner_id]
    split <;> simp_all only [true_and,false_and,Option.some.injEq,reduceCtorEq]
  rw [ite_eq_right h]
  simp [h,show ¬active invalid by decide]

theorem elected :
    let p := D.plan t hk
    (p.elected ↔ Dispatch.first C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val) ∧
    (p.elected → owner C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val =
      some (rank (p.a.lane.expert t.2.2.val))) := by
  intro p
  let id := p.a.lane.expert t.2.2.val
  have actual : id = idValue C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val :=
    D.expert_value ids hk hn hu ev ((p.id_offer hu 3).trans lt)
  have own : owner C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val =
      if active id then some (rank id) else none := by rw [owner_id,actual]
  change (active id ∧ leader (p.a.lane.votes.same (rank id)) = t.2.2.val ↔ _) ∧ _
  by_cases ok : active id
  · rw [ite_eq_left ok] at own
    refine ⟨?_,fun _ => own⟩
    have has (s) (hs : s < 8) :
        (p.a.lane.votes.same (rank id)).testBit s = true ↔
          owner C (t.1.val/48) (t.1.val%8) t.2.1.val s = some (rank id) := by
      exact (D.mask_at ids hk hn hu ev lt (rank_lt ok) (show s < 32 by omega)).trans (and_iff_right hs)
    rw [and_iff_right ok,leader_iff (show t.2.2.val < 32 by omega) ((has _ hu).mpr own),
      Dispatch.first,own,and_iff_right (show (some (Send.rank id)).isSome = true from rfl)]
    constructor
    · intro earlier l hl same
      have hit := (has l (by omega)).mpr same
      rw [earlier l hl] at hit
      contradiction
    intro earlier l hl
    exact Bool.eq_false_iff.mpr (fun hit => earlier l hl ((has l (by omega)).mp hit))
  rw [ite_eq_right ok] at own
  exact ⟨by simp [ok,Dispatch.first,own],fun h => (ok h.1).elim⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.elected
