import Kernels.DeepSeekRouter.Schedule

/-! # Checking a schedule by listing one slot per meeting

The counter advances on a failed instruction too. In particular, there
cannot be additional meetings hidden among the intervening instructions. -/

namespace Lachesis.Router.Meet
open Front Exec Warp
open AllReduce.Meet (advance mono)

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
    {i j m n a b pc : Nat} {o x : Offer} {ins y : Offers}
    {site : Nat → Nat} {l : Location} {rs : Actions}

theorem monotone (live : ∀ x, i ≤ x → x < j → ¬Exited (S.prog.env t) (P.state x))
    (le : i ≤ j) : (P.state i).meets ≤ (P.state j).meets := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j lo ih =>
    exact (ih fun x hx h => live x hx (by omega)).trans
      (mono (P.toTrack.next j (live j lo (by omega))))

theorem strict (h : MeetR (P.recd i) l o ins)
    (live : ∀ x, i ≤ x → x < j → ¬Exited (S.prog.env t) (P.state x))
    (lt : i < j) : (P.state i).meets < (P.state j).meets := by
  have lo := monotone (P := P) (fun x _ h => live x (by omega) h) (show i+1 ≤ j from lt)
  obtain ⟨_,_,inc⟩ := advance (P.next i (live i le_rfl lt)) h
  omega

/-- The meeting we predict at index i. -/
structure Slot (P : H.Prefix t allow) (i m pc arg : Nat) : Prop where
  live : ¬Exited (S.prog.env t) (P.state i)
  good : Follows (S := S) t.1 allow (P.recd i)
  first : ∃ ins, First (P.recd i) ((S.prog.env t).meet full m) ⟨pc,arg⟩ ins
  only : ∀ l o ins, MeetR (P.recd i) l o ins → l = (S.prog.env t).meet full m ∧ o = ⟨pc,arg⟩

theorem Slot.offered (s : Slot P i m pc a) :
    ∃ ins, MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨pc,a⟩ ins := by
  obtain ⟨ins,h⟩ := s.first
  exact ⟨ins,0,0,h⟩

theorem Slot.ordinal (s : Slot P i m pc a) : (P.state i).meets = m := by
  obtain ⟨_,eq,_⟩ := advance (P.next i s.live) s.offered.choose_spec
  exact (same_place eq.symm).2.2

def Found (P : H.Prefix t allow) (m pc a : Nat) : Prop :=
  ∃ i, (∀ x < i, ¬Exited (S.prog.env t) (P.state x)) ∧ Slot P i m pc a

theorem same_step (s : Slot P j m pc a) (num : (P.state i).meets = m)
    (hi : i ≤ P.cut) (hit : MeetR (P.recd i) l o ins)
    (live : ∀ x < j, ¬Exited (S.prog.env t) (P.state x)) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · have h := strict (P := P) hit (fun x _ h => live x h) lt
    rw [num,s.ordinal] at h
    exact (lt_irrefl _ h).elim
  · exact eq
  · have h := strict (P := P) s.offered.choose_spec (fun x _ h => P.running _ (h.trans_le hi)) lt
    rw [num,s.ordinal] at h
    exact (lt_irrefl _ h).elim

theorem scheduled (all : ∀ m ≤ n, ∃ a, Found P m (site m) a) : Plan P site n := by
  intro i le _ lim l o ins hit
  obtain ⟨a,j,live,s⟩ := all _ lim
  obtain rfl := same_step s rfl le hit live
  obtain ⟨eq,h⟩ := s.only _ _ _ hit
  exact ⟨s.good,eq,congrArg Offer.site h⟩

theorem Sent.matches (sent : Sent P m i o) (found : Found P m pc a) :
    o = ⟨pc,a⟩ := by
  obtain ⟨v,hit⟩ := sent.representative
  obtain ⟨j,live,s⟩ := found
  obtain rfl := same_step s sent.index sent.le hit live
  exact (s.only _ _ _ hit).2

theorem Found.of_record {r : Record} (p : P.toTrack.Path 0 n rs)
    (hit : (i,r) ∈ rs) (ok : Follows (S := S) t.1 allow r)
    (first : First r ((S.prog.env t).meet full m) ⟨pc,a⟩ ins)
    (only : ∀ l o ins, MeetR r l o ins → l = (S.prog.env t).meet full m ∧ o = ⟨pc,a⟩) :
    Found P m pc a := by
  obtain ⟨_,lt,eq⟩ := p.record hit
  subst r
  exact ⟨i,fun x h => (p.at_step (Nat.zero_le _) (h.trans lt)).1,
    (p.at_step (Nat.zero_le _) lt).1,ok,⟨_,first⟩,only⟩

end Lachesis.Router.Meet
#print axioms Lachesis.Router.Meet.scheduled
