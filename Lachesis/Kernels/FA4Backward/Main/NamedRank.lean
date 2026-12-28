import Kernels.FA4Backward.Main.NamedOrder
import Kernels.FA4Backward.Main.NamedCTA

/-! # Locating an observed warp meeting in any action embedding

A script position with a meeting has a strictly increasing ordinal.
There are no gaps, either in the projected script or in the recorded
offers of a run. Match the two ordinals, including at a final record
whose own answer is still pending. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {i j n m k μ : Nat} {a : Act} {r : Record} {x : Point}
  {l : Place} {o : Offer} {ins : Offers}

open private project from Kernels.FA4Backward.Main.NamedOrder in
theorem slot_lt (ha : (actions D t)[i]? = some a) (hp : point a = some x)
    (lt : i < j) : slot D t i < slot D t j := by
  have hi : ((actions D t).take j)[i]? = some a := by
    rw [List.getElem?_take_of_lt lt,ha]
  have atX := project hi hp
  rw [List.take_take,Nat.min_eq_left lt.le] at atX
  exact (List.getElem?_eq_some_iff.mp atX).1

open private lift from Kernels.FA4Backward.Main.NamedOrder in
theorem slot_before (lt : m < slot D t j) :
    ∃ i < j, ∃ a x, (actions D t)[i]? = some a ∧ point a = some x ∧ slot D t i = m := by
  unfold slot at lt
  obtain ⟨i,a,ha,hx,eq⟩ := lift (List.getElem?_eq_getElem lt)
  have bound := (List.getElem?_eq_some_iff.mp ha).1
  rw [List.length_take] at bound
  have hi : i < j := by omega
  rw [List.getElem?_take_of_lt hi] at ha
  rw [List.take_take,Nat.min_eq_left hi.le] at eq
  exact ⟨i,hi,a,_,ha,hx,eq⟩

private theorem offered_point (sh : shape t a k r) (met : MeetR r l o ins) :
    ∃ x, point a = some x := by
  cases a with
  | handle =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  | localStep => exact (sh.2 _ _ _ met).elim
  | check | broadcast => exact ⟨_,rfl⟩

theorem point_head (sh : shape t a m r) (hp : point a = some x) :
    ∃ o ins, MeetR r ((S.prog.env t).meet full m) o ins := by
  cases a with
  | handle | localStep => cases hp
  | check pc x _ => exact Point.head (a:=.check pc x) sh.2
  | broadcast pc x => exact Point.head (a:=.broadcast pc x) sh

private theorem prior_offer {rs : List Record} {s z : TState Reg}
    (run : Issues (S.prog.env t) s rs z) (hr : rs[i]? = some r)
    (met : MeetR r ((S.prog.env t).meet μ n) o ins) (low : s.meets ≤ m) (lt : m < n) :
    ∃ j < i, ∃ r μ o ins, rs[j]? = some r ∧ MeetR r ((S.prog.env t).meet μ m) o ins := by
  induction rs generalizing i s with
  | nil => cases hr
  | cons q rs ih =>
    obtain ⟨s',step,tail⟩ := run
    obtain ⟨succ,point⟩ := next_meets step
    cases i with
    | zero =>
      cases hr
      obtain ⟨μ',_,eq⟩ := point _ _ _ met
      simp only [Slots.slot_eq,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
      omega
    | succ i =>
      by_cases le : s'.meets ≤ m
      · obtain ⟨j,hj,r',μ',o',ins',atJ,met'⟩ := ih (i:=i) tail hr le
        exact ⟨j+1,by omega,_,_,_,_,atJ,met'⟩
      split at succ
      · next got =>
        obtain ⟨l,v,y,hv⟩ := got
        obtain ⟨u,_,eq⟩ := point _ _ _ hv
        rw [show s.meets = m by omega] at eq
        exact ⟨0,by omega,q,u,v,y,rfl,eq ▸ hv⟩
      omega

theorem present (hr : (H.runs t)[i]? = some r) (cov : H.Covered t i)
    (met : MeetR r l o ins) : H.Present t i := by
  obtain ⟨k,j,atJ⟩ := met
  have got : ownAt H.runs t i k j = some (.meet l o ins) := by
    rw [ownAt,hr,Option.bind_some,atJ]
  obtain ⟨e,he⟩ := cov got
  exact ⟨e,_,_,he⟩

theorem ordinal
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) pos)
    (pe : H.Present t (pos i)) (hr : (H.runs t)[pos i]? = some r)
    (met : MeetR r ((S.prog.env t).meet μ m) o ins) :
    slot D t i = m := by
  induction i using Nat.strong_induction_on generalizing m μ r o ins with
  | ind i ih =>
    apply Nat.le_antisymm
    · by_contra! bad
      obtain ⟨j,lt,a,x,ha,hx,eq⟩ := slot_before bad
      obtain ⟨q,n,hq,sh,_⟩ := emb.prior pe (emb.mono lt) ha
      obtain ⟨v,y,hv⟩ := point_head sh.1 hx
      have done := present hq (pe.before (emb.mono lt)) hv
      have num := ih j lt done hq hv
      rw [Slots.slot_eq] at met hv
      have := Slots.order hq hv hr met (emb.mono lt)
      omega
    by_contra! bad
    obtain ⟨z,run⟩ := H.issued.1 t
    obtain ⟨j,lt,q,ν,v,y,hq,hv⟩ := prior_offer run hr met (Nat.zero_le _) bad
    have done := present hq (pe.before lt) hv
    rcases emb.observed hq done with quiet|⟨k,a,n,ha,rfl,sh⟩
    · exact (quiet.noMeet hv).elim
    have less := emb.mono.lt_iff_lt.mp lt
    have eq := ih k less done hq hv
    obtain ⟨x,hx⟩ := offered_point sh.1 hv
    have := slot_lt ha hx less
    omega

theorem position
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) pos)
    (ha : (actions D t)[i]? = some a) (hx : point a = some x)
    (pe : H.Present t n) (hr : (H.runs t)[n]? = some r)
    (sh : shape t a (slot D t i) r) : pos i = n := by
  obtain ⟨o,ins,met⟩ := point_head sh hx
  rcases emb.observed hr pe with quiet|⟨j,y,m,atJ,rfl,s⟩
  · exact (quiet.noMeet met).elim
  have eq := ordinal emb pe hr met
  obtain ⟨p,hp⟩ := offered_point s.1 met
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((slot_lt ha hx lt).ne eq.symm).elim
  · rfl
  exact ((slot_lt atJ hp gt).ne eq).elim

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.position
