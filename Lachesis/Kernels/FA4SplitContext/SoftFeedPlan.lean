import Kernels.FA4SplitContext.SoftFeedCommit

/-! # The score and two probability words for one 128-row half

All three barriers advance once per key tile. The matrix warp commits
the scores. Each softmax lane releases the lower half. The other 128
arrivals release the correction lanes' output accumulators. Four
elected lanes release the upper half, one per warp. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n o d : Nat}
  {e q : H.E}

inductive Port
  | score
  | lower
  | upper

def Port.base : Port → Nat
  | .score => 96
  | .lower => 112
  | .upper => 128

def Port.seats : Port → Nat
  | .score => 1
  | .lower => 256
  | .upper => 4

def Port.fp (w : Port) (x u : Nat) := shared x (w.base+8*u) 8

def CorrPost (H : History c S p f a) (t : S.Thread) (u j : Nat) (e : H.E) :=
  ∃ i v, Link.sequence H t 0 (Port.lower.fp t.2.1.val u) i=j ∧
    Link.Stage H t i 0 (Port.lower.fp t.2.1.val u) (Link.update v) e

def Received (H : History c S p f a) (x u : Nat) (w : Port) (j : Nat) (q : H.E) :=
  ∃ t : S.Thread, ∃ i v, MatrixLane x t ∧ Link.sequence H t 1 (w.fp x u) i=j ∧
    Link.Stage H t i 1 (w.fp x u) (Link.listen (j+1) v) q

inductive Offer (H : History c S p f a) (x u j d : Nat) (e : H.E) : Port → Prop
  | commit (seat : d=0) (sent : Commit H x u j e) : Offer H x u j d e .score
  | low {t : S.Thread} (lane : Link.Lane x u t) (seat : d=t.2.2.val%128)
      (sent : Post H t 112 j e) : Offer H x u j d e .lower
  | corrected {t : S.Thread} (lane : Link.Lane x 2 t) (seat : d=128+t.2.2.val%128)
      (sent : CorrPost H t u j e) : Offer H x u j d e .lower
  | high {t : S.Thread} (lane : Link.Lane x u t) (seat : d=t.2.2.val/32%4)
      (won : lead f t=(S.prog.env t).lane) (sent : Post H t 128 j e) :
      Offer H x u j d e .upper

inductive Take (H : History c S p f a) (x u n : Nat) (q : H.E) : Port → Prop
  | soft {t : S.Thread} {j} (lane : Link.Lane x u t) (next : n=j+1)
      (heard : Heard H t j q) : Take H x u n q .score
  | matrix {w j} (port : w ≠ Port.score) (next : n=j+1)
      (got : Received H x u w j q) : Take H x u n q w

def plan (H : History c S p f a) (x u : Nat) : Plan Port H.E where
  mode w _ := .ring (List.replicate w.seats 0) []
  arr w j d e := Offer H x u j d e w
  wait w n q := Take H x u n q w

theorem Port.slots (w : Port) (H : History c S p f a) (x u n : Nat) :
    ((plan H x u).mode w n).slots = w.seats := by simp [plan,Mode.slots]

theorem Offer.bounds {w} (a : Offer H x u j d e w) : d < w.seats := by
  cases a <;> simp only [Port.seats] <;> omega

private theorem distinct {s : S.Thread} (hu : u<2)
    (h : Link.Lane x u t) (p : Post H t 112 j e)
    (h' : Link.Lane x 2 s) (p' : CorrPost H s u m e) : False := by
  obtain ⟨_,_,_,A⟩ := p
  obtain ⟨_,_,_,B⟩ := p'
  have same : t=s := by
    have a : H.X.thOf e=some t := by rw [thOf,A.event]
    have b : H.X.thOf e=some s := by rw [thOf,B.event]
    exact Option.some.inj (a.symm.trans b)
  subst s
  exact hu.ne (h.group.symm.trans h'.group)

theorem Offer.seat {w b} (hu : u<2) (a : Offer H x u j d e w) (a' : Offer H x u m b e w) :
    j=m ∧ d=b := by
  cases a with
  | commit s a =>
    cases a' with
    | commit r a' => exact ⟨a.same a',s.trans r.symm⟩
  | low h s a =>
    cases a' with
    | corrected h' _ a' => exact (distinct hu h a h' a').elim
    | low _ s' a' =>
      obtain ⟨_,_,rfl,A⟩ := a
      obtain ⟨_,_,rfl,B⟩ := a'
      cases A.event.symm.trans B.event
      exact ⟨rfl,s.trans s'.symm⟩
  | corrected h s a =>
    cases a' with
    | low h' _ a' => exact (distinct hu h' a' h a).elim
    | corrected _ s' a' =>
      obtain ⟨_,_,rfl,A⟩ := a
      obtain ⟨_,_,rfl,B⟩ := a'
      cases A.event.symm.trans B.event
      exact ⟨rfl,s.trans s'.symm⟩
  | high _ s _ a =>
    cases a' with
    | high _ s' _ a' =>
      obtain ⟨_,_,rfl,A⟩ := a
      obtain ⟨_,_,rfl,B⟩ := a'
      cases A.event.symm.trans B.event
      exact ⟨rfl,s.trans s'.symm⟩

theorem Offer.unique {w} (a : Offer H x u j d e w) (a' : Offer H x u j d q w) : e=q := by
  cases a with
  | commit _ a =>
    cases a' with
    | commit _ b => exact a.unique b
  | @low t h s a =>
    cases a' with
    | corrected _ s' _ => omega
    | @low t' h' s' a' =>
      have h1 := h.group
      have h2 := h'.group
      obtain rfl := Combine.same_thread (t:=t) (u:=t') (h.launch.trans h'.launch.symm)
        (h.cta.trans h'.cta.symm) (by omega)
      exact a.unique a'
  | @corrected t h s a =>
    cases a' with
    | low _ s' _ => omega
    | @corrected t' h' s' a' =>
      have h1 := h.group
      have h2 := h'.group
      obtain rfl := Combine.same_thread (t:=t) (u:=t') (h.launch.trans h'.launch.symm)
        (h.cta.trans h'.cta.symm) (by omega)
      obtain ⟨_,_,a1,A⟩ := a
      obtain ⟨_,_,a2,B⟩ := a'
      exact A.unique B (Link.indexed_update _) (Link.indexed_update _) (a1.trans a2.symm)
  | @high t h s won a =>
    cases a' with
    | @high t' h' s' won' a' =>
      have h1 := h.group
      have h2 := h'.group
      have same : lead f t=lead f t' := by
        rw [lead,lead,h.cta,h'.cta,show t.2.2.val/32=t'.2.2.val/32 by omega]
      have lane_ := congrArg Fin.val (won.symm.trans (same.trans won'))
      rw [Tile.lane,Tile.lane] at lane_
      obtain rfl := Combine.same_thread (t:=t) (u:=t') (h.launch.trans h'.launch.symm)
        (h.cta.trans h'.cta.symm) (by omega)
      exact a.unique a'

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Offer.unique
