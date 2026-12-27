import Kernels.SparseAttention.Routing
import Kernels.SparseAttention.Retain
import Kernels.SparseAttention.ShieldMeet
import Kernels.SparseAttention.ShieldLetters

/-! # The suffix after the CTA meets

The prefix may stop before the last wait of a record. At each point
before that record we can recover the two routing results using only
what has been performed. -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j m : Nat} {r : Rec} {rs : List Rec}

theorem later (lo : 126 ≤ (H.st t i).pc) (le : i ≤ j) (len : j ≤ (H.runs t).length) :
    126 ≤ (H.st t j).pc := by
  induction j, le using Nat.le_induction with
  | base => exact lo
  | succ j _ ih =>
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    exact Shield.later H.setup ((H.st_tape t).next hr) (ih (by omega))

/-- The meeting count at the CTA barrier depends on the warp.
Only the warps with no setup duty need their count for routing. -/
theorem handoff {arg : Nat} {ins : Offers} (hr : (H.runs t)[i]? = some r)
    (hx : MeetR r (.meet t.1 (wp t) full m) ⟨125,arg⟩ ins)
    (hm : 2 ≤ m) (here : H.Past t i) (safe : r.fails = false) :
    At (fun _ => True) (H.st t (i+1)) 126 (m+1) (common t) ∧ (3 ≤ wp t → m+1 = 3) := by
  have pc : (H.st t i).pc = 125 := (offer_site hr hx).symm
  have len := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_,he⟩ := H.count hr hx
  have count := (Loc.meet.inj he).2.2.2.symm
  have le : 8 ≤ i := by
    by_contra! lt
    have := (H.common_at t).earlier lt hr here hx
    omega
  have prior (j : Nat) (_ : 8 ≤ j) (lt : j < i) : (H.st t j).pc < 126 := by
    by_contra! lo
    have := later lo lt.le len.le
    omega
  have known := (retain le prior here len.le).2
  obtain ⟨_,_,next,-⟩ := start_meeting hr (m := m) ⟨pc,count,known,trivial⟩
  refine ⟨next safe,fun large => ?_⟩
  have start := H.simple large
  have low : 14 ≤ i := by
    by_contra! lt
    have := start.earlier lt hr here hx
    omega
  have h14 := List.getElem?_eq_getElem (l := H.runs t) (i := 14) (by omega)
  have hs := start.state (by omega) (here.mono low)
  by_cases eq : i = 14
  · subst i; have := hs.mt; omega
  have h15 := (H.start_simple large).state (by omega) (here.mono (by omega))
  have := later h15.pc.ge (show 15 ≤ i by omega) len.le
  omega

theorem route_of (hs : At (fun _ => True) (H.st t i) 126 m (common t))
    (count : 3 ≤ wp t → m = 3)
    (run : Issues (env k d t) (H.st t i) rs (H.st t j))
    (hr : (H.runs t)[j]? = some r) (here : H.Here t j) :
    Shield.Out (env k d t) t (H.st t j) r (H.st t (j+1)) := by
  obtain ⟨gather,product⟩ := Shield.meetings H.setup hs run
  refine ⟨⟨(H.st_tape t).next hr,fun hp => ?_⟩,fun hp => ?_⟩
  · obtain ⟨hc,lo,hi,h6⟩ := gather hp
    have h : At (fun _ => True) (H.st t j) 2152 3 [(6,wp t)] := by
      refine ⟨hp,hc.trans (count (by omega)),?_,trivial⟩
      intro x y hy
      simp [List.lookup_cons] at hy
      split at hy <;> simp_all
    exact (shuffle_done (H.gatherOffers lo hi) hr here h rfl rfl rfl).kn rfl
  · obtain ⟨hc,hw,h6⟩ := product hp
    have h : At (fun _ => True) (H.st t j) 2430 3 [(2696,full)] := by
      refine ⟨hp,hc.trans (count (by omega)),?_,trivial⟩
      intro x y hy
      simp [List.lookup_cons] at hy
      split at hy <;> simp_all
    exact (elected_done (H.productOffers hw) hr here h rfl rfl rfl).kn rfl

theorem tape_run (H : History k d) {R : State → Rec → State → Prop}
    (slice : ∀ j r, rs[j]? = some r → (H.runs t)[i+j]? = some r)
    (step : ∀ j r, j < rs.length → (H.runs t)[i+j]? = some r →
      R (H.st t (i+j)) r (H.st t (i+j+1))) :
    RunBy R (H.st t i) rs (H.st t (i+rs.length)) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    have hr := step 0 r (by simp) (slice 0 r rfl)
    rw [List.length_cons,show i+(rs.length+1) = (i+1)+rs.length by omega]
    refine ⟨_,hr,ih (i := i+1) ?_ ?_⟩
    · intro j z hz
      rw [show i+1+j = i+(j+1) by omega]
      exact slice (j+1) z hz
    · intro j z hj
      rw [show i+1+j = i+(j+1) by omega]
      exact step (j+1) z (by simpa)

theorem body (hs : At (fun _ => True) (H.st t i) 126 m (common t))
    (count : 3 ≤ wp t → m = 3)
    (slice : ∀ j r, rs[j]? = some r → (H.runs t)[i+j]? = some r)
    (past : H.Past t (i+rs.length)) :
    RunBy (Shield.Out (env k d t) t) (H.st t i) rs (H.st t (i+rs.length)) := by
  refine H.tape_run slice ?_
  intro j r hj hr
  refine route_of (rs := rs.take j) hs count ?_ hr (past _ (by omega))
  conv_rhs => rw [← List.length_take_of_le hj.le]
  refine H.tape_run ?_ (fun _ _ _ hr => (H.st_tape t).next hr)
  intro l a ha
  apply slice
  rw [List.getElem?_take] at ha
  split at ha
  · exact ha
  · contradiction

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.body
