import Kernels.AllReduce.CountOther
import Kernels.AllReduce.CountNorm
import Kernels.AllReduce.CountLoads
import Kernels.AllReduce.Ring.Thread

/-! # Reading the control words without assuming correct turn values

For the first pass inspect only the writes of each walk. The control theorem then determines every completed load that can feed a poll, so the second pass checks all the reads too. -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}
    {t : S.Thread} {i g : Nat} {all : Bool}

private theorem PushPlans.apart (K : PushPlans P) (ht : t.1.val % 16 < 8) (hi : i < (P t).cut)
    (skip : ¬wordSite (S:=S) C t g i)
    (correct : all = true → pushRead (S:=S) C t + 1 < i →
      (K t ht).w.first.get 0 = (C.turn+t.1.val/16)%3 ∧ (K t ht).w.first.get 2 = C.size) :
    apartWords t.1.val all ((P t).recd i) := by
  rw [wordSite,ite_eq_left ht] at skip
  obtain ⟨hb,htid⟩ := H.push_dims t ht
  obtain ⟨hx,hu⟩ := push_lane hb htid
  apply (K t ht).apart (H.contract.call t.1) (by omega) (hx.trans_le (H.contract.bounds t.1).2) hu hi (not_or.mp skip)
  intro yes afterMid
  apply correct yes
  have early := (K t ht).early
  have later := (K t ht).through
  unfold Push.triggerAt Push.afterSend at later
  change pushRead (S:=S) C t + 24 ≤ (K t ht).z at early
  split at later <;> omega

private theorem NormPlans.apart (N : NormPlans P) (ht : 8 ≤ t.1.val % 16)
    (skip : ¬wordSite (S:=S) C t (Norm.gridAt t.2.2.val (N t ht).saveAt) i)
    (correct : all = true → entry t.1.val+20 < i →
      (N t ht).first.get 0 = (C.turn+t.1.val/16)%3 ∧ (N t ht).first.get 2 = C.size) :
    apartWords t.1.val all ((P t).recd i) := by
  rw [wordSite,ite_eq_right (Nat.not_lt.mpr ht)] at skip
  exact (NormPlans.checked N ht (Nat.lt_of_not_ge fun h => skip (.inr (.inr h))) correct).2
    ⟨fun h => skip (.inl h),fun z h => skip (.inr (.inl ⟨z,h⟩))⟩

/-- The dependency within one block supplied by the first barrier. -/
abbrev BlockOrdered (H : History S C) :=
  ∀ {t u : S.Thread} {x y a k e}, 8 ≤ t.1.val % 16 → t.1.val = u.1.val →
    t.2.1.val = u.2.1.val → u.2.2.val = 0 →
    H.X.ev x = .own t (t,entry t.1.val+20) k e →
    H.X.ev y = .own u (u,entry u.1.val+52) 0 (.issue .elem) →
    H.X.issueOf a = some y → H.X.BasePath x a

namespace Control

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned)
    (K : PushPlans P) (N : NormPlans P) (ordered : H.BlockOrdered)

def of_plans : H.Control where
  path := P
  aligned := aligned
  released := released_of_push P aligned K
  first t := if h : t.1.val % 16 < 8 then (K t h).w.first else (N t (Nat.le_of_not_gt h)).first
  lengths t := if h : t.1.val % 16 < 8 then (K t h).w.lengths else (N t (Nat.le_of_not_gt h)).first
  grid t := if h : 8 ≤ t.1.val % 16 then Norm.gridAt t.2.2.val (N t h).saveAt else 0
  reply t := if h : 8 ≤ t.1.val % 16 then (N t h).reply else (K t (Nat.lt_of_not_ge h)).w.first.told
  push := by
    intro t ht
    rw [dite_eq_left ht,dite_eq_left ht]
    exact ⟨(K t ht).grid,(K t ht).controls⟩
  norm := by
    intro t ht
    rw [dite_eq_left ht,dite_eq_left ht,dite_eq_right (Nat.not_lt.mpr ht)]
    refine ⟨(N t ht).control,?_,?_,12,(N t ht).back⟩
    · intro z
      obtain ⟨lt,eq⟩ := (N t ht).increment z
      exact ⟨lt,_,eq⟩
    · intro i hi
      exact (NormPlans.checked (all:=false) N ht hi (by simp)).1
  ordered := @ordered
  other := by
    intro t i hi skip
    rcases Nat.lt_or_ge (t.1.val%16) 8 with ht|ht
    · exact PushPlans.apart K ht hi skip (by simp)
    · rw [dite_eq_left ht] at skip
      exact NormPlans.apart N ht skip (by simp)

@[simp] theorem of_plans_push_first (ht : t.1.val % 16 < 8) :
    (of_plans P aligned K N ordered).first t = (K t ht).w.first := by
  simp only [of_plans,dite_eq_left ht]

@[simp] theorem of_plans_lengths (ht : t.1.val % 16 < 8) :
    (of_plans P aligned K N ordered).lengths t = (K t ht).w.lengths := by
  simp only [of_plans,dite_eq_left ht]

@[simp] theorem of_plans_norm_first (ht : 8 ≤ t.1.val % 16) :
    (of_plans P aligned K N ordered).first t = (N t ht).first := by
  simp only [of_plans,dite_eq_right (Nat.not_lt.mpr ht)]

@[simp] theorem of_plans_grid (ht : 8 ≤ t.1.val % 16) :
    (of_plans P aligned K N ordered).grid t = Norm.gridAt t.2.2.val (N t ht).saveAt := by
  simp only [of_plans,dite_eq_left ht]

@[simp] theorem of_plans_reply (ht : 8 ≤ t.1.val % 16) :
    (of_plans P aligned K N ordered).reply t = (N t ht).reply := by
  simp only [of_plans,dite_eq_left ht]

theorem turn_size (H : History S C) {j : Nat} {v : VectorRead}
    (hj : j < C.rows.length) (read : ∀ i < 4, v.get i = (words (C.prior j)).getD i 0 % 2^32) :
    v.get 0 = (C.turn+j)%3 ∧ v.get 2 = C.size := by
  rw [read 0 (by decide),read 2 (by decide)]
  change (C.prior j).turn % 2^32 = _ ∧ (C.prior j).size % 2^32 = _
  rw [C.prior_turn H.contract.turns.1 hj.le,C.prior_size,Nat.mod_eq_of_lt H.contract.room.2.2]
  omega

theorem of_plans_located : (of_plans P aligned K N ordered).located := by
  intro t i hi skip live
  obtain ⟨y,k,e,ev⟩ := live
  have hj := (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1
  rcases Nat.lt_or_ge (t.1.val%16) 8 with ht|ht
  · apply PushPlans.apart K ht hi skip
    intro _ lt
    have val := ((of_plans P aligned K N ordered).push_values ht ev lt).1
    rw [of_plans_push_first P aligned K N ordered ht] at val
    exact turn_size H hj val
  · rw [of_plans_grid P aligned K N ordered ht] at skip
    apply NormPlans.apart N ht skip
    intro _ lt
    have val := (of_plans P aligned K N ordered).norm_values ht ev lt
    rw [of_plans_norm_first P aligned K N ordered ht] at val
    exact turn_size H hj val

end Control
end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.Control.of_plans_located
