import Kernels.TopkMask.RadixGlobalCount
import Kernels.TopkMask.RadixLocalExact
import Kernels.TopkMask.RadixChoice
import Kernels.TopkMask.RadixFinish

/-! # The pivot actually consumed in each block

Prefix agreement across the three independent copies of the suffix
scan is an induction on the four digits. The induction closes the
hypothesis of the local-count theorem at each successive digit.
The launch and row determine the turn and the group uniquely. -/

namespace Lachesis.TopkMask.Radix.Team
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {g i d u a n p m : Nat} {A : Team T κ g i}

theorem counts (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (between : (A a).Between)
    (hd : d < 4) (hu : u < 256) (ha : a < 3)
    (pref : Prefix (vocab S.launches[κ].ℓ) (logit S.launches[κ].ℓ (row S.launches[κ].ℓ g i)) n d p m) (start : (A a).pair d 0 = p) :
    loaded ((A a).cells d u).exchange.bin 0 = blockCount S.launches[κ].ℓ (logit S.launches[κ].ℓ (row S.launches[κ].ℓ g i)) d p u a := by
  have group : (3*g+a%3)/3 = g := by omega
  have piece : (3*g+a%3)%3 = a := by omega
  have result := Crew.local_exact exec whole clean between hd hu
    (p := p) (m := m) (n := n) (by rw [group]; exact pref) start
  rw [group,piece] at result
  exact result

private theorem bounds (A : Team T κ g i) :
    g < groups S.launches[κ].ℓ ∧ row S.launches[κ].ℓ g i < rows S.launches[κ].ℓ := by
  let t := (A 0).thread 0
  have hk : t.1 = κ := (A 0).launch 0 (by decide)
  have gc : t.2.1.val / 3 = g := by
    rw [show t.2.1.val = 3*g+0%3 from (A 0).cta 0 (by decide)]
    omega
  have first : t.2.1.val / 3 < groups S.launches[t.1].ℓ := by have := H.cta t; omega
  have valid : row S.launches[t.1].ℓ (t.2.1.val/3) i < rows S.launches[t.1].ℓ :=
    (T t).seq.valid_at ((A 0).body 0).live
  rw [gc] at first valid
  exact Eq.mp (congrArg (fun κ : Fin S.launches.length =>
    g < groups S.launches[κ].ℓ ∧ row S.launches[κ].ℓ g i < rows S.launches[κ].ℓ) hk) ⟨first,valid⟩

theorem selected (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (A : Team T κ g i) (between : ∀ b < 3, (A b).Between)
    (ordered : ∀ d < 4, ∀ a < 3, ∀ u < 256, A.Ordered a d u) :
    ∃ p, Kth (vocab S.launches[κ].ℓ) (logit S.launches[κ].ℓ (row S.launches[κ].ℓ g i)) (k S.launches[κ].ℓ (row S.launches[κ].ℓ g i)) p ∧
      ∀ a < 3, unkey ((A a).pair 4 0) = p := by
  obtain ⟨_,call⟩ := H.call κ
  have initial (a) (_ : a < 3) := (A a).initial
  have start (a) (ha : a < 3) : (A a).pair 0 0 = 0 ∧
      (A a).pair 0 1 = k S.launches[κ].ℓ (row S.launches[κ].ℓ g i) := by
    have h := initial a ha
    rw [show (3*g+a%3)/3 = g by omega] at h
    exact h
  have ready (a d) (hd : d < 4) := (A a).ready exec whole hd
  obtain ⟨_,v,kth,equal⟩ := threshold (row := (logit S.launches[κ].ℓ (row S.launches[κ].ℓ g i))) H.ok call
    (fun j _ => logit_lt _ _ j) (call.limits _ A.bounds.2)
    (fun d a => (A a).pair d 0) (fun d a => (A a).pair d 1)
    (fun a _ => (A a).pair 4 0) (fun d a => (A a).sums d) start
    (fun d hd _ _ pref agreed a ha u hu =>
      global_count (fun b _ => (ready b d hd).mono (by decide)) hd hu pref
        (fun b hb => counts exec whole clean (between b hb) hd hu hb pref (agreed b hb).1)
        (ordered d hd a ha u hu) ((ready a d hd).mono (by decide)))
    (fun d hd a ha =>
      Crew.scanning clean (Crew.Between.writers (between a ha) d) ((ready a d hd).mono (by decide)))
    (fun d hd a ha => Crew.election clean (between a ha) (ready a d hd))
    (fun a ha _ hj => (Crew.pivot exec whole clean (between a ha) hj).1)
  refine ⟨v,kth,fun a ha => ?_⟩
  exact (invert_key ((A a).pair_bound 4 0)).symm.trans (equal a ha 0 (by decide))

theorem pivot (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (A : Team T κ g i) (between : ∀ b < 3, (A b).Between)
    (ordered : ∀ d < 4, ∀ a < 3, ∀ u < 256, A.Ordered a d u) :
    let l := S.launches[κ].ℓ
    let r := row l g i
    ∃ p, Kth (vocab l) (logit l r) (k l r) p ∧
      ∀ t : S.Thread, t.1 = κ → ∀ i' < (T t).seq.count, assigned t i' = r →
        ((T t).seq.atRow i').Pivot t r p := by
  obtain ⟨v,kth,result⟩ := selected exec whole clean A between ordered
  refine ⟨v,kth,?_⟩
  intro t ht i' _ eq
  have group : t.2.1.val/3 < groups S.launches[κ].ℓ := by
    have h : t.2.1.val/3 < groups S.launches[t.1].ℓ := by have := H.cta t; omega
    exact Eq.mp (congrArg (fun κ : Fin S.launches.length =>
      t.2.1.val/3 < groups S.launches[κ].ℓ) ht) h
  have correct := congrArg (fun κ : Fin S.launches.length =>
    row S.launches[κ].ℓ (t.2.1.val/3) i') ht
  obtain ⟨rfl,hg⟩ := row_inj group A.bounds.1 (correct.symm.trans eq)
  have ha := Nat.mod_lt t.2.1.val (by decide : 0 < 3)
  have member := (A (t.2.1.val%3)).member t ht (by omega)
  have h := (Crew.pivot exec whole clean (between _ ha) (H.tid t)).2
  rw [member,result _ ha,eq] at h
  exact h

end Lachesis.TopkMask.Radix.Team
#print axioms Lachesis.TopkMask.Radix.Team.pivot
