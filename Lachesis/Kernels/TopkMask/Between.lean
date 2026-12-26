import Kernels.TopkMask.SharedClock
import Kernels.TopkMask.RangeTouch

/-! # All possible intervening writes to a shared word

A competing write and the read touch the same aligned word of
the same block. Compare their actual barrier ordinals before choosing
a decomposition. Only a write in this row can fall within the interval.
The masking tail can touch 1024 only after the last digit has finished. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i j u o n : Nat} {e f : H.E} {op : Op Empty .thread}
  {A : Crew T κ c i}

theorem start_eq (A : Crew T κ c i) (hj : j < 1024) (q : Nat) :
    Sites.start S.launches[(A.thread j).1].ℓ ((A.thread j).2.1.val/3) q =
      Sites.start S.launches[κ].ℓ (c/3) q := by
  rw [A.cta j hj]
  exact congrArg (fun a : Fin S.launches.length => Sites.start S.launches[a].ℓ (c/3) q) (A.launch j hj)

theorem duration (A : Crew T κ c i) :
    Sites.start S.launches[κ].ℓ (c/3) (i+1) = Sites.start S.launches[κ].ℓ (c/3) i + 106 := by
  have ht : 0 < 1024 := by decide
  have lim := A.limit 0 ht
  have same := A.launch 0 ht
  have lim' : ((T (A.thread 0)).seq.atRow i).limit =
      .num (k S.launches[(A.thread 0).1].ℓ (assigned (A.thread 0) i)) := by
    rw [lim,assigned,A.cta 0 ht]
    exact congrArg (fun a : Fin S.launches.length =>
      Val.num (k S.launches[a].ℓ (row S.launches[a].ℓ (c/3) i))) same.symm
  rw [←A.start_eq ht (i+1),←A.start_eq ht i,Sites.start_next,(A.body 0).width lim']
  rfl

theorem overlapping {t : S.Thread} {a k : Nat}
    (he : H.X.ev e = .own t (t,a) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (ho : o%4 = 0) (hi : ¬H.X.IsInit f) (hw : H.X.Writes f) (over : H.X.Overlap f e) :
    ∃ (v : S.Thread) (b l : Nat) (w : Op Empty .thread), v.1 = t.1 ∧ v.2.1.val = t.2.1.val ∧ Op.writes w ∧
      H.X.ev f = .own v (v,b) l (.acc ⟨Lane.sharedWord v o,w⟩) := by
  obtain ⟨z,hf,hl⟩ := over
  rw [In,History.shared_fp he] at hl
  have hs : H.X.space z = .shared := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact H.shared_space ..
  obtain ⟨v,b,l,w,hflag|⟨p,h,hp⟩⟩ := H.shared_access hi (.inr hw) hf hs
  · rw [In,History.flag_fp hflag] at hf
    exact (Lane.flag_disjoint hf hl).elim
  rw [In,History.shared_fp h] at hf
  obtain ⟨hk,hc,rfl⟩ := Lane.shared_overlap ho hp hl hf
  refine ⟨v,b,l,w,hk.symm,hc.symm,?_,h⟩
  rw [Writes,acc?,h] at hw
  cases w <;> exact hw

theorem between (A : Crew T κ c i) (clean : ¬H.X.Failed) : A.Between := by
  intro j u start stop o n E R target hj hu ho align lt left right F hw over hi _ _
  obtain ⟨b,l,hr,nr,tr⟩ := right.location clean hu
  obtain ⟨a,k,he,_,te⟩ := left.location clean hj
  obtain ⟨v,q,m,w,hk,hc,write,hf⟩ := overlapping hr align hi hw over
  have hk' := hk.trans (A.launch u hu)
  have hc' := hc.trans (A.cta u hu)
  obtain ⟨v,hv,rfl⟩ : ∃ p < 1024, v = A.thread p := ⟨_,H.tid v,(A.member v hk' hc').symm⟩
  obtain ⟨p,⟨r⟩,uses⟩ := (T (A.thread v)).shared_before hf ho
  obtain ⟨q',m',hv',no,lo,up⟩ := Row.Uses.location (r := r) (uses r) clean
  rw [hf] at hv'
  cases hv'
  rw [A.start_eq hv] at lo up
  by_cases before : H.barIndex (A.thread v) q < H.barIndex (A.thread j) a
  · exact .inl (History.shared_order hf he (hk'.trans (A.launch _ hj).symm)
      (hc'.trans (A.cta _ hj).symm) before no)
  by_cases after : H.barIndex (A.thread u) b < H.barIndex (A.thread v) q
  · exact .inr (.inl (History.shared_order hr hf hk.symm hc.symm after nr))
  have stopmax := right.last
  have eq : p = i := by
    rcases Nat.lt_trichotomy p i with h|h|h
    · have : Sites.start S.launches[κ].ℓ (c/3) (p+1) ≤ Sites.start S.launches[κ].ℓ (c/3) i :=
        (Sites.start_strict _ _).monotone h
      omega
    · exact h
    · have h' := (Sites.start_strict S.launches[κ].ℓ (c/3)).monotone (show i+1 ≤ p from h)
      rw [A.duration] at h'
      omega
  subst p
  rcases point_or_tail (A := A) (uses (A.body v)) clean ho hv with ⟨d,point⟩|⟨eq,q',_,hf',_,case'⟩
  · obtain ⟨_,_,hp,_,tv⟩ := point.location clean hv
    rw [hf] at hp
    cases hp
    exact .inr (.inr ⟨v,hv,d,by omega,by omega,w,write,point⟩)
  · rw [hf] at hf'
    cases hf'
    rcases case' with ⟨h,_⟩|⟨h,_⟩ <;> omega

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.between
