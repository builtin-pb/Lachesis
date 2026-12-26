import Kernels.TopkMask.LaneCounter

/-! # A successful poll observed a preceding increment

A poll with no byte from an increment in this call reads zero. If
any byte comes from a mark, atomicity identifies the whole source.
Its mark must precede the leader's next mark by per-location order.
-/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N m : Nat} {a b r : H.E} (P : H.Group κ raw word A phase cta N)

include P

theorem outside (m r) (poll : H.Polls κ raw word m r) :
    ∀ w l, H.X.rf w l r → w ∉ A →
      (H.X.IsInit w ∨ H.X.AtomicWith w r ∨ ∀ b ∈ A, H.X.co w b) ∧
      ∀ i, (H.X.fp w)[i]? = some l → (H.X.wv w).part 8 i = some 0 := by
  obtain ⟨_,fp,t,ht,_,_,_,hr⟩ := poll
  intro w l hrf nw
  have loc : l ∈ word := fp ▸ (show l ∈ H.X.fp r from (H.ok.wf.rf_wf _ _ _ hrf).2.2.2)
  by_cases cur : Store H.X κ.val w l
  · obtain ⟨u,hu,_,_,hw⟩ := (P.reset w l cur loc nw).1
    refine ⟨.inr (.inl (H.gpu_strong hw hr (hu.trans ht.symm)).atomic),?_⟩
    intro i _
    have zero : H.X.wv w = .num 0 := by rw [wv,acc?,hw]; rfl
    simp [zero,Val.part,bits]
  have ready : ∀ j < t.1.val, Ready H.X j := by rw [ht]; exact P.ready
  obtain ⟨first,hz⟩ := H.state_source ready (by simp [thOf,hr])
    (P.loc _ loc) hrf (by rw [ht]; exact cur)
  refine ⟨?_,hz⟩
  rcases first with hi|before
  · exact .inl hi
  · rw [ht] at before
    exact .inr (.inr fun b hb => before b (P.store hb loc))

theorem atomic_poll (poll : H.Polls κ raw word m r) (ha : a ∈ A) :
    H.X.AtomicWith a r := by
  obtain ⟨_,_,t,ht,_,_,_,hr⟩ := poll
  obtain ⟨_,u,hu,_,_,_,_,hw⟩ := P.mark a ha
  exact (H.gpu_strong hw hr (hu.trans ht.symm)).atomic

theorem source (poll : H.Polls κ raw word m r) :
    H.X.rv r = .num 0 ∨ ∃ b ∈ A, H.X.ReadsFrom b r ∧ H.X.rv r = H.X.wv b := by
  obtain ⟨_,fp,_,_,_,_,_,hr⟩ := id poll
  exact P.counter.poll_source H.ok (by rw [Reads,acc?,hr]; rfl) fp P.bytes
    (fun _ => P.atomic_poll poll) (P.outside m r poll)

theorem precedes (poll : H.Polls κ raw word m r) (ha : a ∈ A) (hb : b ∈ A)
    (po : H.X.po r a) (src : H.X.ReadsFrom b r) : H.X.co b a := by
  let T := {x | x ∈ A ∨ x = r}
  have atomic : ∀ x y : T, H.X.AtomicWith x y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    rcases hx with hx|rfl <;> rcases hy with hy|rfl
    · exact P.atomic hx hy
    · exact P.atomic_poll poll hx
    · exact (P.atomic_poll poll hy).symm
    · exact (P.atomic_poll poll ha).symm.self
  have acyclic := H.ok.scPerLoc T atomic ⟨r,.inr rfl⟩
  by_cases eq : b = a
  · subst b
    exact (acyclic (.tail (b := ⟨a,.inl ha⟩) (.single (.inl po)) (.inr (.inl src.1)))).elim
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil word P.counter.ne
  refine (H.ok.wf.co_total b a (P.rmw hb).2.1 (P.rmw ha).2.1
    ⟨l,(P.store hb hl).2.1,(P.store ha hl).2.1⟩ eq).resolve_right ?_
  intro co
  exact acyclic (.tail (b := ⟨b,.inl hb⟩) (.tail (b := ⟨a,.inl ha⟩)
    (.single (.inl po)) (.inr (.inr (.inl co)))) (.inr (.inl src.1)))

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.precedes
