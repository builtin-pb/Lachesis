import Tests.PairRoom.Records

/-!
# Fitness of the test

Each thread has a warp to itself. There are no cancellation requests,
CTA barriers or polling loops. The paired operation uses the ordinary
address map of the decoded test, with a hand-over byte outside it.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front Exist

private theorem warp (t u : Fin 4) : Exist.Warp test.core t u ↔ t.val/2 = u.val/2 ∧ t.val%2 = u.val%2 :=
  (show ∀ t u : Fin 4, Exist.Warp test.core t u ↔ t.val/2 = u.val/2 ∧ t.val%2 = u.val%2 by
    unfold Exist.Warp; cases test <;> native_decide) t u

private theorem bar (t : Fin 4) (b : BarId) : (test.core.env t).bar b = .bar (t.val/2) b :=
  (show ∀ t : Fin 4, ∀ b, (test.core.env t).bar b = Loc.bar (t.val/2) b by cases test <;> native_decide) t b

private theorem alloc_word {l} (h : Allocator test.core l) : l = word := by
  obtain ⟨t,h⟩ := h
  exact (Option.some.inj ((layout test t).2.2.2.1.symm.trans h)).symm

private theorem round_word {l} (h : Round test.core l) : ∃ n, l = .cround 0 n := by
  obtain ⟨t,n,rfl⟩ := h
  exact ⟨n,by rw [(layout test t).2.2.1]⟩

private theorem launch (test : Sample) : test.core.Launch := by
  intro t
  revert t
  cases test <;> native_decide

private theorem alone (test : Sample) : ∀ t, (test.core.env t).multi = [] := by
  simp only [← List.isEmpty_iff]; cases test <;> native_decide

theorem fit (test : Sample) : Fit test.core := by
  refine {
    fails := .inr (no_cancellation test)
    places := by cases test <;> native_decide
    launch := launch test
    meets := ?_
    fresh := ?_
    shared := ?_
    barriers := ?_
    counts := ?_
    words := ⟨?_,?_,?_⟩
    locate := fun _ _ _ _ h => (mapped_loc h).1
    widths := ?_
    nodup := ?_
    polls := ?_
    syncs := fun _ _ _ _ _ mem => by obtain ⟨l,h,_⟩ := checked mem; cases l <;> cases h
    aligned := ?_
    allocators := ?_
    cells := fun t _ _ _ _ _ _ h => room_cells test h t
    pairs := ?_
    multi := fun t _ hf => by rw [alone] at hf; cases hf
    reduces := fun t h => absurd (alone test t) h
    maps := fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ line => (by obtain ⟨l,h,_⟩ := checked (List.mem_of_getElem? line); cases l <;> cases h),
      fun _ _ hv _ hu => by rw [(clean_record hv).1] at hu; cases hu⟩ }
  · intro t u _ _ n m
    rw [(layout test t).2.1,(layout test u).2.1,Loc.meet.injEq,warp]
    tauto
  · intro t _ n; rw [(layout test t).2.1]; rfl
  · intro t u h
    rw [warp] at h
    have eq : t = u := by omega
    subst u; exact ⟨rfl,rfl,rfl,rfl⟩
  · intro t b
    rw [bar]
    refine ⟨rfl,?_⟩
    have sz : ∀ t : Fin 4, (test.core.env t).ctaSize = 64 := by cases test <;> native_decide
    rw [sz]
    exact fun u _ _ => (sz u).symm
  · intro t u j g b x w _ line
    obtain ⟨l,h,_⟩ := checked (List.mem_of_getElem? line)
    cases l <;> cases h
  · intro t _ n; rw [(layout test t).2.1]
    exact ⟨rfl,fun h => by obtain ⟨_,he⟩ := round_word h; cases he⟩
  · intro t b; rw [bar]
    exact ⟨rfl,fun h => by obtain ⟨_,he⟩ := round_word h; cases he⟩
  · intro l h
    rcases h.imp alloc_word round_word with rfl | ⟨_,rfl⟩ <;> rfl
  · intro t s r z hv
    obtain ⟨hu,ha⟩ := clean_record hv
    exact ⟨fun _ h _ => (ha _ h).2,by simp [hu]⟩
  · intro t s r z hv
    obtain ⟨hu,ha⟩ := clean_record hv
    exact ⟨fun _ h _ => (ha _ h).1,by simp [hu]⟩
  · intro t g i h
    obtain ⟨l,eq,_⟩ := checked h
    cases eq; cases l <;> trivial
  · intro t _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨l,eq,_⟩ := checked h
    cases l <;> cases eq
  · intro l h
    obtain rfl := alloc_word h
    exact ⟨⟨_,rfl⟩,fun h => by obtain ⟨_,he⟩ := round_word h; cases he⟩
  · intro t p hp
    rw [(layout test t).2.2.2.2] at hp
    cases hp
    exact ⟨rfl,fun _ _ _ h => (mapped_loc h).2 _ rfl⟩

theorem protected_words (test : Sample) : Protection test.core := by
  intro p _ t i r hr
  obtain ⟨_,_,hv⟩ := Realizable.run_valid (p.run t) (List.mem_of_getElem? hr)
  simp [(clean_record hv).1]

#print axioms fit

end Lachesis.PairRoom.Sample
