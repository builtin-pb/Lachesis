import Kernels.DeepSeekRouter.Cluster.PadFacts

/-! # Partition of the tile writes by the relative tile number -/

namespace Lachesis.Router.Cluster
open Front

namespace Covers

variable {k : KLaunch} {start count j : Nat} {owns : Nat → Prop} {zs : Stores}

theorem empty (none : ∀ j, ¬owns j) : Covers k start count owns [] := by
  refine ⟨by simp,?_,?_,?_⟩ <;> intro j h <;> exact (none j h).elim

theorem one {a b : Nat}
    (pads : Pads j (tileStop k start count j) (tileHi k start j) zs) :
    Covers k start count (· = j) ((a,.batch j)::(b,.limit j)::zs) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|hv
    · exact rfl
    · exact rfl
    obtain ⟨x,n,eq,sz,hx,hn⟩ := pads.bounds hv
    rw [eq]
    exact ⟨rfl,sz,hx,hn⟩
  · rintro _ rfl
    refine ⟨a,by simp,?_⟩
    intro i h
    simp only [List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_true,and_false,false_or] at h
    rcases h with h|h
    · exact h
    obtain ⟨_,_,eq,_⟩ := pads.bounds h
    cases eq
  · rintro _ rfl
    refine ⟨b,by simp,?_⟩
    intro i h
    simp only [List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_true,and_false,false_or] at h
    rcases h with h|h
    · exact h
    obtain ⟨_,_,eq,_⟩ := pads.bounds h
    cases eq
  · rintro _ rfl q l h
    simpa using pads.covers l h

theorem append {left right : Nat → Prop} {ws : Stores}
    (a : Covers k start count left zs) (b : Covers k start count right ws)
    (disjoint : ∀ j, left j → ¬right j) (range : ∀ j, owns j ↔ left j ∨ right j) :
    Covers k start count owns (zs ++ ws) := by
  have unique {α : Type} {l r : Prop} (d : l → ¬r) (or : l ∨ r)
      (p q : α → Prop) (hl : l → ∃! i, p i) (hr : r → ∃! i, q i)
      (lp : ∀ i, p i → l) (rq : ∀ i, q i → r) :
      ∃! i, p i ∨ q i := by
    rcases or with h|h
    · obtain ⟨i,x,u⟩ := hl h
      exact ⟨i,.inl x,fun z hz => u z (hz.resolve_right fun y => d h (rq _ y))⟩
    · obtain ⟨i,x,u⟩ := hr h
      exact ⟨i,.inr x,fun z hz => u z (hz.resolve_left fun y => d (lp _ y) h)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hz|hw
    · have h := a.valid _ hz
      cases q : x.2 <;> rw [q] at h
      · exact (range _).mpr (.inl h)
      · exact (range _).mpr (.inl h)
      · exact ⟨(range _).mpr (.inl h.1),h.2⟩
    · have h := b.valid _ hw
      cases q : x.2 <;> rw [q] at h
      · exact (range _).mpr (.inr h)
      · exact (range _).mpr (.inr h)
      · exact ⟨(range _).mpr (.inr h.1),h.2⟩
  · intro j h
    simp only [List.mem_append]
    exact unique (disjoint j) ((range j).mp h) _ _ (a.batch j) (b.batch j)
      (fun i h => a.valid _ h) (fun i h => b.valid _ h)
  · intro j h
    simp only [List.mem_append]
    exact unique (disjoint j) ((range j).mp h) _ _ (a.limit j) (b.limit j)
      (fun i h => a.valid _ h) (fun i h => b.valid _ h)
  · intro j h q lo hi
    simp only [List.mem_append,or_and_right]
    exact unique (disjoint j) ((range j).mp h) _ _
      (fun l => a.padding _ l _ lo hi) (fun r => b.padding _ r _ lo hi)
      (fun i h => (a.valid _ h.1).1) (fun i h => (b.valid _ h.1).1)

end Covers
end Lachesis.Router.Cluster
