import Kernels.FA4Backward.Main.ComputeValueOut
import Kernels.FA4Backward.Main.ComputeValueOuter

/-! # The multiply issue sites and the role split -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Chunks Main.Bundle Issuer

set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k m pc : Nat}
  {r : Record} {f g : List Act} {a : Act}

namespace Multiply

def Eligible (D : Setup S) (t : S.Thread) (f : List Act) :=
  ∀ a ∈ f, Skip t a ∨ (lane t = leader D t ∧ ∃ p : Product t, a = .mma p)

theorem app (left : Eligible D t f) (right : Eligible D t g) : Eligible D t (f++g) :=
  fun a ha => (List.mem_append.mp ha).elim (left a) (right a)

theorem cons (head : Skip t a) (tail : Eligible D t g) : Eligible D t (a::g) := by
  intro y h
  rcases List.mem_cons.mp h with rfl|hit
  · exact .inl head
  exact tail _ hit

theorem picked_ops (ok : ∀ y ∈ g, ∃ p : Product t, y = .mma p) :
    Eligible D t (picked D t pc g) := by
  refine cons Skip.elect ?_
  unfold gate
  split
  · exact fun y hy => .inr ⟨by assumption,ok y hy⟩
  simp [Eligible]

theorem group {xs : Nat → Product t} : Eligible D t (eight D t pc xs) := by
  refine picked_ops ?_
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,rfl⟩

theorem query {q : Nat} : Eligible D t (Chunks.dq D t i q) := by
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  unfold dqIssue at hit
  exact picked_ops (fun _ h => ⟨_,List.mem_singleton.mp h⟩) y hit

theorem both : Eligible D t (Issuer.report D t pc i) :=
  fun y hy => .inl (Skip.chosen (Skip.one Skip.report) y hy)

theorem empty : Eligible D t [] := by simp [Eligible]

theorem initial : Eligible D t (warm D t) := by
  unfold warm a887 a960 a1026
  refine (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
  · exact cons Skip.poll (cons Skip.poll (cons Skip.fence empty))
  · exact cons Skip.broadcast (cons Skip.broadcast (cons Skip.broadcast group))
  · exact both
  · exact both
  · exact cons Skip.poll empty
  · exact cons Skip.poll (cons Skip.fence empty)
  · exact cons Skip.broadcast (cons Skip.broadcast (cons Skip.broadcast group))
  · exact both
  · exact cons Skip.poll (cons Skip.fence empty)
  · exact cons Skip.broadcast (cons Skip.broadcast (cons Skip.broadcast group))
  · exact both

theorem middle : Eligible D t (turn D t i) := by
  unfold turn a1114 a1117 a1208 a1210 a1280 a1398 a1404 aK
  refine app (app ?_ ?_) ?_
  · refine (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    · exact cons Skip.poll empty
    · exact cons Skip.poll empty
    · exact cons Skip.fence empty
    · exact group
    · exact both
    · exact both
    · exact cons Skip.poll empty
    · exact cons Skip.poll empty
    · exact cons Skip.fence empty
    · exact cons Skip.broadcast (cons Skip.broadcast (cons Skip.broadcast group))
    · exact both
  · refine (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    · exact cons Skip.poll empty
    · exact cons Skip.fence empty
    · exact group
    · exact both
    · exact cons Skip.poll empty
    · exact cons Skip.poll empty
    · exact cons Skip.fence empty
    · exact query
    · exact query
    · exact both
    · exact both
  · refine (app (app (app ?_ ?_) ?_) ?_)
    · exact cons Skip.poll empty
    · exact cons Skip.fence empty
    · exact group
    · exact both

theorem last : Eligible D t (a1446 D t i) := by
  unfold a1446 a1507 aK
  refine (app (app (app (app (app (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
  · exact both
  · exact cons Skip.poll empty
  · exact cons Skip.poll empty
  · exact cons Skip.fence empty
  · exact cons Skip.broadcast (cons Skip.broadcast (cons Skip.broadcast group))
  · exact both
  · exact both
  · exact cons Skip.poll empty
  · exact cons Skip.poll empty
  · exact cons Skip.poll empty
  · exact cons Skip.fence empty
  · exact query
  · exact query
  · exact both
  · exact both
  · exact cons Skip.poll (cons Skip.fence empty)

theorem script : Eligible D t (products D t) := by
  unfold products
  refine app initial (cons Skip.poll (app ?_ last))
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  exact middle (i:=j) y hit

end Multiply

namespace Skip

theorem take : Skip t (.alloc t) := by
  rintro _ _ ⟨⟨_,_,_,rfl⟩,_⟩
  exact synced

theorem give : Skip t (.dealloc t) := by
  rintro _ _ ⟨⟨_,_,_,rfl⟩,_⟩
  exact synced

theorem stop : Skip t (.relinquish t) := by
  rintro _ _ ⟨⟨_,_,_,rfl⟩,_⟩
  exact synced

theorem handle : Skip t .handle := by
  rintro _ _ ⟨_,rfl⟩ ⟨_,eq,_⟩
  cases eq

theorem odd_report {p : Nat} {b : Bool} :
    ∀ a ∈ Issuer.Odd.report D t pc p i b, Skip t a := by
  unfold Issuer.Odd.report
  refine cons poll (chosen (append ?_ (one signal)))
  cases b
  · simp
  exact one fence

theorem odd : ∀ a ∈ Issuer.Odd.program D t, Skip t a := by
  unfold Issuer.Odd.program Issuer.Odd.start Issuer.Odd.endTile
  refine append (append (append (append odd_report odd_report) odd_report) ?_) odd_report
  intro a ha
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ha
  suffices ∀ y ∈ Issuer.Odd.step D t i, Skip t y from this a hit
  unfold Issuer.Odd.step
  exact append (append odd_report odd_report) odd_report

end Skip

namespace Search

theorem issuer (D : Setup S) (hw : warp t = 12) :
    Search t (Location D t) (Load.lead D t).length (Issuer.program D t) := by
  unfold Issuer.program
  refine join (join (join (plain (Skip.cons Skip.take (Skip.cons Skip.bar (Skip.one Skip.handle)))) ?_)
    (plain (Skip.cons Skip.stop (Skip.cons Skip.bar (Skip.cons Skip.fence (Skip.cons Skip.fence
      (Skip.cons Skip.broadcast (Skip.cons Skip.signal (Skip.cons Skip.poll
        (Skip.cons Skip.fence (Skip.one Skip.give))))))))))) (plain (Skip.one Skip.exit))
  unfold Issuer.leg
  split
  · rename_i even
    intro j a m r entry hs target
    obtain ⟨elect,p,rfl⟩ := (Multiply.script a (List.mem_of_getElem? entry)).resolve_left
      (fun no => no hs target)
    have eq : (Load.lead D t).length + (Issuer.start t).length + j = Issuer.site D t j := by
      rw [Load.lead,List.length_append,List.length_singleton,Issuer.site]; omega
    rw [eq]
    exact .mma hw even elect entry
  exact plain Skip.odd

theorem locate (entry : (actions D t)[i]? = some a)
    (sh : shape t a m r) (go : Trigger r) : Location D t i a := by
  have all : Search t (Location D t) 0 (Load.lead D t ++ role D t) := by
    refine join (plain Skip.lead) ?_
    rw [Nat.zero_add,role]
    split
    · exact reduce D (by assumption)
    split
    · exact compute D (by omega)
    split
    · exact issuer D (by assumption)
    split
    · exact plain Skip.inputs
    split
    · exact plain Skip.relay
    exact plain (Skip.one Skip.exit)
  rw [Load.lead,List.append_assoc,List.singleton_append] at all
  simpa only [Nat.zero_add] using all entry sh go

end Search
end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Search.locate
