import Kernels.Llama4Routing.Path
import Kernels.Llama4Routing.Plan

/-! # Where a warp's lanes meet

The lines of a thread's meetings, in order, depend on its CTA and, in the first CTA, on its warp's number alone.
-/

namespace Lachesis.Llama4Routing
open Front

def Item.site : Item → Option (Nat × Bool) | .act a _ => a.site | .free _ _ => none
def sitesOf (F : List Entry) : List (Nat × Bool) := F.filterMap (·.item.site)

theorem Act.site_meets (a : Act) : a.meets = if a.site.isSome then 1 else 0 := by cases a <;> rfl
theorem Act.site_bars (a : Act) : a.bars = if a.site.any (·.2) then 1 else 0 := by cases a <;> rfl

theorem sitesOf_cons (z : Entry) (F : List Entry) : sitesOf (z :: F) = z.item.site.toList ++ sitesOf F := by
  simp only [sitesOf, List.filterMap_cons]; cases z.item.site <;> rfl
theorem after_cons (z : Entry) (F : List Entry) (f : Item → Nat) : after (z :: F) f = f z.item + after F f := by simp [after]
theorem Item.site_meets (i : Item) : i.meets = i.site.toList.length := by cases i with | free => rfl | act a => cases a <;> rfl
theorem Item.site_bars (i : Item) : i.bars = (i.site.toList.filter (·.2)).length := by cases i with | free => rfl | act a => cases a <;> rfl

theorem sites_length (F : List Entry) : (sitesOf F).length = after F Item.meets := by
  induction F with
  | nil => rfl
  | cons z F ih => rw [sitesOf_cons, after_cons, List.length_append, ih, Item.site_meets]

theorem sites_bars (F : List Entry) : ((sitesOf F).filter (·.2)).length = after F Item.bars := by
  induction F with
  | nil => rfl
  | cons z F ih => rw [sitesOf_cons, after_cons, List.filter_append, List.length_append, ih, Item.site_bars]

theorem Counts.site {F : List Entry} : ∀ {p m : Nat}, Counts p m F → ∀ {x : Entry}, x ∈ F → ∀ {s}, x.item.site = some s → ∃ q, x.mt = m + q ∧ (sitesOf F)[q]? = some s := by
  induction F with
  | nil => intro p m _ x hx; simp at hx
  | cons z F ih =>
    intro p m h x hx s hs
    rw [sitesOf_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨0, h.2.1, by rw [hs]; rfl⟩
    · obtain ⟨q, hq, h'⟩ := ih h.2.2 hx hs
      rw [Item.site_meets] at hq
      exact ⟨z.item.site.toList.length + q, by omega, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h'⟩

/-- The tree's meetings, for the answers `A`, are at the lines `L`. -/
def Meets (A : Nat → List Nat) (T : Tree) (L : List (Nat × Bool)) : Prop := ∀ p m, sitesOf (T.run A p m) = L

section
variable {A : Nat → List Nat} {L : List (Nat × Bool)} {σ : Nat} {a : Act} {K : List Nat → Tree} {T : Tree}
theorem Meets.act (h : Meets A (K (A σ)) L) (ha : a.site = none) : Meets A (.act σ a K) L := fun p m => by
  simp only [Tree.run, sitesOf, List.filterMap_cons, Item.site, ha]; exact h _ _
theorem Meets.meet {s} (h : Meets A (K (A σ)) L) (ha : a.site = some s) : Meets A (.act σ a K) (s :: L) := fun p m => by
  simp only [Tree.run, sitesOf, List.filterMap_cons, Item.site, ha]; exact congrArg (s :: ·) (h _ _)
theorem Meets.free {R D} (h : Meets A T L) : Meets A (.free σ R D T) L := fun p m => by
  simp only [Tree.run, sitesOf, List.filterMap_cons, Item.site]; exact h _ _
theorem Meets.ite {p : Prop} [Decidable p] {T' : Tree} (h : Meets A T L) (h' : Meets A T' L) : Meets A (if p then T else T') L := by split <;> assumption
end

variable (k : KLaunch) (c : Nat)

def planLast : List (Nat × Bool) := if flag k = 0 then [] else [(PC.finish, true)]
def planLoop : Nat → Nat → List (Nat × Bool)
  | 0, _ => planLast k
  | n + 1, it => if c + it * k.grid.1 < blocks k then (if c + it * k.grid.1 = 0 then [] else [(PC.reuse, true)]) ++ [(PC.countsCleared, true), (PC.countsReady, true), (PC.placesReady, true)] ++ planLoop n (it + 1) else planLast k

def firsts : List (Nat × Bool) := [(PC.warp, false), (PC.scan1, false), (PC.scan2, false), (PC.scan4, false), (PC.scan8, false), (PC.scan16, false), (PC.sumsReady, true), (PC.offsetsReady, true)]
/-- The lines of the meetings of a warp of number `w` in CTA `c`. -/
def plan (w : Nat) : List (Nat × Bool) := firsts ++ (if c = 0 ∧ w % 2 ^ 32 = 3 then [(PC.leader, false)] else []) ++ planLoop k c (blocks k) 0

variable {k c} {t : Nat} {A : Nat → List Nat}

theorem tick_meets {it b j : Nat} {K} {L} (h : ∀ x, Meets A (K x) L) : Meets A (tick k c t it b j K) L := by
  unfold tick
  exact .ite (.act (.ite (.act (h _) rfl) (h _)) rfl) (h _)
theorem ticks_meets {it b : Nat} {K} {L} (h : ∀ x, Meets A (K x) L) : Meets A (ticks k c t it b K) L := by
  unfold ticks
  iterate 8 refine tick_meets fun _ => ?_
  exact h _
theorem look_meets {it b j : Nat} {x} {K : Tree} {L} (h : Meets A K L) : Meets A (look k c t it b j x K) L := by
  unfold look
  exact .ite (.ite (.act (.free h) rfl) (.free h)) h
theorem looks_meets {it b : Nat} {x} {K : Tree} {L} (h : Meets A K L) : Meets A (looks k c t it b x K) L := by
  unfold looks
  iterate 8 refine look_meets ?_
  exact h
theorem last_meets {it : Nat} : Meets A (last k it) (planLast k) := by
  unfold last planLast
  split
  · exact fun _ _ => rfl
  · exact .meet (s := (PC.finish, true)) (fun _ _ => rfl) rfl
theorem body_meets {it b : Nat} {K : Tree} {L} (h : Meets A K L) : Meets A (body k c t it b K) ([(PC.countsCleared, true), (PC.countsReady, true), (PC.placesReady, true)] ++ L) := by
  have h1 : Meets A (.act (base it + 2) (.bar PC.countsCleared) fun _ => ticks k c t it b fun x => .act (base it + 19) (.bar PC.countsReady) fun _ => tally k c t it <| .act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b x K) ([(PC.countsCleared, true), (PC.countsReady, true), (PC.placesReady, true)] ++ L) := by
    refine .meet (s := (PC.countsCleared, true)) (ticks_meets fun x => .meet (s := (PC.countsReady, true)) ?_ rfl) rfl
    have h2 : Meets A (.act (base it + 24) (.bar PC.placesReady) fun _ => looks k c t it b x K) ((PC.placesReady, true) :: L) := .meet (s := (PC.placesReady, true)) (looks_meets h) rfl
    unfold tally
    exact .ite (.act (.act (.act (.act h2 rfl) rfl) rfl) rfl) h2
  unfold body clear
  exact .ite (.act h1 rfl) h1
theorem loop_meets : ∀ n it, Meets A (loop k c t n it) (planLoop k c n it)
  | 0, it => last_meets
  | n + 1, it => by
    unfold loop planLoop
    split
    · unfold iter
      split
      · exact body_meets (loop_meets n (it + 1))
      · exact .meet (s := (PC.reuse, true)) (body_meets (loop_meets n (it + 1))) rfl
    · exact last_meets

theorem rest_meets {w x tot off : Nat} : Meets A (rest k c t w x tot off) ((PC.offsetsReady, true) :: ((if c = 0 ∧ w % 2 ^ 32 = 3 then [(PC.leader, false)] else []) ++ planLoop k c (blocks k) 0)) := by
  have h : Meets A (if t < experts k then .free 14 (TileRegion k c t x off) noWords (loop k c t (blocks k) 0) else loop k c t (blocks k) 0) (planLoop k c (blocks k) 0) := .ite (.free (loop_meets _ _)) (loop_meets _ _)
  refine .meet (s := (PC.offsetsReady, true)) ?_ rfl
  unfold totals
  split
  · exact .meet (s := (PC.leader, false)) (.ite (.free h) h) rfl
  · exact h

theorem middle_meets {w x s0 s5 : Nat} : Meets A (middle k c t w x s0 s5) ((PC.sumsReady, true) :: (PC.offsetsReady, true) :: ((if c = 0 ∧ w % 2 ^ 32 = 3 then [(PC.leader, false)] else []) ++ planLoop k c (blocks k) 0)) :=
  .meet (s := (PC.sumsReady, true)) (.act (.ite (.act rest_meets rfl) rest_meets) rfl) rfl

/-- **A thread's meetings**, given what its first told it. -/
theorem thread_meets : Meets A (thread k c t) (plan k c ((A 0).headD 0)) := by
  have h (x : Nat) : Meets A (sums k c t ((A 0).headD 0) x) ([(PC.scan1, false), (PC.scan2, false), (PC.scan4, false), (PC.scan8, false), (PC.scan16, false), (PC.sumsReady, true), (PC.offsetsReady, true)] ++ (if c = 0 ∧ (A 0).headD 0 % 2 ^ 32 = 3 then [(PC.leader, false)] else []) ++ planLoop k c (blocks k) 0) :=
    .meet (s := (PC.scan1, false)) (.meet (s := (PC.scan2, false)) (.meet (s := (PC.scan4, false)) (.meet (s := (PC.scan8, false)) (.meet (s := (PC.scan16, false)) (.ite (.act middle_meets rfl) middle_meets) rfl) rfl) rfl) rfl) rfl
  exact .meet (s := (PC.warp, false)) (.ite (.act (h _) rfl) (h _)) rfl

end Lachesis.Llama4Routing
