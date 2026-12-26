import Kernels.Llama4RoutingNext.Path
import Kernels.Llama4RoutingNext.Plan

/-! # Where a warp's lanes meet

The lines of a thread's meetings, in order, depend on its CTA and, in the first CTA, on its warp's number alone.
-/

namespace Lachesis.Llama4RoutingNext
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

variable (k : KLaunch) (ac c : Nat)

def planLoop : Nat → Nat → List (Nat × Bool)
  | 0, _ => []
  | n + 1, it => if c + it * k.grid.1 < blocks ac then (if c + it * k.grid.1 = 0 then [] else [(1337, true)]) ++ [(1344, true), (2124, true), (2140, true)] ++ planLoop n (it + 1) else []

def firsts : List (Nat × Bool) := [(3, false), (59, false), (63, false), (67, false), (71, false), (75, false), (84, true), (109, true)]
/-- The lines of the meetings of a warp of number `w` in CTA `c`. -/
def plan (w : Nat) : List (Nat × Bool) := firsts ++ (if c = 0 ∧ w % 2 ^ 32 = 3 then [(118, false)] else []) ++ planLoop k ac c (blocks ac) 0

variable {k ac c} {t : Nat} {A : Nat → List Nat}

theorem tick_meets {it b j : Nat} {K} {L} (h : ∀ x, Meets A (K x) L) : Meets A (tick k ac c t it b j K) L := by
  unfold tick
  exact .ite (.act (.ite (.act (h _) rfl) (h _)) rfl) (h _)
theorem ticks_meets {it b : Nat} {K} {L} (h : ∀ x, Meets A (K x) L) : Meets A (ticks k ac c t it b K) L := by
  unfold ticks
  iterate 8 refine tick_meets fun _ => ?_
  exact h _
theorem look_meets {it b j : Nat} {x} {K : Tree} {L} (h : Meets A K L) : Meets A (look k ac c t it b j x K) L := by
  unfold look
  exact .ite (.ite (.act (.free h) rfl) (.free h)) h
theorem looks_meets {it b : Nat} {x} {K : Tree} {L} (h : Meets A K L) : Meets A (looks k ac c t it b x K) L := by
  unfold looks
  iterate 8 refine look_meets ?_
  exact h
theorem last_meets {it : Nat} : Meets A (last k it) [] := fun _ _ => rfl
theorem body_meets {it b : Nat} {K : Tree} {L} (h : Meets A K L) : Meets A (body k ac c t it b K) ([(1344, true), (2124, true), (2140, true)] ++ L) := by
  have h1 : Meets A (.act (base it + 2) (.bar 1344) fun _ => ticks k ac c t it b fun x => .act (base it + 19) (.bar 2124) fun _ => tally k c t it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x K) ([(1344, true), (2124, true), (2140, true)] ++ L) := by
    refine .meet (s := (1344, true)) (ticks_meets fun x => .meet (s := (2124, true)) ?_ rfl) rfl
    have h2 : Meets A (.act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x K) ((2140, true) :: L) := .meet (s := (2140, true)) (looks_meets h) rfl
    unfold tally
    exact .ite (.act (.act (.act (.act h2 rfl) rfl) rfl) rfl) h2
  unfold body clear
  exact .ite (.act h1 rfl) h1
theorem loop_meets : ∀ n it, Meets A (loop k ac c t n it) (planLoop k ac c n it)
  | 0, it => last_meets
  | n + 1, it => by
    unfold loop planLoop
    split
    · unfold iter
      split
      · exact body_meets (loop_meets n (it + 1))
      · exact .meet (s := (1337, true)) (body_meets (loop_meets n (it + 1))) rfl
    · exact last_meets

theorem rest_meets {w x tot off : Nat} : Meets A (rest k ac c t w x tot off) ((109, true) :: ((if c = 0 ∧ w % 2 ^ 32 = 3 then [(118, false)] else []) ++ planLoop k ac c (blocks ac) 0)) := by
  have h : Meets A (if t < experts k then .free 14 (TileRegion k c t x off) noWords (loop k ac c t (blocks ac) 0) else loop k ac c t (blocks ac) 0) (planLoop k ac c (blocks ac) 0) := .ite (.free (loop_meets _ _)) (loop_meets _ _)
  refine .meet (s := (109, true)) ?_ rfl
  unfold totals
  split
  · exact .meet (s := (118, false)) (.ite (.free h) h) rfl
  · exact h

theorem middle_meets {w x s0 s5 : Nat} : Meets A (middle k ac c t w x s0 s5) ((84, true) :: (109, true) :: ((if c = 0 ∧ w % 2 ^ 32 = 3 then [(118, false)] else []) ++ planLoop k ac c (blocks ac) 0)) :=
  .meet (s := (84, true)) (.act (.ite (.act rest_meets rfl) rest_meets) rfl) rfl

theorem append_one {α : Type} {P Q Q' : List α} {q : Nat} {z z' : α} (h : (P ++ Q)[q]? = some z) (h' : (P ++ Q')[q]? = some z') (hQ : Q[q - P.length]? = some z → Q'[q - P.length]? = some z' → z = z') : z = z' := by
  rcases Nat.lt_or_ge q P.length with hq | hq
  · rw [List.getElem?_append_left hq] at h h'; exact Option.some.inj (h.symm.trans h')
  · rw [List.getElem?_append_right hq] at h h'; exact hQ h h'

/-- Where two threads take different counts for active, one's iterations are the first of the other's: at a meeting that both come to, they are at one line. -/
theorem planLoop_one {ac' : Nat} : ∀ {n n' it q : Nat} {z z'}, (planLoop k ac c n it)[q]? = some z → (planLoop k ac' c n' it)[q]? = some z' → z = z'
  | 0, _, _, _, _, _, h, _ => by simp [planLoop] at h
  | n + 1, 0, _, _, _, _, _, h => by simp [planLoop] at h
  | n + 1, n' + 1, it, q, z, z', h, h' => by
    unfold planLoop at h h'
    by_cases h1 : c + it * k.grid.1 < blocks ac
    · by_cases h2 : c + it * k.grid.1 < blocks ac'
      · rw [ite_eq_left h1] at h; rw [ite_eq_left h2] at h'
        exact append_one h h' planLoop_one
      · rw [ite_eq_right h2] at h'; simp at h'
    · rw [ite_eq_right h1] at h; simp at h
theorem plan_one {ac' w q : Nat} {z z'} (h : (plan k ac c w)[q]? = some z) (h' : (plan k ac' c w)[q]? = some z') : z = z' :=
  append_one h h' planLoop_one

/-- **A thread's meetings**, given what its first told it. -/
theorem thread_meets : Meets A (thread k ac c t) (plan k ac c ((A 0).headD 0)) := by
  have h (x : Nat) : Meets A (sums k ac c t ((A 0).headD 0) x) ([(59, false), (63, false), (67, false), (71, false), (75, false), (84, true), (109, true)] ++ (if c = 0 ∧ (A 0).headD 0 % 2 ^ 32 = 3 then [(118, false)] else []) ++ planLoop k ac c (blocks ac) 0) :=
    .meet (s := (59, false)) (.meet (s := (63, false)) (.meet (s := (67, false)) (.meet (s := (71, false)) (.meet (s := (75, false)) (.ite (.act middle_meets rfl) middle_meets) rfl) rfl) rfl) rfl) rfl
  exact .meet (s := (3, false)) (.ite (.act (h _) rfl) (h _)) rfl

end Lachesis.Llama4RoutingNext
