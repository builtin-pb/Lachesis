import Kernels.SparseAttention.Find

/-! # The two banks, and the record at their common barrier -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j n m pc : Nat} {r : Rec} {xs : List Rec}

theorem at_bar {u : Told}
    (e : r = Tree.meetRecord t m 125 0 false (ArgOk 0 u.ins) (launchTail t u) true u) :
    (r.fails = false ∧ r = barrier t m u) ∨ (Quiet r ∧ r.fails = true) := by
  subst r
  unfold Tree.meetRecord
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨⟨rfl,by simp [QuietStage]⟩,rfl⟩

theorem launch_offers
    (g : ∀ u : Thread k, wp u = wp t → H.Gate u m (H.launch u)) :
    H.PastOffers t m (fun _ o => o = ⟨125,0⟩) := by
  refine Gate.offers ?_
  intro u e
  refine ⟨_,_,g u e,?_⟩
  intro x hx
  have he : x.recd = Tree.meetRecord u m 125 0 false (ArgOk 0 x.told.ins)
      (launchTail u x.told) true x.told := hx.2.2.2
  rw [he]
  exact ⟨0,0,Tree.meetRecord_offer ..⟩

theorem Find.finish (h : H.Find t n m xs (H.launch t)) (goal : H.Target t n r)
    (hm : 2 ≤ m) (e : xs = (bank t).map (fresh t.1))
    (g : ∀ u : Thread k, wp u = wp t → H.Gate u m (H.launch u)) :
    H.InPlace t n r := by
  obtain ⟨j,le,x,eq,hj,hx,_⟩ := h.action goal
  have he : x.recd = Tree.meetRecord t m 125 0 false (ArgOk 0 x.told.ins)
      (launchTail t x.told) true x.told := hx.2.2.2
  rcases le.lt_or_eq with lt|rfl
  · have clean := clean_call (launch_offers g) hj hx (goal.past j lt)
      (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e)) (fun _ _ => rfl)
    have en : H.Entered t j :=
      ⟨m,x.told,hm,by rw [hj,((at_bar he).resolve_right (fun q => Bool.noConfusion (clean.1.symm.trans q.2))).2]⟩
    exact (goal.early.not_ge (en.start_le.trans lt)).elim
  obtain rfl := Option.some.inj (goal.at_.symm.trans hj)
  exact .inr (.inr ⟨m,x.told,hm,eq.trans e,((at_bar he).resolve_right (fun p => goal.hit p.1)).2⟩)

theorem Find.seed {words before : List (Nat × MbCount)}
    (h : H.Find t n m (before.map (fresh t.1)) (Tree.initialize t.1 words (H.launch t)))
    (goal : H.Target t n r) (eq : bank t = before ++ words) :
    H.InPlace t n r ∨ H.Find t n m ((bank t).map (fresh t.1)) (H.launch t) := by
  induction words generalizing before with
  | nil =>
    rw [List.append_nil] at eq
    right
    rw [eq]
    refine h.through goal ?_ ?_
    · intro x hx
      have e : x.recd = ⟨[[.fence (.restricted .mbarInit)]], []⟩ := hx.2.2.2
      rw [e]; exact Quiet.fence _
    · intro j x hr hx here
      have e : x.recd = ⟨[[.fence (.restricted .mbarInit)]], []⟩ := hx.2.2.2
      exact ⟨⟨by rw [e]; rfl,by rw [hx.2.1]; trivial⟩,rfl⟩
  | cons w words ih =>
    obtain ⟨j,le,x,note,hj,hx,after⟩ := h.action goal
    have e : x.recd = fresh t.1 w := hx.2.2.2
    rcases le.lt_or_eq with lt|rfl
    · have hq : ¬Quiet x.recd := by
        rw [e]
        exact fresh_visible (by rw [eq]; simp)
      refine ih (before := before ++ [w]) ⟨j+1,lt,after ?_,?_⟩ ?_
      · exact ⟨by rw [e]; rfl,by rw [hx.2.1]; trivial⟩
      · rw [notices_step hj,ite_eq_right hq,note,e,List.map_append,List.map_singleton]
      · rw [eq,List.append_assoc]; rfl
    · obtain rfl := Option.some.inj (goal.at_.symm.trans hj)
      exact .inl (.inr (.inl ⟨before,w,words,eq,note,e⟩))

theorem Find.publish {words : List (Nat × MbCount)}
    (h : H.Find t n 2 [] (Tree.publish t pc words (H.launch t)))
    (goal : H.Target t n r)
    (all : ∀ u : Thread k, wp u = wp t → H.Gate u 2 (Tree.publish u pc words (H.launch u)))
    (eq : bank t = if elected t then words else []) : H.InPlace t n r := by
  have g : ∀ u : Thread k, wp u = wp t → H.Gate u 3 (H.launch u) := by
    intro u e
    exact Gate.publish (fun v f => all v (f.trans e))
  have start : H.Find t n 3 []
      (if elected t then Tree.initialize t.1 words (H.launch t) else H.launch t) := by
    refine h.through goal ?_ ?_
    · intro x hx
      have e : x.recd = Tree.meetRecord t 2 pc 0 false true [] true x.told := hx.2.2.2
      rw [e]; exact Quiet.meeting Quiet.empty
    · intro j x hj hx here
      exact ⟨clean_call (Gate.election all) hj hx here (fun _ _ => rfl) (fun _ _ => rfl),rfl⟩
  split at start <;> rename_i he
  · rw [ite_eq_left he] at eq
    rcases Find.seed (before := []) start goal eq with yes|done
    · exact yes
    · exact done.finish goal (by decide) rfl g
  · rw [ite_eq_right he] at eq
    exact start.finish goal (by decide) (by rw [eq]; rfl) g

end Lachesis.SparseAttention.History
