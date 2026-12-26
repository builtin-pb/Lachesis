import Kernels.FA4Causal.Asc

/-! # Of every entry of a trace -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l : Nat} {p : Entry → Prop}

structure Each (p : Entry → Prop) (F : List Entry) : Prop where
  all : ∀ x ∈ F, p x
theorem Each.append {F G : List Entry} (h : Each p F) (h' : Each p G) : Each p (F ++ G) := ⟨fun x hx => (List.mem_append.1 hx).elim (h.all x) (h'.all x)⟩
theorem Each.cons {x : Entry} {F : List Entry} (h : p x) (h' : Each p F) : Each p (x :: F) := ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy <;> [exact h; exact h'.all y hy]⟩
theorem Each.nil : Each p [] := ⟨fun x hx => by cases hx⟩
theorem Each.only {P : Prop} [Decidable P] {F : List Entry} (h : P → Each p F) : Each p (only P F) := ⟨fun x hx => (h (mem_only.1 hx).1).all x (mem_only.1 hx).2⟩
theorem Each.run {f : Nat → Nat → List Entry} {n j : Nat} (h : ∀ i, j ≤ i → i < j + n → ∀ m, Each p (f i m)) (m : Nat) : Each p (FA4Causal.run f n j m) := ⟨fun x hx => by
  obtain ⟨i, m', h1, h2, hx⟩ := mem_run hx; exact (h i h1 h2 m').all x hx⟩

/-- Takes a stretch of a trace apart down to its entries. -/
macro "each" : tactic => `(tactic| ((try dsimp only);  repeat' first
  | exact Each.nil | apply Each.append | refine Each.cons ?_ ?_ | (refine Each.only fun _ => ?_) | (refine Each.run (fun _ _ _ _ => ?_) _)
  | (split; all_goals try intro _)))

/-- The entries of a trace: those of its first lines, of a tile by the warp, of its end. -/
theorem each_prog (hw : w < 16) (h0 : Each p (start W w l)) (hs0 : w < 8 → Each p start0) (hs8 : 8 ≤ w → w < 12 → Each p start8) (hs12 : w = 12 → Each p start12)
    (h : ∀ t < W.T, ∀ m, Each p (step k q c W w l t m)) (hf : Each p (fin k q c W w l)) : Each p (prog k q c W w l) := by
  unfold prog before
  refine .append (.append (.append h0 ?_) (.run (fun t _ ht m => h t (by omega) m) _)) hf
  split_ifs
  exacts [hs0 ‹_›, hs8 (by omega) ‹_›, hs12 ‹_›, .nil]

/-! ## What is done once, or once a tile -/

/-- Where the seldom things stand: barriers 0 and 2, the setting up of the scheduler's words, the requests. -/
def Seldom (W : World) (w l : Nat) (x : Entry) : Prop := match x.act with
  | .bar _ b _ _ => (b = 0 → x.t = 0 ∧ (x.j = 20 ∨ x.j = 22) ∧ x.s = 1) ∧ (b = 2 → w ≤ 12 ∧ (x.t = 0 → x.j = 30 ∧ x.s = 1))
  | .init o _ => w = 0 ∧ l = W.lead w ∧ x.t = 0 ∧ x.j ≤ 21 ∧ (o = answered → x.place = (0, 21, 1)) ∧ (o = noted → x.place = (0, 21, 3))
  | .ask => w = 14 ∧ l = W.lead w ∧ 1 ≤ x.t
  | _ => True

theorem bar_ne {z : Nat} (h : z < 8) : bar_ z ≠ 0 ∧ bar_ z ≠ 2 := by unfold bar_; interval_cases z <;> decide

set_option maxHeartbeats 1000000 in
theorem seldom (hw : w < 16) : Each (Seldom W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start
    each
    all_goals first | trivial | exact ⟨fun _ => ⟨rfl, by simp, rfl⟩, fun h => (by cases h)⟩
  · intro h; unfold start0; each
    all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · intro h h'; unfold start8; each
    all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · intro h; unfold start12; each
    all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · intro t _ m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first | trivial | exact ⟨fun h => ((bar_ne (by omega)).1 h).elim, fun h => ((bar_ne (by omega)).2 h).elim⟩
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | exact ⟨fun h => ((bar_ne (by omega)).1 h).elim, fun h => ((bar_ne (by omega)).2 h).elim⟩
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals trivial
    · unfold step13 answer; each
      all_goals trivial
    · unfold step14 part14 bring bringQ answer; each
      all_goals first | trivial | exact ⟨h5, ‹_›, by simp⟩
    · unfold step15 answer; each
      all_goals trivial
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun h => (by simp at h)⟩⟩
    · unfold fin8; each
      all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun h => (by simp at h)⟩⟩
    · unfold fin12; each
      all_goals first | trivial | exact ⟨fun h => (by cases h), fun _ => ⟨by omega, fun h => (by simp at h)⟩⟩
    · unfold fin14; each
      all_goals trivial
    · exact .nil
end Lachesis.FA4Causal
