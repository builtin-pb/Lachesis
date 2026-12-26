import Kernels.MegaMoe.OwnPlan

/-! # The turns of the last copy

In each round of the last loop in which there is a row to copy, one lane copies it into a slot, all wait for it and load it, and the slots are used by turns. Such a round is a turn; line 5801 ends it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem z54 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5454, 0)]) [(5486, 1)] q = true := tab_ok (by decide +kernel)
theorem z58 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5454, 0)]) [(5801, 1)] q = true := tab_ok (by decide +kernel)
/-- The heads of the last loop, and whence each is reached. -/
def lateH : List (Nat × List Nat) := [(5454, [5453, 5871]), (5460, [5456, 5459]), (5474, [5472, 5473]), (5483, [5481, 5482]), (5509, [5490, 5508]), (5514, [5479, 5513]), (5582, [5581, 5805]), (5590, [5588, 5589]), (5615, [5597, 5614]), (5620, [5586, 5619]), (5806, [5578, 5804])]
theorem lateH_ok : (lateH.all fun x => decide (predT x.1 = x.2) && (cutOf x.1).isSome) = true ∧ ((List.range 418).all fun j => (cutOf (5454 + j)).isNone || lateH.any fun x => Nat.beq (5454 + j) x.1) = true := by decide +kernel
/-- The loop's numbers: slot and phase at its head, at the copy's end, and where they are next; the two flags. -/
def lateV : List (Nat × Nat) := [(160417, 5454), (160418, 5454), (162016, 5582), (162017, 5582), (163040, 5806), (163041, 5806), (161697, 5514), (162720, 5620)]
theorem lateV_ok : (lateV.all fun (v, H) => (List.range len).all fun p => !ownBy p v || Nat.beq p H) = true := by decide +kernel
theorem late_edgeA : ((160417, some (Term.lit 0)) ∈ edge 5453 5454 ∧ (160418, some (Term.lit 0)) ∈ edge 5453 5454) ∧ (160417, some (Term.var 163040)) ∈ edge 5871 5454 ∧ (160418, some (Term.var 163041)) ∈ edge 5871 5454 := by decide +kernel
theorem late_edgeB : ((161697, some (Term.lit 1)) ∈ edge 5479 5514 ∧ (161697, some (Term.lit 0)) ∈ edge 5513 5514) ∧ (162016, some (Term.unary .mov (.var 160417))) ∈ edge 5581 5582 ∧ (162017, some (Term.var 160418)) ∈ edge 5581 5582 := by decide +kernel
theorem late_edgeC : (162720, some (Term.lit 1)) ∈ edge 5586 5620 ∧ (163040, some (Term.var 160417)) ∈ edge 5578 5806 ∧ (163041, some (Term.var 160418)) ∈ edge 5578 5806 := by decide +kernel
theorem late_edgeD : (163040, some (Term.binary (.xor 32) (.var 162016) (.lit 1))) ∈ edge 5804 5806 ∧ (163041, some (Term.binary (.xor 32) (.var 162017) (.var 162016))) ∈ edge 5804 5806 := by decide +kernel
theorem late_br : (line 5578 = (some (4987, true), .bra 5806) ∧ look (bankAt 5578) 4987 = some (.var 161697)) ∧ line 5804 = (some (5081, true), .bra 5806) ∧ look (bankAt 5804) 5081 = some (.var 162720) := by decide +kernel
theorem xor_turn : ∀ m < 4, AluOp.apply (.xor 32) [m / 2, m % 2] = (m + 1) / 2 % 2 ∧ AluOp.apply (.xor 32) [m % 2, 1] = (m + 1) % 2 := by decide +kernel
theorem xor_turn' (n : Nat) : AluOp.apply (.xor 32) [n / 2 % 2, n % 2] = (n + 1) / 2 % 2 ∧ AluOp.apply (.xor 32) [n % 2, 1] = (n + 1) % 2 := by
  obtain ⟨h1, h2⟩ := xor_turn (n % 4) (Nat.mod_lt _ (by decide))
  rw [show n % 4 / 2 = n / 2 % 2 by omega, show n % 4 % 2 = n % 2 by omega] at h1
  rw [show n % 4 % 2 = n % 2 by omega] at h2
  exact ⟨h1.trans (by omega), h2.trans (by omega)⟩

/-- **What holds in the last loop**, at line `p`: with `x` elections made and `y` turns ended, `a` and `b` are the turn's slot and phase, `a'` and `b'` once the row is there, `a2` and `b2` the next turn's; `f` says that there was no row, `g` that there is no second one. -/
structure LateN (p x y a b a' b' a2 b2 f g : Nat) : Prop where
  none_ : p = 5453 → x = 0 ∧ y = 0
  same : 5454 ≤ p ∧ p < 5487 → x = y
  picked : 5487 ≤ p ∧ p < 5514 → x = y + 1
  flag : 5514 ≤ p ∧ p < 5579 → f = 0 ∧ x = y + 1 ∨ f = 1 ∧ x = y
  busy : 5579 ≤ p ∧ p < 5802 → x = y + 1
  over : 5802 ≤ p ∧ p < 5872 → x = y
  no5805 : p ≠ 5805
  out : 5620 ≤ p ∧ p < 5806 → g = 1
  head : 5454 ≤ p ∧ p < 5802 → a = y % 2 ∧ b = y / 2 % 2
  turn : 5582 ≤ p ∧ p < 5802 → a' = y % 2 ∧ b' = y / 2 % 2
  last : 5802 ≤ p ∧ p < 5806 → 0 < y ∧ a' = (y - 1) % 2 ∧ b' = (y - 1) / 2 % 2
  next : 5806 ≤ p ∧ p < 5872 → a2 = y % 2 ∧ b2 = y / 2 % 2

section
variable {p x y a b a' b' a2 b2 f g q x1 y1 A B A' B' A2 B2 F G : Nat}
/-- A line on, in one block. -/
theorem LateN.on (I : LateN p x y a b a' b' a2 b2 f g) (hh : ∀ H ∈ [5454, 5460, 5474, 5483, 5509, 5514, 5582, 5590, 5615, 5620, 5806], p + 1 ≠ H) (hp : 5454 ≤ p + 1 ∧ p + 1 < 5872) (cx : p = 5486 ∧ x1 = x + 1 ∨ p ≠ 5486 ∧ x1 = x) (cy : p = 5801 ∧ y1 = y + 1 ∨ p ≠ 5801 ∧ y1 = y)
    (e : A = a ∧ B = b ∧ A' = a' ∧ B' = b' ∧ A2 = a2 ∧ B2 = b2 ∧ F = f ∧ G = g) (f1 : p = 5578 → f = 0) (f2 : p = 5804 → g = 0) : LateN (p + 1) x1 y1 A B A' B' A2 B2 F G := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  have n1 := hh 5454 (by decide); have n6 := hh 5514 (by decide); have n7 := hh 5582 (by decide); have n10 := hh 5620 (by decide); have n11 := hh 5806 (by decide)
  clear hh
  have h0 : p ≠ 5804 := fun h => by have := I.out ⟨by omega, by omega⟩; have := f2 h; omega
  have cy' : p ≠ 5801 → y1 = y := fun h => by rcases cy with h1 | h1; exact absurd h1.1 h; exact h1.2
  have cx' : p ≠ 5486 → x1 = x := fun h => by rcases cx with h1 | h1; exact absurd h1.1 h; exact h1.2
  clear f2
  refine ⟨fun h => by omega, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by omega, fun h => I.out ⟨by omega, by omega⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [cx' (by omega), cy' (by omega)]; exact I.same ⟨by omega, by omega⟩
  · rw [cy' (by omega)]
    by_cases h1 : p = 5486
    · have := I.same ⟨by omega, by omega⟩; omega
    · rw [cx' h1]; exact I.picked ⟨by omega, by omega⟩
  · rw [cx' (by omega), cy' (by omega)]; exact I.flag ⟨by omega, by omega⟩
  · rw [cx' (by omega), cy' (by omega)]
    by_cases h1 : p = 5578
    · have h2 := f1 h1
      rcases I.flag ⟨by omega, by omega⟩ with h3 | h3
      · exact h3.2
      · rw [h2] at h3; exact absurd h3.1 (by decide)
    · exact I.busy ⟨by omega, by omega⟩
  · rw [cx' (by omega)]
    by_cases h1 : p = 5801
    · have := I.busy ⟨by omega, by omega⟩; omega
    · rw [cy' h1]; exact I.over ⟨by omega, by omega⟩
  · rw [cy' (by omega)]; exact I.head ⟨by omega, by omega⟩
  · rw [cy' (by omega)]; exact I.turn ⟨by omega, by omega⟩
  · by_cases h1 : p = 5801
    · have h2 : y1 = y + 1 := by omega
      rw [h2, Nat.add_sub_cancel]; exact ⟨Nat.succ_pos _, I.turn ⟨by omega, by omega⟩⟩
    · rw [cy' h1]; exact I.last ⟨by omega, by omega⟩
  · rw [cy' (by omega)]; exact I.next ⟨by omega, by omega⟩

/-- Into a head from a line `p` of the loop or before it. -/
theorem LateN.into (I : LateN p x y a b a' b' a2 b2 f g) (no : ¬(5591 ≤ p ∧ p < 5620)) (cx : x1 = x) (cy : y1 = y)
    (hq : (q = 5454 ∧ (p = 5453 ∧ A = 0 ∧ B = 0 ∨ p = 5871 ∧ A = a2 ∧ B = b2)) ∨
      ((q = 5460 ∧ (p = 5456 ∨ p = 5459) ∨ q = 5474 ∧ (p = 5472 ∨ p = 5473) ∨ q = 5483 ∧ (p = 5481 ∨ p = 5482) ∨ q = 5509 ∧ (p = 5490 ∨ p = 5508)) ∧ A = a ∧ B = b) ∨
      (q = 5514 ∧ (p = 5479 ∧ F = 1 ∨ p = 5513 ∧ F = 0) ∧ A = a ∧ B = b) ∨
      (q = 5582 ∧ p = 5581 ∧ A = a ∧ B = b ∧ A' = a ∧ B' = b) ∨ (q = 5582 ∧ p = 5805) ∨
      (q = 5590 ∧ (p = 5588 ∨ p = 5589) ∧ A = a ∧ B = b ∧ A' = a' ∧ B' = b') ∨ (q = 5615 ∧ (p = 5597 ∨ p = 5614)) ∨
      (q = 5620 ∧ (p = 5586 ∧ G = 1 ∧ A = a ∧ B = b ∧ A' = a' ∧ B' = b' ∨ p = 5619)) ∨
      (q = 5806 ∧ (p = 5578 ∧ f ≠ 0 ∧ A2 = a ∧ B2 = b ∨ p = 5804 ∧ A2 = AluOp.apply (.xor 32) [a', 1] ∧ B2 = AluOp.apply (.xor 32) [b', a']))) : LateN q x1 y1 A B A' B' A2 B2 F G := by
  subst cx cy
  rcases hq with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨h, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h, rfl, rfl, rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | rfl⟩ | ⟨rfl, ⟨rfl, h, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := I.none_ rfl
    subst h1 h2
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_, ?_, by decide, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩ <;> intro h <;> omega
  · have h1 := I.over (by decide); have h2 := I.next (by decide)
    refine ⟨?_, fun _ => h1, ?_, ?_, ?_, ?_, by decide, ?_, fun _ => h2, ?_, ?_, ?_⟩ <;> intro h <;> omega
  · have hr : (q = 5509 ∧ 5487 ≤ p ∧ p < 5514) ∨ (5454 < q ∧ q < 5487 ∧ 5454 ≤ p ∧ p < 5487) := by omega
    clear h
    rcases hr with ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · have h3 := I.picked ⟨h1, h2⟩; have h4 := I.head ⟨by omega, by omega⟩
      refine ⟨?_, ?_, fun _ => h3, ?_, ?_, ?_, by decide, ?_, fun _ => h4, ?_, ?_, ?_⟩ <;> intro h <;> omega
    · have h5 := I.same ⟨h3, h4⟩; have h6 := I.head ⟨by omega, by omega⟩
      refine ⟨?_, fun _ => h5, ?_, ?_, ?_, ?_, by omega, ?_, fun _ => h6, ?_, ?_, ?_⟩ <;> intro h <;> omega
  · have h1 := I.same (by decide); have h2 := I.head (by decide)
    refine ⟨?_, ?_, ?_, fun _ => .inr ⟨rfl, h1⟩, ?_, ?_, by decide, ?_, fun _ => h2, ?_, ?_, ?_⟩ <;> intro h <;> omega
  · have h1 := I.picked (by decide); have h2 := I.head (by decide)
    refine ⟨?_, ?_, ?_, fun _ => .inl ⟨rfl, h1⟩, ?_, ?_, by decide, ?_, fun _ => h2, ?_, ?_, ?_⟩ <;> intro h <;> omega
  · have h1 := I.busy (by decide); have h2 := I.head (by decide)
    refine ⟨?_, ?_, ?_, ?_, fun _ => h1, ?_, by decide, ?_, fun _ => h2, fun _ => h2, ?_, ?_⟩ <;> intro h <;> omega
  · exact (I.no5805 rfl).elim
  · have h1 := I.busy ⟨by omega, by omega⟩; have h2 := I.head ⟨by omega, by omega⟩; have h3 := I.turn ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_, ?_, fun _ => h1, ?_, by decide, ?_, fun _ => h2, fun _ => h3, ?_, ?_⟩ <;> intro h <;> omega
  · exact absurd (by omega) no
  · have h1 := I.busy (by decide); have h2 := I.head (by decide); have h3 := I.turn (by decide)
    refine ⟨?_, ?_, ?_, ?_, fun _ => h1, ?_, by decide, fun _ => rfl, fun _ => h2, fun _ => h3, ?_, ?_⟩ <;> intro h <;> omega
  · exact absurd (by decide) no
  · have h2 := I.head (by decide)
    have h1 : x1 = y1 := by rcases I.flag (by decide) with h1 | h1; exact absurd h1.1 h; exact h1.2
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => h1, by decide, ?_, ?_, ?_, ?_, fun _ => h2⟩ <;> intro h <;> omega
  · have h1 := I.over (by decide); obtain ⟨h2, h3, h4⟩ := I.last (by decide)
    have h5 := xor_turn' (y1 - 1)
    rw [h3, h4]
    rw [Nat.sub_add_cancel h2] at h5
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => h1, by decide, ?_, ?_, ?_, ?_, fun _ => ⟨h5.2, h5.1⟩⟩ <;> intro h <;> omega
end

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
/-- So of thread `t`. -/
def LateIs (W : World k d C) (t : Thread k) (i : Nat) : Prop :=
  LateN (W.pc t i) (cnt (W.st t) 5486 i) (trnL W t i) (W.ρ t i 160417) (W.ρ t i 160418) (W.ρ t i 162016) (W.ρ t i 162017) (W.ρ t i 163040) (W.ρ t i 163041) (W.ρ t i 161697) (W.ρ t i 162720)

namespace World
theorem late_is {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → LateIs W t i := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro _ _
    have h0 : W.pc t 0 = 0 := T.pc0
    unfold LateIs; rw [h0]
    constructor <;> intro h <;> omega
  | succ i ih =>
    intro hi hp
    have hi : i < (W.runs t).length := hi
    have I := ih hi.le (hp.mono (Nat.le_succ i))
    unfold LateIs at I ⊢
    obtain ⟨p, hpc⟩ : ∃ p, W.pc t i = p := ⟨_, rfl⟩
    obtain ⟨q, hqc⟩ : ∃ q, W.pc t (i + 1) = q := ⟨_, rfl⟩
    rw [hpc] at I; rw [hqc]
    -- outside the loop
    by_cases hq5453 : q = 5453
    · subst hq5453
      have z1 := T.pot z54 (i := i + 1) hi (a := 0) (by rw [show (W.st t (i + 1)).pc = 5453 from hqc]; decide) (by rw [show (W.st t (i + 1)).pc = 5453 from hqc]; decide)
      have z2 := T.pot z58 (i := i + 1) hi (a := 0) (by rw [show (W.st t (i + 1)).pc = 5453 from hqc]; decide) (by rw [show (W.st t (i + 1)).pc = 5453 from hqc]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z1 z2
      refine ⟨fun _ => ⟨by omega, by unfold trnL; omega⟩, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega
    by_cases hin : 5454 ≤ q ∧ q < 5872
    swap
    · refine ⟨fun h => (hq5453 h).elim, ?_, ?_, ?_, ?_, ?_, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega
    have hql : q < len := by unfold len; omega
    have c1 : p = 5486 ∧ cnt (W.st t) 5486 (i + 1) = cnt (W.st t) 5486 i + 1 ∨ p ≠ 5486 ∧ cnt (W.st t) 5486 (i + 1) = cnt (W.st t) 5486 i := by
      by_cases h : p = 5486
      · exact .inl ⟨h, by simp only [cnt]; rw [show (W.st t i).pc = p from hpc, ite_eq_left h]⟩
      · exact .inr ⟨h, by simp only [cnt]; rw [show (W.st t i).pc = p from hpc, ite_eq_right h, Nat.add_zero]⟩
    have c2 : p = 5801 ∧ trnL W t (i + 1) = trnL W t i + 1 ∨ p ≠ 5801 ∧ trnL W t (i + 1) = trnL W t i := by
      unfold trnL
      by_cases h : p = 5801
      · exact .inl ⟨h, by simp only [cnt]; rw [show (W.st t i).pc = p from hpc, ite_eq_left h]⟩
      · exact .inr ⟨h, by simp only [cnt]; rw [show (W.st t i).pc = p from hpc, ite_eq_right h, Nat.add_zero]⟩
    have keep : ∀ {v H : Nat}, (v, H) ∈ lateV → q ≠ H → W.ρ t (i + 1) v = W.ρ t i v := fun {v H} hv hne => by
      by_contra hc
      exact hne (hqc.symm.trans (head_change W hi ((by decide : ∀ x ∈ lateV, 100000 ≤ x.1) _ hv) (List.all_eq_true.1 lateV_ok _ hv) hc))
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := late_br
    -- the two branches that the flags decide
    have f1 : p = 5578 → q ≠ 5806 → W.ρ t i 161697 = 0 := fun h1 h2 => (took_br hi (hpc.trans h1) b1 b2).2 (by rw [hqc]; exact h2)
    have f1' : p = 5578 → q ≠ 5579 → W.ρ t i 161697 ≠ 0 := fun h1 h2 => (took_br hi (hpc.trans h1) b1 b2).1 (by rw [hqc]; exact h2)
    have f2 : p = 5804 → q ≠ 5806 → W.ρ t i 162720 = 0 := fun h1 h2 => (took_br hi (hpc.trans h1) b3 b4).2 (by rw [hqc]; exact h2)
    obtain ⟨g1, g2⟩ := T.came hi (by rw [show (W.st t (i + 1)).pc = q from hqc]; exact hql)
    rw [show (W.st t (i + 1)).pc = q from hqc, show (W.st t i).pc = p from hpc] at g2
    have g3 := List.all_eq_true.1 lateH_ok.2 (q - 5454) (List.mem_range.2 (by omega))
    rw [show 5454 + (q - 5454) = q by omega, Bool.or_eq_true, Option.isNone_iff_eq_none] at g3
    cases hc : cutOf q with
    | none =>
      rw [hc] at g2
      have hq : q = p + 1 := by have := List.mem_singleton.1 g2; omega
      have hh : ∀ H ∈ [5454, 5460, 5474, 5483, 5509, 5514, 5582, 5590, 5615, 5620, 5806], q ≠ H := fun H hH he => by
        have := (by decide +kernel : ∀ H ∈ [5454, 5460, 5474, 5483, 5509, 5514, 5582, 5590, 5615, 5620, 5806], (cutOf H).isSome = true) H hH
        rw [← he, hc] at this; cases this
      subst hq
      exact I.on hh hin c1 c2 ⟨keep (H := 5454) (by decide) (hh _ (by decide)), keep (H := 5454) (by decide) (hh _ (by decide)), keep (H := 5582) (by decide) (hh _ (by decide)), keep (H := 5582) (by decide) (hh _ (by decide)),
        keep (H := 5806) (by decide) (hh _ (by decide)), keep (H := 5806) (by decide) (hh _ (by decide)), keep (H := 5514) (by decide) (hh _ (by decide)), keep (H := 5620) (by decide) (hh _ (by decide))⟩ (fun h => f1 h (hh _ (by decide))) (fun h => f2 h (hh _ (by decide)))
    | some B0 =>
      rw [hc] at g2 g3
      obtain ⟨x, hx, h1⟩ := List.any_eq_true.1 (g3.resolve_left (by simp))
      rw [Nat.beq_eq] at h1
      have h2 := List.all_eq_true.1 lateH_ok.1 x hx
      rw [Bool.and_eq_true, decide_eq_true_eq] at h2
      have h3 : p ∈ x.2 := by rw [← h2.1, ← h1]; exact g2
      clear g1 g2 g3 h2 hc
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := late_edgeA
      obtain ⟨⟨a5, a6⟩, a7, a8⟩ := late_edgeB
      obtain ⟨a9, a10, a11⟩ := late_edgeC
      obtain ⟨a12, a13⟩ := late_edgeD
      have go : ∀ {p' q' v : Nat} {u : Term}, (v, some u) ∈ edge p' q' → u.avoids (ans p' 0) (ans p' 8) = true → p = p' → q = q' → W.ρ t (i + 1) v = u.eval (W.ρ t i) := fun h1 h2 h3 h4 => edge_far W hi (hpc.trans h3) (hqc.trans h4) rfl h1 h2
      have hx' : (q = 5454 ∧ (p = 5453 ∨ p = 5871)) ∨ (q = 5460 ∧ (p = 5456 ∨ p = 5459)) ∨ (q = 5474 ∧ (p = 5472 ∨ p = 5473)) ∨ (q = 5483 ∧ (p = 5481 ∨ p = 5482)) ∨ (q = 5509 ∧ (p = 5490 ∨ p = 5508)) ∨ (q = 5514 ∧ (p = 5479 ∨ p = 5513)) ∨ (q = 5582 ∧ (p = 5581 ∨ p = 5805)) ∨
          (q = 5590 ∧ (p = 5588 ∨ p = 5589)) ∨ (q = 5615 ∧ (p = 5597 ∨ p = 5614)) ∨ (q = 5620 ∧ (p = 5586 ∨ p = 5619)) ∨ (q = 5806 ∧ (p = 5578 ∨ p = 5804)) := by
        obtain ⟨H, L⟩ := x
        simp only [lateH, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        simp only at h1 h3
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 <;> simp [h1, h3]
      have hne : p ≠ 5486 ∧ p ≠ 5801 := by clear * - hx'; omega
      refine I.into (by rw [← hpc]; exact (late_done i hi.le (hp.mono (Nat.le_succ i))).2.2) (c1.resolve_left fun h => hne.1 h.1).2 (c2.resolve_left fun h => hne.2 h.1).2 ?_
      have K1 := fun h => And.intro (keep (v := 160417) (H := 5454) (by decide) h) (keep (v := 160418) (H := 5454) (by decide) h)
      have K2 := fun h => And.intro (keep (v := 162016) (H := 5582) (by decide) h) (keep (v := 162017) (H := 5582) (by decide) h)
      clear c1 c2 I
      rcases hx' with ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · exact .inl ⟨h, .inl ⟨h', go a1 rfl h' h, go a2 rfl h' h⟩⟩
      · exact .inl ⟨h, .inr ⟨h', go a3 (by decide) h' h, go a4 (by decide) h' h⟩⟩
      · exact .inr (.inl ⟨.inl ⟨h, h'⟩, K1 (by rw [h]; decide)⟩)
      · exact .inr (.inl ⟨.inr (.inl ⟨h, h'⟩), K1 (by rw [h]; decide)⟩)
      · exact .inr (.inl ⟨.inr (.inr (.inl ⟨h, h'⟩)), K1 (by rw [h]; decide)⟩)
      · exact .inr (.inl ⟨.inr (.inr (.inr ⟨h, h'⟩)), K1 (by rw [h]; decide)⟩)
      · exact .inr (.inr (.inl ⟨h, .inl ⟨h', go a5 rfl h' h⟩, K1 (by rw [h]; decide)⟩))
      · exact .inr (.inr (.inl ⟨h, .inr ⟨h', go a6 rfl h' h⟩, K1 (by rw [h]; decide)⟩))
      · exact .inr (.inr (.inr (.inl ⟨h, h', (K1 (by rw [h]; decide)).1, (K1 (by rw [h]; decide)).2, by rw [go a7 (by decide) h' h]; simp only [Term.eval, op_mov], go a8 (by decide) h' h⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨h, h'⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, h', (K1 (by rw [h]; decide)).1, (K1 (by rw [h]; decide)).2, K2 (by rw [h]; decide)⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, h'⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, .inl ⟨h', go a9 rfl h' h, (K1 (by rw [h]; decide)).1, (K1 (by rw [h]; decide)).2, K2 (by rw [h]; decide)⟩⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, .inr h'⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, .inl ⟨h', f1' h' (by rw [h]; decide), go a10 (by decide) h' h, go a11 (by decide) h' h⟩⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, .inr ⟨h', go a12 (by decide) h' h, go a13 (by decide) h' h⟩⟩)))))))
end World
end Lachesis.MegaMoe
