import Kernels.GatedDelta.TruthPass

/-! # The output's map is seeded before it is edited or read -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {n i j : Nat} {r : Rec}

/-- Whether the block has no task, as the output warp asks twice. -/
def idle (k : KLaunch) (t : Thread k) : Nat := AluOp.apply (.setp .le 32 true) [(k.arg 23).field 0 4, t.1.val]

theorem out_block (hn : n ≤ (H.runs t).length) : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(6428, 6457)] (H.st t i).pc = true → (H.st t i).regs 7308 = some t.1.val := by
  have T := H.st_tape t
  have G := (Known.nil (H := H) (t := t) (n := n)).own hn 1 t.1.val rfl rfl (by decide +kernel)
  intro i g1 g2 g3
  exact T.hold H.setup (I := [(6428, 6457)]) (X := [(6427, 6428)]) (by decide +kernel) [7308] [] (by decide +kernel) hn (fun f => f 7308 = some t.1.val)
      (fun h h1 => (h 7308 (by simp)).trans h1) (fun h => by simp [inS] at h)
      (fun {i r} hi hr hx => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        have hc := T.fetch H.setup hr
        rw [hx.1] at hc
        have hs := G.get hi.le hx.1 1 rfl (by decide +kernel)
        exact alu_step (o := .mov) (xs := [.reg 1]) (ns := [t.1.val]) (by rw [hx.1]; exact hc) rfl rfl (by simp [TState.val, hs]) (T.next hr)) (fun _ _ h => by cases h) g1 g2 g3

theorem known_idle (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n [(7334, idle k t), (7309, idle k t)] := by
  have T := H.st_tape t
  have G := ((Known.nil (H := H) (t := t) (n := n)).par hn past 6426 0 (x := 7307) rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 6451 0 (x := 7333) rfl (by decide +kernel) rfl (by decide +kernel)
  have one : ∀ {K : Regs} {x p y : Nat}, H.Known t n K → line p = (none, .alu (.setp .le 32 true) x [.reg y, .reg 7308]) → defsOf x = [p] → inS [(6428, 6457)] p = true → (y = 7307 ∨ y = 7333) → inS (spanOf y) p = true →
      (Nat.blt x regs && !inS (spanOf x) 0 && Nat.blt p Site.length) = true → H.Known t n ((x, idle k t) :: K) := by
    intro K x p y hK hl hd hp hy hs side
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at side
    refine hK.add hn x _ side.1.1 (.inl side.1.2) fun {i r} hi hr h => ?_
    rw [hd, List.mem_singleton] at h
    have hc := T.fetch H.setup hr
    have hlt := T.lt H.setup hr
    rw [h, hl] at hc
    have h1 := out_block hn hi.le hlt (by rw [h]; exact hp)
    have h2 : (H.st t i).regs y = some ((k.arg 23).field 0 4) := by
      rcases hy with rfl | rfl
      · exact G.get hi.le h 7307 rfl (by rw [Bool.and_eq_true]; exact ⟨side.2, hs⟩)
      · exact G.get hi.le h 7333 rfl (by rw [Bool.and_eq_true]; exact ⟨side.2, hs⟩)
    exact alu_step (by rw [h]; exact hc) rfl rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h1, h2]; rfl) (T.next hr)
  exact one (one .nil (p := 6428) rfl (by decide +kernel) rfl (.inl rfl) (by decide +kernel) (by decide +kernel)) (p := 6452) rfl (by decide +kernel) rfl (.inr rfl) (by decide +kernel) (by decide +kernel)

/-- **Where the output's lines work, the elected lane has passed the seeds.** -/
theorem out_seeded (hL : leads k t) (hi : i ≤ (H.runs t).length) (past : H.Past t i) (well : H.Well t i) (hlt : (H.st t i).pc < Site.length) (hp : inS [(6458, 7515)] (H.st t i).pc = true) :
    idle k t = 0 ∧ ∃ s, s + 17 ≤ i ∧ ∀ m < 16, (H.st t (s + 1 + m)).pc = 6434 + m := by
  have T := H.st_tape t
  have K := known_idle hi past
  obtain ⟨s1, h1, h2, -⟩ := since (H := H) (t := t) (I := [(6458, 7515)]) (X := [(6457, 6458)]) (by decide +kernel) (by decide) hi hlt hp
  simp only [List.mem_singleton, Prod.mk.injEq] at h2
  have hr1 := List.getElem?_eq_getElem (l := H.runs t) (i := s1) (by omega)
  have z : idle k t = 0 := by
    have := (branch hr1 h2.1 rfl (K.get h1.le h2.1 7334 rfl (by decide +kernel))).1
    rw [h2.2] at this
    by_contra h; simp [h] at this
  refine ⟨z, ?_⟩
  obtain ⟨s2, h3, h4, -⟩ := since (H := H) (t := t) (I := [(6450, 6457)]) (X := [(6449, 6450), (6433, 6451)]) (by decide +kernel) (by decide) (i := s1) (by omega) (T.lt H.setup hr1) (by rw [h2.1]; rfl)
  have hr2 := List.getElem?_eq_getElem (l := H.runs t) (i := s2) (by omega)
  have h4 : (H.st t s2).pc = 6449 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h4
    rcases h4 with h4 | h4
    · exact h4.1
    · have := (branch hr2 h4.1 rfl (K.get (by omega) h4.1 7309 rfl (by decide +kernel))).1
      rw [h4.2, z] at this; simp at this
  obtain ⟨s3, h5, h6, h7⟩ := since (H := H) (t := t) (I := [(6434, 6449)]) (X := [(6433, 6434)]) (by decide +kernel) (by decide) (i := s2) (by omega) (T.lt H.setup hr2) (by rw [h4]; rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h6
  have E := known_led hi well hL 6434 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w := walk (H := H) (t := t) h6.2 h5 h4 fun j h8 h9 h10 h11 => by
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    by_cases h12 : (H.st t j).pc = 6436
    · exact falls hr h12 rfl (E.get (by omega) h12 _ (by simp) (by decide +kernel))
    · refine T.on' H.setup hr ?_ (T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := j + 1) (by omega)))
      have : ∀ p, 6434 ≤ p → p < 6449 → p ≠ 6436 → plain (line p).2 = true := by
        intro p a b c
        have : (List.range 15).all (fun m => Nat.beq m 2 || plain (line (6434 + m)).2) = true := by decide +kernel
        have := List.all_eq_true.1 this (p - 6434) (List.mem_range.2 (by omega))
        rw [Bool.or_eq_true, Nat.beq_eq] at this
        have := this.resolve_left (by omega)
        rwa [show 6434 + (p - 6434) = p by omega] at this
      exact this _ h10 h11 h12
  have := w 15 (by omega)
  exact ⟨s3, by omega, fun m hm => (w m (by omega)).2⟩

end History
end Lachesis.GatedDelta
