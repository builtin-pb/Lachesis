import Kernels.MegaMoeEightGpus.CellsSafe
import Kernels.MegaMoeEightGpus.CellsG
import Kernels.MegaMoeEightGpus.CellsT
import Kernels.MegaMoeEightGpus.LoadS
import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.OwnFoot
import Kernels.MegaMoeEightGpus.FineT

/-! # Tensor Memory is safe -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- Where a scheduler tells the end no counter has any left, so the pair's other lane has told all its tasks in turns before. -/
theorem late (S : Sums W) {c c' n n' y : Nat} (h : W.Posted c n 0 0) (h' : W.Posted c' n' 0 y) (hy : y ≠ 0) (hc : ld c = ld c') : n' < n := by
  obtain ⟨u, i, h⟩ := h
  obtain ⟨v, j, h'⟩ := h'
  have hm := pair_lane h h' hc
  by_contra hcon
  obtain ⟨-, T, a1, a2, a3⟩ := told_is S h
  obtain ⟨-, T', b1, b2, b3⟩ := told_is S h'
  rcases b3 with ⟨-, b3⟩ | ⟨kd, b, s, b3⟩
  · exact hy (b2.trans (b3 0 (by decide)))
  rcases a3 with ⟨a3, -⟩ | ⟨kd', b', s', a3⟩
  swap
  · have := a3.words.kind
    exact absurd (this.symm.trans a2.symm) (by have := a3.is_.kinds; omega)
  obtain ⟨hi, hp, -, -, -, hn, -⟩ := h
  obtain ⟨hj, hp', -, -, -, hn', -⟩ := h'
  obtain ⟨l, h1, h2⟩ := b3.got
  have hl : (W.won v j).length = n' + 1 := by rw [h1, List.length_append, h2, hn']; rfl
  have hl' : (W.won u i).length = n := a3.count.trans hn
  rcases Nat.le_total (W.st u i).meets (W.st v j).meets with h3 | h3
  · -- the ticket that ended the loop would be in the other's list
    have hh : home u = home v := by unfold home; rw [hm.1]
    have hf := b3.fresh
    have go : ∀ {m two : _}, m = loopOf kd → two = decide (kd ≠ 3) → (∃ x ∈ W.tickets u m i, x.1 = two ∧ Bad (blksOf k C m) (home u) x) → False := fun {m two} e1 e2 ⟨x, a1, a2, a3⟩ => by
      subst e1
      exact hf x ((tickets_order hm hi.le hj.le hp hp' h3).subset a1) (a2.trans e2) (by rw [← hh]; exact a3)
    obtain ⟨o0, o1, o2⟩ := a3.out
    rcases b3.at_ with ⟨rfl, -⟩ | ⟨h4, -⟩ | ⟨rfl, -⟩
    · exact go (m := 0) (two := false) rfl rfl o0.spoilt
    · rcases h4 with rfl | rfl <;> exact go (m := 1) (two := true) rfl rfl o1.spoilt
    · exact go (m := 2) (two := true) rfl rfl o2.spoilt
  · have := won_le ⟨hm.1.symm, hm.2.symm⟩ hj.le hi.le hp' hp h3
    omega

/-- What the other parts show of the tasks and of the stages, as Tensor Memory needs it; `num`: what is read of the stages' scales is a number. -/
theorem lent (S : Sums W) (N : Counted W.X) (num : ∀ {c o : Nat} {e w : W.E}, 219136 ≤ o → o < 228352 → W.H.rf w (sm k c o) e → ¬W.H.IsInit e → W.H.obj e = false → ∃ n, W.H.wv w = .num n) : Lent W where
  late := late S
  one := fun h h0 h' h0' hs h1 h2 => scale_one S (told_all S N) h h0 h' h0' hs h1 (by omega)
  numb := num

/-- Of all lines only the allocation and line 3253 are at the word that says where the column is. -/
theorem col_all (S : Sums W) (N : Counted W.X) : ColLines W := fun {e c o} hl hi hm h1 h2 => by
  have TN : ToldAll W := told_all S N
  rcases shut TN (lo := 229760) (hi := 229764) (Ls := [146, 3253]) (fun p hp => (shutL_iff.1 (col_lines hp)).imp_right fun h => ⟨_, fun _ _ h => h, h⟩) (by decide) (by decide) hl hi hm h1 h2 with h | ⟨i0, b, g1, g2⟩
  · exact h
  · exfalso
    have hb : sm k c o ∈ b.fp := by rw [sm_def] at hl ⊢; haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .byte smem (some (c, none)) o) nofun; exact (in_unit g1).1 hl
    obtain ⟨t, i, y, f1, f2, f3, -, f5 | f5⟩ := feeds TN g1 g2 hb
    · obtain ⟨-, -, -, ls, r, w, u0, a1, a2, a3, -, a5⟩ := out_events TN f5 f1
      rcases a5 g1 with rfl | rfl
      · rw [a1] at g1; cases g1
        obtain ⟨o', b1, -, b2⟩ := a3 _ hb
        obtain ⟨-, rfl⟩ := sm_inj b1
        have := W.wp_lt t
        unfold rowAt at b2; omega
      · rw [a2] at g1; cases g1; cases g2
    · omega

/-- **Tensor Memory is safe**: the word that says where its column is, its cells, its allocator, and the byte by which a pair hands its column over. -/
theorem tensor_safe (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (S : Sums W) (N : Counted W.X) (B : FedNums W) :
    SafeSm W 229760 229764 ∧ (∀ c < 148, ∀ x < 128, ∀ y < 512, Safe W (k.own (.cell c x y))) ∧ (∀ c < 148, Safe W (k.own (.alloc c 2))) ∧ ∀ c < 148, Safe W (k.own (.hand c)) :=
  ⟨fun _ _ h1 h2 => column_safe (col_all S N) h1 h2, fun _ hc _ hx' _ hy => cells_safe S N (lent S N fun h1 h2 hr hi _ => scale_num S (told_all S N) B (by omega) h2 hr hi) hx ok hc hx' hy, alloc_hand hx ok⟩
end World
end Lachesis.MegaMoeEightGpus
