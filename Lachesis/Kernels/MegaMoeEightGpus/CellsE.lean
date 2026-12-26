import Kernels.MegaMoeEightGpus.CellsB
import Kernels.MegaMoeEightGpus.StageR
import Kernels.MegaMoeEightGpus.Turn
import Kernels.MegaMoeEightGpus.Init

/-! # The allocation and the free are done once, the one before all that comes behind the opening, the other after all of its thread -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j j' c c' : Nat} {e e' f g : W.E} {b : Access Loc Empty .thread} {y : Ev Loc}

/-- The lines of the allocation and of the free are run by one warp each, and are not come back to. -/
theorem lines_once : ((List.range 32).all fun r => !(roleAt 146).testBit r || Nat.beq (r / 2) 3) = true ∧ ((List.range 32).all fun r => !(roleAt 5771).testBit r || Nat.beq (r / 2) 8) = true ∧ onceOk 7000 [146] [(147, 6503)] = true ∧ onceOk 7000 [5771] [(5772, 6483), (6486, 6487)] = true := by decide +kernel

namespace World
theorem visit_one {K : Nat} {S : List (Nat × Nat)} (ok : onceOk 7000 [K] S = true) (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = K) (h' : W.pc t j = K) : i = j := by
  have T := W.way t
  have h0 : ∀ {m}, m ≤ (W.runs t).length → cnt (W.st t) 7000 m = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [cnt]
      rw [ih (by omega), ite_eq_right]
      have := T.pc_lt (i := m) (by omega)
      intro h; rw [h] at this; exact absurd this (by decide)
  exact T.once_eq ok hi hj (List.mem_singleton.2 h) (List.mem_singleton.2 h') ((h0 hi.le).trans (h0 hj.le).symm)
theorem warp146 (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 146) : wp t = 3 := by
  have h := (fit hi.le hp (by omega)).2
  have hr : rk t < 2 := Nat.mod_lt _ (by decide)
  have hw : wp t < 16 := by have := W.set.tid t; change t.2.val / 32 < 16; omega
  have h1 := List.all_eq_true.1 lines_once.1 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [hpc] at h
  rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
  omega
theorem once146 (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = 146) (h' : W.pc t j = 146) : i = j := visit_one lines_once.2.2.1 hi hj h h'
/-- The first lane of warp 3 of the pair's block of rank `r`. -/
theorem lead_is (hw : wp t = 3) (hu : wp u = 3) (h0 : ln t = 0) (h0' : ln u = 0) (hc : ld t.1 = ld u.1) (hr : rk t = rk u) : t = u :=
  thr_ext (by unfold ld at hc; have : t.1.val % 2 = u.1.val % 2 := hr; omega) (hw.trans hu.symm) (h0.trans h0'.symm)
/-- One thread of a pair's block frees, once. -/
theorem free_lead (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5771) : wp t = 8 := by
  have h := (fit hi.le hp (by omega)).2
  have hr : rk t < 2 := Nat.mod_lt _ (by decide)
  have hw : wp t < 16 := by have := W.set.tid t; change t.2.val / 32 < 16; omega
  have h1 := List.all_eq_true.1 lines_once.2.1 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [hpc] at h
  rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
  omega
theorem once5771 (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = 5771) (h' : W.pc t j = 5771) : i = j := visit_one lines_once.2.2.2 hi hj h h'

/-- Two events of one stage of the allocation, neither at its warp's meeting, are one. -/
theorem alloc_once {b b' : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) (h' : W.H.ev e' = .own t (t, i) j (.acc b')) (hpc : W.pc t i = 146) (hb : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)]) (hb' : ∀ c w m n, b'.fp ≠ [k.own (.meet c w m n)]) : e = e' := by
  obtain ⟨name, hi, hnm⟩ := W.named
  obtain ⟨a, n, g1, g2, g3⟩ := Prog.own_name hnm h
  obtain ⟨a', n', g1', g2', g3'⟩ := Prog.own_name hnm h'
  cases g1; cases g1'
  obtain ⟨_, m, rc, hh, hr, -⟩ := own_pos h
  cases hh
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  obtain ⟨_, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev h (by simp) hr) hl ha hn
  have key : ∀ {n : Nat} {b : Access Loc Empty .thread}, (∀ c w m n, b.fp ≠ [k.own (.meet c w m n)]) → (rc.own[j]?).bind (·[n]?) = some (.acc b) → n = 0 := fun {n b} hb hx => by
    rcases meet_stages h1 hx with h3 | ⟨h3, h4⟩
    · rw [env_meet] at h3; exact absurd h3 (hb _ _ _ _)
    · obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨y, rfl⟩ := h2.one h5
      rcases n with _ | n
      · rfl
      · simp at h6
  have := key hb ((own_of hr).1 g3); have := key hb' ((own_of hr).1 g3')
  subst_vars
  exact hi (g2.trans g2'.symm)

/-- One event takes a pair's columns. -/
theorem grant_one {b b' : Nat} {v v' : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (grantA k c b v))) (h1 : W.pc t i = 146) (h2 : ln t = 0) (h3 : rk t = 0) (hc : ld t.1 = c) (h' : W.H.ev e' = .own u (u, i') 2 (.acc (grantA k c b' v'))) (h1' : W.pc u i' = 146) (h2' : ln u = 0) (h3' : rk u = 0) (hc' : ld u.1 = c) : e = e' := by
  obtain rfl := lead_is (warp146 (in_runs h) (past_of h) h1) (warp146 (in_runs h') (past_of h') h1') h2 h2' (hc.trans hc'.symm) (h3.trans h3'.symm)
  obtain rfl := once146 (in_runs h) (in_runs h') h1 h1'
  exact alloc_once h h' h1 (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
/-- And one frees each block's. -/
theorem free_one {x x' : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) 2 (.acc x)) (h1 : W.pc t i = 5771) (h2 : ln t = 0) (h' : W.H.ev e' = .own u (u, i') 2 (.acc x')) (h1' : W.pc u i' = 5771) (h2' : ln u = 0) (hc : t.1.val = u.1.val)
    (hx : (∃ c i v, x = freeA k c i v) ∧ (∃ c i v, x' = freeA k c i v) ∨ (∃ c a b, k.own (.cell c a b) ∈ x.fp) ∧ ∃ c a b, k.own (.cell c a b) ∈ x'.fp) : e = e' := by
  obtain rfl := thr_ext hc ((free_lead (in_runs h) (past_of h) h1).trans (free_lead (in_runs h') (past_of h') h1').symm) (h2.trans h2'.symm)
  obtain rfl := once5771 (in_runs h) (in_runs h') h1 h1'
  obtain ⟨name, hi, hnm⟩ := W.named
  obtain ⟨a, n, g1, g2, g3⟩ := Prog.own_name hnm h
  obtain ⟨a', n', g1', g2', g3'⟩ := Prog.own_name hnm h'
  cases g1; cases g1'
  obtain ⟨_, m, rc, hh, hr, -⟩ := own_pos h
  cases hh
  have k1 := (own_of hr).1 g3
  have k2 := (own_of hr).1 g3'
  obtain ⟨hl, ha, hn⟩ := at5771 hr h1
  obtain ⟨_, told, pick, rest, ok, h4, h5⟩ := dealloc_rest W.set (W.nx hr) (valid_of_ev h (by simp) hr) hl ha hn
  have key : ∀ {n : Nat} {x : Access Loc Empty .thread}, (rc.own[2]?).bind (·[n]?) = some (.acc x) → ((∃ c i v, x = freeA k c i v) → n = 0) ∧ ((∃ c a b, k.own (.cell c a b) ∈ x.fp) → n = 1) := fun {n x} h6 => by
    rcases meet_stages h4 h6 with h7 | ⟨-, h7⟩
    · rw [env_meet] at h7
      exact ⟨fun ⟨_, _, _, h⟩ => by (subst h; cases h7), fun ⟨_, _, _, h⟩ => by rw [h7] at h; cases List.mem_singleton.1 h⟩
    · cases h5 with
      | lane _ h _ => exact absurd h2 h
      | lead v0 v1 cs m _ hcs _ =>
        match n, h7 with
        | 0, h7 => cases h7; exact ⟨fun _ => rfl, fun ⟨_, _, _, h⟩ => by (cases List.mem_singleton.1 h)⟩
        | 1, h7 => cases h7; exact ⟨fun ⟨c, _, _, h⟩ => by (obtain ⟨_, -, _, -, h⟩ := (hcs (k.own (.alloc c 2))).1 (by rw [(Access.mk.inj h).1]; exact List.mem_singleton_self _); cases h), fun _ => rfl⟩
        | n + 2, h7 => simp at h7
  have : n = n' := by rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [exact ((key k1).1 h).trans ((key k2).1 h').symm; exact ((key k1).2 h).trans ((key k2).2 h').symm]
  subst this
  exact hi (g2.trans g2'.symm)

/-- The allocation comes before the last arrival of the opening. -/
theorem lt277 {i0 iu : Nat} (h0 : i0 < (W.runs u).length) (h1 : W.pc u i0 = 146) (h2 : W.pc u iu = 277) (h3 : iu < (W.runs u).length) : i0 < iu := by
  by_contra hc
  have h7 := (W.way u).pot clu_pot h0.le (a := 2) (by rw [show (W.st u i0).pc = 146 from h1]; decide) (by rw [show (W.st u i0).pc = 146 from h1]; decide)
  have h8 := (W.way u).pot clu_pot (i := iu) h3.le (a := 2) (by rw [show (W.st u iu).pc = 277 from h2]; decide) (by rw [show (W.st u iu).pc = 277 from h2]; decide)
  have h9 : iu ≠ i0 := fun e => by rw [e, h1] at h2; cases h2
  have h10 := weigh_mono (st := W.st u) (w := clus) (by decide) (i := iu + 1) (j := i0) (by omega)
  rw [weigh_succ, show (W.st u iu).pc = 277 from h2, show wt clus 277 = 1 by decide] at h10
  omega

/-- **What is done in the allocation comes before what any thread of the pair does behind the opening**: before its last wait there, which lies before. -/
theorem early (hg : W.H.ev g = .own u (u, i') j' (.acc b)) (h1 : W.pc u i' = 146) (he : W.H.ev e = .own t (t, i) j y) (h2 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld u.1 = ld t.1) :
    ∃ (q : W.E) (it : Nat) (v : Val), it < i ∧ W.H.ev q = .own t (t, it) 2 (.acc ⟨[k.own (.cround (ld t.1) 1)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) ∧ W.H.BaseCause g q := by
  obtain ⟨a, q, iu, it, v, v', h3, h4, -, h5, h6, -, h7⟩ := dawned he h2 hc
  exact ⟨q, it, v', h3, h6, (BaseCause.of_po_acc (po hg h5 (.inl (lt277 (in_runs hg) h1 h4 (in_runs h5)))) hg h5).path h7⟩

/-- What a thread did before comes before its step at an allocator. -/
theorem to_alloc (h : W.H.ev e = .own t (t, i) j y) (h' : W.H.ev f = .own t (t, i') j' (.acc b)) (hlt : i < i') (hy : W.H.tcgen05 e = false) (hb : W.H.allocator f = true) : W.H.BasePath e f :=
  CausalPo.base ⟨po h h' (.inl hlt), not_allocator hy, .inr (.inr (.inr hb))⟩

theorem grant_free (hg : W.H.ev g = .own u (u, i') j' (.acc b)) (h1 : W.pc u i' = 146) {b' : Access Loc Empty .thread} (hf : W.H.ev f = .own t (t, i) j (.acc b')) (h2 : W.pc t i = 5771) (hb : W.H.allocator f = true) (hc : ld u.1 = ld t.1) : W.H.BaseCause g f := by
  obtain ⟨q, it, v, h3, h4, h5⟩ := early hg h1 hf (by omega) hc
  exact h5.path (to_alloc h4 hf h3 (by simp [Exec.tcgen05, h4]) hb)
theorem free_alloc {a : Nat} {v : Val} {ls : List Loc} (h : W.H.ev f = .own t (t, i) j (.acc ⟨ls, .rmw .weak (.dealloc a 0 16) none v⟩)) : W.H.allocator f = true := by
  simp [Exec.allocator, Exec.tcgen05, h, Exec.acc?, Op.mapR]
end World
end Lachesis.MegaMoeEightGpus
