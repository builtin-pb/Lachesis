import Kernels.MegaMoe.OthersR
import Kernels.MegaMoe.OthersH
import Kernels.MegaMoe.OwnSaid
import Kernels.MegaMoe.Places

/-! # Nobody halts at the wait for its own warp's copies -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem syncZ : syncLs [846] = true ∧ syncLs [5801] = true := by decide +kernel

namespace World
/-- A mate that has met its warp at line `K` more often than a halting thread would have heard it there. -/
theorem no_ahead (h : W.Halts t i j a) (hK : W.pc t i ≠ K) (hs : syncLs [K] = true) (hm : Mate t u) {e : W.E} {r jr : Nat} {y : Ev Loc} (he : W.H.ev e = .own u (u, r) jr y) (hc : W.H.tcgen05 e = false) : cnt (W.st u) K r ≤ cnt (W.st t) K i := by
  by_contra hlt
  have one : ∀ (st : Nat → State) (i : Nat), cntL [K] st i = cnt st K i := fun st i => by rw [cntL_head (by simp), cntL_none, Nat.add_zero]
  obtain ⟨i', a', j', y', -, g2, g3, g4, -⟩ := warp_heard (L := [K]) (n := cnt (W.st t) K i) hm hs he hc (by rw [one]; omega)
  have g2 : W.pc t i' = K := List.mem_singleton.1 g2
  rw [one] at g3
  rcases h.last g4 with h1 | ⟨h1, -⟩
  · have := (W.way t).cnt_mono (K := K) (show i' + 1 ≤ i from h1)
    simp only [cnt, show (W.st t i').pc = K from g2, ite_true] at this; omega
  · subst h1; exact hK g2

/-- **Nobody halts at a barrier that its warp uses alone** in a phase after one that is full, if the next is not. -/
theorem no_lone (S : W.Stopped) {c o m : Nat} {P : Rota Unit W.E} {z : W.E} (L : Lone W c o P z) {v0 v1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity ((m + 1) % 2 == 0))) v0⟩], [.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity ((m + 1) % 2 == 0))) v1⟩]], []⟩)
    (full : P.Filled () m) (next : ¬P.Filled () (m + 1)) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hno⟩
  obtain ⟨q, hq⟩ := h.at_
  have hq := (own_of hr).1 hq
  have hb := h.blocks
  obtain rfl : a = ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity ((m + 1) % 2 == 0))) v1⟩ := by
    match j, q, hq with
    | 0, 0, hq => simp at hq; subst hq; cases hb
    | 0, q + 1, hq => simp at hq
    | 1, 0, hq => simp at hq; exact hq.symm
    | 1, q + 1, hq => simp at hq
    | j + 2, _, hq => simp at hq
  obtain ⟨tz, iz, n, hz, -, -⟩ := L.zev
  obtain ⟨ps, hmd, -⟩ := L.mode 0
  rcases h.turn S L.rules L.word (by rw [hmd]; rfl) (fun l => by unfold Exec.In Exec.fp; rw [hz]; exact Iff.rfl) with ⟨m', h1, h2⟩ | h1
  · obtain rfl : m = m' := by omega
    exact h2 full
  · exact next h1

/-- An event of the record at such a wait, for a thread that halts there: its query. -/
theorem query_there (h : W.Rests t i) {x y : Ev Loc} {l : List Loc} {s s' : Strength Rd} {c c' : Cond} {v0 v1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨l, .read s (.test c) v0⟩], [.acc ⟨l, .read s' (.wait c') v1⟩]], []⟩) : ∃ e y, W.H.ev e = .own t (t, i) 0 y := by
  obtain ⟨j, a, h, hno⟩ := h
  obtain ⟨q, hq⟩ := h.at_
  have hq := (own_of hr).1 hq
  have hb := h.blocks
  have hj : 0 < j := by
    rcases j with _ | j
    · rcases q with _ | q <;> simp at hq
      subst hq; cases hb
    · omega
  obtain ⟨e, he⟩ := h.before (j' := 0) (m := 0) hj ((own_of hr).2 rfl)
  exact ⟨e, _, he⟩

theorem rest_valid (h : W.Rests t i) : ∃ hi : i < (W.runs t).length, W.Past t i ∧ Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  obtain ⟨j, a, h, hno⟩ := h
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  refine ⟨h.lt, h.past, ?_⟩
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem h.lt).symm.trans hr)
  exact hv

/-- **Nobody waits for ever for the rows that its warp fetches.** -/
theorem no_pull (S : W.Stopped) (hpc : W.pc t i ∈ [533, 551, 800, 819]) : ¬W.Rests t i := fun h => by
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  have TN := told_all_right W
  obtain ⟨v0, v1, hrc⟩ := pull_waits hi hp hpc hv
  have hr := (List.getElem?_eq_getElem hi).trans (congrArg some hrc)
  obtain ⟨e, y, he⟩ := query_there (x := .fail) (y := .fail) h hr
  have hw : wp t < 4 := pull_warp hi hp ((by decide : ∀ p ∈ [533, 551, 800, 819], 395 ≤ p ∧ p < 850) _ hpc)
  obtain ⟨z, L⟩ := pull_lone TN hw he ((by decide : ∀ p ∈ [533, 551, 800, 819], 242 ≤ p) _ hpc) rfl
  refine no_lone S L hr (pull_full TN hi hp hpc) (fun hf => ?_) h
  obtain ⟨a, u, r, a1, x, i0, h1, h2, h3, h4, h5, -, h7⟩ := hf 0 (by change 0 < 1 + _; omega)
  obtain ⟨jr, y', h8⟩ := h7.hit.root
  obtain ⟨j0, a0, hh, -⟩ := h
  have := no_ahead (K := 846) hh ((by decide : ∀ p ∈ [533, 551, 800, 819], p ≠ 846) _ hpc) syncZ.1 ⟨Fin.ext h1.symm, h2.symm⟩ h8 h7.plain
  have h5 : cnt (W.st u) 846 r = cnt (W.st t) 846 i + 1 := h5
  omega

/-- **Nobody waits for ever for the results that its warp brings back.** -/
theorem no_5626 (S : W.Stopped) (hpc : W.pc t i = 5626) : ¬W.Rests t i := fun h => by
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  have TN := told_all_right W
  obtain ⟨hw, v0, v1, hrc⟩ := last_waits hi hp hpc hv
  have hr := (List.getElem?_eq_getElem hi).trans (congrArg some hrc)
  obtain ⟨e, y, he⟩ := query_there (x := .fail) (y := .fail) h hr
  have h16 := W.wp_lt t
  obtain ⟨z, L⟩ := last_lone (i := 2 * (wp t - 8) + trnL W t i % 2) TN (by omega) he (by rw [hpc]; decide) rfl
  refine no_lone S L hr (last_full TN hi hp hpc) (fun hf => ?_) h
  obtain ⟨a, u, r, a1, x, i0, h1, h2, h3, h4, h5, -, h7⟩ := hf 0 (by change 0 < 1 + _; omega)
  obtain ⟨jr, y', h8⟩ := h7.hit.root
  obtain ⟨j0, a0, hh, -⟩ := h
  have := no_ahead (K := 5801) hh (by rw [hpc]; decide) syncZ.2 ⟨Fin.ext h1.symm, by omega⟩ h8 h7.plain
  have h5 : cnt (W.st u) 5801 r = 2 * (cnt (W.st t) 5801 i / 2 + 1) + (2 * (wp t - 8) + cnt (W.st t) 5801 i % 2) % 2 := h5
  omega
end World
end Lachesis.MegaMoe
