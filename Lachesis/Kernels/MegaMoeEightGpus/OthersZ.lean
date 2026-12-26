import Kernels.MegaMoeEightGpus.OthersR
import Kernels.MegaMoeEightGpus.OthersP
import Kernels.MegaMoeEightGpus.LackA
import Kernels.MegaMoeEightGpus.OwnFull
import Kernels.MegaMoeEightGpus.Places2

/-! # Nobody halts at the wait for its own warp's copies -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem syncZ : ∀ K ∈ [777, 6361], together K = true ∧ (line K).2.mask.isSome ∧ waitK (line K).2 = false := by decide +kernel

theorem line650 : line 650 = (some (492, true), .bra 659) ∧ look (bankAt 650) 492 = some (.binary (.setp .lt 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5100) (.var 106403)) (.lit 192) (.binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912)))) (.lit 122880)) := by decide +kernel

namespace World
/-- **Nobody halts at a barrier that its warp uses alone** in a phase after one that is full, if the next is not. -/
theorem no_lone (S : W.Stopped) {c o m : Nat} {P : Rota Unit W.E} {z : W.E} (L : Lone W c o P z) {v0 v1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨mb k c o, .read (.strong .relaxed .cta) (.test (.parity ((m + 1) % 2 == 0))) v0⟩], [.acc ⟨mb k c o, .read (.strong .acquire .cta) (.wait (.parity ((m + 1) % 2 == 0))) v1⟩]], []⟩)
    (full : P.Filled () m) (next : ¬P.Filled () (m + 1)) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hno⟩
  obtain ⟨q, hq⟩ := h.at_
  have hq := (own_of hr).1 hq
  have hb := h.blocks
  obtain rfl : a = ⟨mb k c o, .read (.strong .acquire .cta) (.wait (.parity ((m + 1) % 2 == 0))) v1⟩ := by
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
theorem query_there (h : W.Rests t i) {l : List Loc} {s s' : Strength Rd} {c c' : Cond} {v0 v1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨l, .read s (.test c) v0⟩], [.acc ⟨l, .read s' (.wait c') v1⟩]], []⟩) : ∃ e y, W.H.ev e = .own t (t, i) 0 y := by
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

theorem rest_valid (h : W.Rests t i) : ∃ hi : i < (W.runs t).length, W.Past t i ∧ Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  obtain ⟨j, a, h, hno⟩ := h
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  refine ⟨h.lt, h.past, ?_⟩
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem h.lt).symm.trans hr)
  exact hv

/-- **Nobody waits for ever for the row that its warp fetches.** -/
theorem no_pull (S : W.Stuck) (hpc : W.pc t i = 753) : ¬W.Rests t i := fun h => by
  obtain ⟨hi, hp, hv⟩ := rest_valid h
  obtain ⟨v0, v1, hrc⟩ := pull_wait hi hp hpc hv
  have hr := (List.getElem?_eq_getElem hi).trans (congrArg some hrc)
  obtain ⟨e, y, he⟩ := query_there h hr
  have hw : wp t < 4 := pull_warp hi hp (by omega)
  obtain ⟨z, L⟩ := pull_rules S.told hw he (by omega) rfl
  refine no_lone S.toStopped L hr (pull_filled S.told hi hp hpc) (fun hf => ?_) h
  obtain ⟨a, u, r, a1, x, i0, h1, h2, h3, h4, h5, -, h7⟩ := hf 0 (by change 0 < 1 + _; omega)
  obtain ⟨jr, y', h8⟩ := h7.hit.root
  have := h.ahead1 (u := u) ⟨Fin.ext h1, h2⟩ (syncZ 777 (by simp)) (ev_lt h8).le (past_of h8)
  have h5 : cnt (W.st u) 777 r = cnt (W.st t) 777 i + 1 := h5
  omega

/-- **Nobody waits for a used place of the ring to be free**: no place is used again (`place_lt`). -/
theorem no_658 (S : W.Stuck) (hpc : W.pc t i = 658) : ¬W.Rests t i := fun h => by
  have hi := Stands.lt (.inl h); have hp := Stands.past (.inl h)
  have h1 := (W.way t).passed1 (i := i) (p := 658) (q := 650) (r := 492) (u := 659) hi.le hpc (by decide) (by decide +kernel) (by decide) line650.1 line650.2 (by decide)
  have h2 := place_lt S.tot.toSums hi hp (show Turning (W.pc t i) by unfold Turning; omega)
  unfold World.place placeT at h2
  simp only [Term.eval, op_min, op_lt] at h1 h2
  split at h1
  · cases h1
  · omega
end World
end Lachesis.MegaMoeEightGpus
