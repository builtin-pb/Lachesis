import Kernels.MegaMoeEightGpus.OthersV
import Kernels.MegaMoeEightGpus.OutAddr
import Kernels.MegaMoeEightGpus.FarewellSig

/-! # The waits for the ranks' last words: that the products are there, and that all are done -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Run

/-- As `Lone.back_there`, of a rank that does nothing in a later call, though its first block may have signalled its leave. -/
theorem Run.Lone.back_still {S : Launches} {C : Calls} {X : Run S C} (L : X.Lone) {j : Nat} {d s : Fin 8} (own : ∃ a, X.ranks.owes j d s a) (his : ∃ a, X.ranks.done j s d a) (still : ∀ i y, j < i → ¬X.Act i d y) {v : Val} (hv : X.Holding (words (.ready d s)) v) : v = .num 0 := by
  refine (L.kept.settled X.fin X.ha L.good (ω := .ready d s) (e := j) (fun b => by cases b; exacts [own, his]) ⟨true⟩ (fun n x hx _ => ?_) hv).trans ?_
  · by_contra hn
    rcases hx with ⟨i, rfl, hx⟩ | ⟨i, rfl, hx⟩
    · rcases hx with hx | hx | hx
      · obtain ⟨b, hs⟩ := (L.kept.mem_add X.fin).1 hx
        cases b
        · exact still i _ (by omega) hs.1
        · obtain ⟨e, p, hp, -⟩ := L.begun (.inl hs)
          obtain ⟨a, ha, -⟩ := (L.total hp).2 d
          exact still i _ (by omega) ha.1
      exacts [still i _ (by omega) hx.1, still i _ (by omega) hx.1]
    · exact hx.elim
  · show Val.num ((0 + ∑ b : Bool, if b = true then 1 else 2 ^ 64 - 1) % 2 ^ (8 * (words (.ready d s)).length)) = _
    rw [show (words (.ready d s)).length = 8 from word_length]; simp

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

namespace World
/-- A rank with a thread that halts does nothing in a later call. -/
theorem Halts.still (h : W.Halts t i j a) {n : Nat} {y : W.X.E} (hn : k.j < n) : ¬W.X.Act n W.me y := fun hy => by
  have e : Earlier (kernel k.j k.r) (kernel n k.r) := Run.earlier W.set.gpu hn
  obtain ⟨x, m, q, hx⟩ := Run.ended (t := (⟨k.κ, t⟩ : Threads k.S)) hy.of (by rw [show ((⟨k.κ, t⟩ : Threads k.S)).1.val = kernel k.j k.r from W.set.number]; exact e)
  exact h.no_exit hx

variable (S : W.Stuck) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)

/-- **Nobody halts at the wait for a rank's products**, once every rank has said that they are there. -/
theorem no_5857 (S : W.Stuck) (D : ∀ s, ∃ a, W.X.ranks.done k.j s W.me a) (hpc : W.pc t i = 5857) : ¬W.Rests t i := by
  rintro ⟨j, b, h, hno⟩
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨r, hr8, ha⟩ := fetch_at S.experts h.lt h.past hpc
  have ha : (W.st t i).val (env k t) (.disp 5204 64 0) = some (C.buffer k.r k.r + At.back r) := by rw [ha]; unfold At.back; congr 1; omega
  have hby := W.set.bytes_buf t (q := k.r) (o := At.back r) (w := 8) W.set.gpu (by unfold At.back At.size; omega) (by decide) (by decide) (by unfold At.back; omega)
  obtain ⟨c, u0, u1, rfl, hc⟩ := poll_rec hv hr ((congrArg line hpc).trans l5857) (y := 5207) (by simp) ha hby
  obtain ⟨-, v, hv, hne⟩ := h.poll hr
  rw [byte_words W W.set.gpu] at hv
  obtain rfl := S.lone.back_still (d := W.me) (s := ⟨r, hr8⟩) (owes_all S _) (D _) (fun i y hi => h.still hi) hv
  exact hne (hc 0 ((((W.st t i).set 5206 0)).set 5207 0) rfl (by simp [TState.set]))

/-- **Nobody halts at the ranks' barrier**, once every rank has signalled that it leaves. -/
theorem no_1082 (S : W.Stuck) (D : ∀ s, ∃ a, W.X.ranks.leave k.j s W.me a) (hpc : W.pc t i = 1082) : ¬W.Rests t i := by
  rintro ⟨j, b, h, hno⟩
  obtain ⟨-, -, c, u0, u1, hrec, -, hc⟩ := at1082 S.uses S.begins h.lt h.past hpc
  obtain ⟨-, v, hv, hne⟩ := h.poll ((List.getElem?_eq_getElem h.lt).trans (congrArg some hrec))
  rw [byte_words W W.set.gpu] at hv
  obtain rfl := S.lone.barrier_there (d := W.me) D (fun y => h.still (Nat.lt_succ_self _)) hv
  exact hne (by rw [hc _ (by split <;> decide), decide_eq_true rfl])
end World
end Lachesis.MegaMoeEightGpus
