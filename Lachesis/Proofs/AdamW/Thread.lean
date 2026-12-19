import Proofs.AdamW.Parameters
import Proofs.AdamW.Tensors

/-!
# A bound and progress for every prefix

Each visit returns to its own header (PC 44 or 221) with the counter
advanced by 2048, or reaches the common exit at PC 393. The induction
measure is the number of visits left, independent of how many indices
in each visit are active for the thread.
-/

namespace Lachesis.Adam

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {P : StepOut Loc → Prop} {c : Nat} {s : State}

theorem initial_ok (hc : Contract ℓ d) (hd : Decoded d) :
    Holds (values ℓ t 0) (bank initial) (ℓ.env d t.1 t.2).start := by
  have regs := (ℓ.kenv d t.1 t.2).initial
  have hs := hd.2.2.1
  apply holds_bank
  intro z hz
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl
  all_goals
    refine ⟨_, ?_, fits_term.mpr rfl⟩
    simp only [Env.start, regs, hs]
  · exact congrArg some (Nat.mod_eq_of_lt (hc.cta t.1))
  · exact congrArg some (congrArg Prod.fst hc.block)
  · change some (t.2.val % ℓ.block.1) = some t.2.val
    rw [hc.block]
    exact congrArg some (Nat.mod_eq_of_lt (hc.tid t.2))

theorem header_ok {b : Bank} {x : Term} {mode u : Nat}
    (hh : header mode x s.pc b) (hb : Holds (values ℓ t c) b s) (hu : x.eval (values ℓ t c) = u) :
    s.pc = loopPC mode ∧ Holds (values ℓ t u) (bank (live mode)) s := by
  obtain ⟨hpc,hr⟩ := Bool.and_eq_true_iff.mp hh
  refine ⟨beq_iff_eq.mp hpc,hb.realizes ?_ hr⟩
  rintro (_|i) _
  · exact hu
  · simp only [rebind, Term.eval]
    unfold values
    split <;> first | rfl | contradiction

theorem window_zero (h1 : ℓ.cluster = (1, 1, 1)) : (ℓ.env d t.1 t.2).window = 0 := by
  change (ℓ.clusters).rank t.1 * PTX.ctaSharedWindow = 0
  rw [KLaunch.clusters, h1, Clusters.rank_one, Nat.zero_mul]

theorem loop (hc : Contract ℓ d) (hd : Decoded d) {k : Nat}
    (h : c < count ℓ t.1) (hc0 : c % 512 = 0) (hk : count ℓ t.1 ≤ c + 2048*k)
    (hpc : s.pc = loopPC (ℓ.arg 10)) (hf : s.fault = false)
    (hb : Holds (values ℓ t c) (bank (live (ℓ.arg 10))) s) :
    BoundedFrom (ℓ.env d t.1 t.2) P (Private d (Own ℓ t)) (172*k + 1) s := by
  induction k generalizing c s with
  | zero => omega
  | succ k ih =>
    have hw : (ℓ.env d t.1 t.2).window = 0 := window_zero hc.cluster
    obtain ⟨_,_,_,hp,_,_,hex,check⟩ := hd
    rw [show 172*(k+1)+1 = 172+(172*k+1) by omega]
    refine Segment.sound (stop := 393) (cut := finish (ℓ.arg 10) (decide (c + 2048 < count ℓ t.1))) ?_
      (tests_ok hc h).sound hb hf (by simp [Private]) (tensors_ok hc hp h hc0) ?_
    · rw [hw,hpc,(ℓ.kenv d t.1 t.2).code]
      exact (check _ hc.mode).2 _ (Nat.lt_succ_of_le (min_le_left _ _)) _
    intro z b hit hz hold
    by_cases again : c + 2048 < count ℓ t.1
    · simp only [finish, decide_eq_true again, ↓reduceIte] at hit
      obtain ⟨hzpc,hb'⟩ := header_ok hit hold (next_eval hc h)
      exact ih again (by omega) (by omega) hzpc hz hb'
    · simp only [finish, decide_eq_false again, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hit
      exact (BoundedFrom.exit (by rw [(ℓ.kenv d t.1 t.2).code,hit]; exact hex) hz
        (by simp [Private])).mono (by omega)

/-- At most one entry, a visit per group of 2048 elements, and one exit. -/
def bound (ℓ : KLaunch) := 44 + (172 * ((ℓ.arg 0 + 2047) / 2048) + 1)

theorem thread (hc : Contract ℓ d) (hd : Decoded d) :
    BoundedFrom (ℓ.env d t.1 t.2) (Inputs ℓ d) (Private d (Own ℓ t)) (bound ℓ) (ℓ.env d t.1 t.2).start := by
  have hw : (ℓ.env d t.1 t.2).window = 0 := window_zero hc.cluster
  have ⟨hp,_,_,_,check⟩ := hd.2.2.2
  unfold bound
  refine Segment.sound (stop := loopPC (ℓ.arg 10)) (cut := header (ℓ.arg 10) (.lit 0)) ?_ (enter_ok hc).sound
    (initial_ok hc hd) rfl (by simp [Private]) (params_ok hc hp) ?_
  · rw [hw]
    exact (check _ hc.mode).1
  intro z b hit hz hold
  obtain ⟨hpc,hb⟩ := header_ok (u := 0) hit hold rfl
  have := hc.bounds t.1
  exact loop hc hd (by omega) rfl (by omega) hpc hz hb

end Lachesis.Adam
