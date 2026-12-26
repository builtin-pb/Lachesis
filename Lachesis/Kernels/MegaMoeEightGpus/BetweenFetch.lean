import Kernels.MegaMoeEightGpus.BetweenBytes

/-!
# What is copied out of the ranks' buffers are numbers

The tokens hold what they held at the start or what a writer stored; the results also what a kernel's stores have put there. All are numbers, whoever reads them and whenever: this rests on `Uses` alone. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- **A read of tokens or results, of any rank's, gives a number.** -/
theorem Run.fetched {S : Launches} {C : Calls} {X : Run S C} {e : X.E} (U : X.Each Uses) (re : X.H.Reads e) (hl : ∀ l ∈ X.H.fp e, ∃ q < 8, ∃ o, l = bufOf q o ∧ (At.token ≤ o ∧ o < At.sharedInner ∨ 1965103872 ≤ o ∧ o < At.size)) : ∃ n, X.H.rv e = .num n := by
  refine (X.ha.wf.rv_wf e re).number fun w l hf => ?_
  suffices ∃ n, X.H.wv w = .num n by obtain ⟨n, h⟩ := this; rw [h]; rfl
  obtain ⟨hw, -, lw, le⟩ := X.ha.wf.rf_wf w l e hf
  obtain ⟨q, hq, o, rfl, ho⟩ := hl l le
  by_cases iw : X.H.IsInit w
  · obtain ⟨l', v, ev⟩ := iw
    have : l' = bufOf q o := by simpa [Exec.In, Exec.fp, ev, eq_comm] using lw
    subst this
    obtain ⟨_, hc, -⟩ := X.hosted
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((hc.buffers q hq).1 o (by unfold At.token At.sharedInner At.size at *; omega))
    refine ⟨u.val, ?_⟩
    simp only [Exec.wv, ev]
    rw [X.init_ev ev]
    show (match S.init q o with | some n => Val.num n.val | none => .leftover) = _
    rw [hu]
  · obtain ⟨n, hn⟩ := Run.of_some iw
    obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := Run.of_cases hn
    · obtain ⟨g, -, -, -, h1, -⟩ := Run.writer_use r.isLt hn (.inr hw)
      exact g.2.2 hw fun hr => ((h1 hw).1 hr).elim
    · rcases ho with ho | ho
      · exact ((Run.kernel_stores U r.isLt hn hw hq lw).2 ho).elim
      · have me := (Run.mine_iff (h := X.ksetup hκ r.isLt)).2 (hκ ▸ hn)
        exact (U κ _ ⟨w, me⟩).stored me hw hq ho.1 lw

end Lachesis.MegaMoeEightGpus
