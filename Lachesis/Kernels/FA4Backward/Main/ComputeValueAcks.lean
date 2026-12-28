import Kernels.FA4Backward.Main.ComputeValueAcknowledge
import Kernels.FA4Backward.Main.ComputeValuePost
import Kernels.FA4Backward.Main.ComputeValueOrigin
import Kernels.FA4Backward.Main.PulseCompute
import Kernels.FA4Backward.Main.PulseCast

/-! # The two publication intervals in each compute turn

Match the same ordinal in the recorded transfer and the page
used to label the barrier. Each interval has a CTA-local loader
test followed by the cluster-scoped test and the after-fence. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Issuer Pulse
open Load (statBook stat_exact)
open Load.Feed (prior_get follow_get)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t : S.Thread} {j : Nat} {b : Nat → Nat}

private theorem statBase (D : Setup S) (t : S.Thread) (i : Nat) :
    (prologue D t ++ [firstAction t]).length + (before t).length +
      (iterations D t 0 i).length = (statBook D t).baseAt i := by
  simp only [statBook,Load.Book.baseAt,Load.Book.page,Load.lead,iterations,List.length_append]

theorem s_notice (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (p : Producer D) (placed : C.Placed p)
    (h : Elected D H t b) (hj : j < 2) (rank : block p.t = block t+j)
    (hi : p.i < work D t) :
    Notice H P t (b (site D t (scoreAt p.i 7))) p.t (C.pos p (p.readSite 0)) 64 p.i := by
  obtain ⟨_,orig,index,atTurn⟩ := placed
  have hw := And.intro p.lo p.hi
  rw [atTurn,statBase]
  refine path.acknowledge all hc h p.active index rank hj
    (ticket64 h.active ⟨h.role,h.even⟩ h.elect hi hj)
    (by decide) (h.score_end hi) (s_test hw p.turn)
    (k:=(statBook D p.t).baseAt p.i + 2) ?_ ?_ ?_
  · apply (stat_exact D hw).get (show p.i < (statBook D p.t).count from p.turn)
    change (iteration D p.t p.i)[2]? = _
    simp only [iteration,probabilities,a1723]; rfl
  · simp [sAt]
  simp [Producer.readSite] <;> omega

theorem dp_notice (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (p : Producer D) (placed : C.Placed p)
    (h : Elected D H t b) (hj : j < 2) (rank : block p.t = block t+j)
    (hi : p.i < work D t) :
    Notice H P t (b (site D t (gvAt p.i 7))) p.t (C.pos p (p.readSite 1)) 80 p.i := by
  obtain ⟨_,orig,index,atTurn⟩ := placed
  have hw := And.intro p.lo p.hi
  rw [atTurn,statBase]
  refine path.acknowledge all hc h p.active index rank hj
    (ticket80 h.active ⟨h.role,h.even⟩ h.elect hi hj)
    (by decide) (h.gv_end hi) (dp_test hw p.turn)
    (k:=(statBook D p.t).baseAt p.i + ((probabilities D p.t p.i).length+2)) ?_ ?_ ?_
  · apply (stat_exact D hw).get (show p.i < (statBook D p.t).count from p.turn)
    change (iteration D p.t p.i)[_]? = _
    unfold iteration
    iterate 4 apply prior_get
    apply follow_get
    simp only [lowActs,a2375]; rfl
  · simp [dpAt]
  simp only [Producer.readSite,Transfer.dStart,show (1:Nat) ≠ 0 by decide,↓reduceIte,
    lowActs,a2375,List.length_append,List.length_cons,List.length_nil]
  split <;> omega

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.s_notice
#print axioms Lachesis.Backward.Main.Compute.Logged.dp_notice
