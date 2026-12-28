import Kernels.FA4Backward.Main.PulseLabel

/-! # Three checks by the eight compute warps on each CTA

S and dP start with a full wait. The shared dS waits start with
the empty buffer at phase zero. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Compute Load.Feed

def dsIndex (D : Setup S) (t : S.Thread) (i : Nat) :=
  (probabilities D t i ++ lowActs t i).length + (a2544 t ++ Stats.actions t true 1 ++ a2652 t).length

def sAt (D : Setup S) (t : S.Thread) (m : Nat) :=
  (statBook D t).baseAt (m-1)+1

def dpAt (D : Setup S) (t : S.Thread) (m : Nat) :=
  (statBook D t).baseAt (m-1)+((probabilities D t (m-1)).length+1)

def dsAt (D : Setup S) (t : S.Thread) (m : Nat) :=
  (statBook D t).baseAt m + dsIndex D t m

theorem s_test (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Series D t 64 (sAt D t) (i+1) := by
  refine series (turn:=fun j => j-1) (slot:=fun _ => 1) (stat_exact D hw) ?_ ?_
  · intro j hj lo
    refine ⟨show j-1 < work D t by omega,?_⟩
    change (Compute.iteration D t (j-1))[1]? = _
    simp only [Compute.iteration,probabilities,a1723,Issuer.waitAt,consume_parity,
      show j-1+1 = j by omega]
    rfl
  intros
  omega

theorem dp_test (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Series D t 80 (dpAt D t) (i+1) := by
  refine series (turn:=fun j => j-1)
    (slot:=fun j => (probabilities D t (j-1)).length+1) (stat_exact D hw) ?_ ?_
  · intro j hj lo
    refine ⟨show j-1 < work D t by omega,?_⟩
    change (Compute.iteration D t (j-1))[_]? = _
    unfold Compute.iteration
    iterate 4 apply prior_get
    apply follow_get
    simp only [lowActs,a2375,Issuer.waitAt,consume_parity,show j-1+1 = j by omega]
    rfl
  intros
  omega

theorem ds_poll (D : Setup S) (t : S.Thread) (j : Nat) :
    (Compute.iteration D t j)[dsIndex D t j]? = some (poll t 104 j) := by
  unfold Compute.iteration dsIndex
  iterate 3 apply prior_get
  apply follow_get
  unfold highActs
  iterate 2 apply prior_get
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  simp only [reuse,List.getElem?_cons_zero,Issuer.waitAt,produce_parity]
  rfl

theorem ds_test (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Series D t 104 (dsAt D t) i := by
  exact series (turn:=id) (slot:=dsIndex D t) (stat_exact D hw)
    (fun j hj _ => ⟨lt_of_le_of_lt hj hi,ds_poll D t j⟩) (fun _ _ _ lt _ => lt)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.ds_test
