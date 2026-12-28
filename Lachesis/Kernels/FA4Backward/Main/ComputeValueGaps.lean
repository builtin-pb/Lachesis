import Kernels.FA4Backward.Main.ComputeValueSegments

/-! # Adjacent writes to each accumulator

For the split dQ output, every second action can issue. The two
passes meet at the eighth chunk. Between key or value turns there
are products, but none targets that same output. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {s q i k d : Nat}

structure Adjacent (D : Setup S) (t : S.Thread) (d i k : Nat) : Prop where
  first : Destination D t d i
  last : Destination D t d k
  lt : i < k
  gap : ∀ j, i < j → j < k → Destination D t d j → False

private theorem single (x : Destination D t d i) (y : Destination D t d k)
    (eq : k = i+1) : Adjacent D t d i k :=
  ⟨x,y,by omega,fun _ _ _ _ => by omega⟩

theorem score_next (hs : s < work D t) (hi : i < 7) :
    Adjacent D t 0 (scoreAt s i) (scoreAt s (i+1)) :=
  single (.score hs (by omega)) (.score hs (by omega)) (by unfold scoreAt; split <;> omega)

theorem gv_next (hs : s < work D t) (hi : i < 7) :
    Adjacent D t 256 (gvAt s i) (gvAt s (i+1)) :=
  single (.gv hs (by omega)) (.gv hs (by omega)) (by unfold gvAt; split <;> omega)

theorem dk_next (hs : s < work D t) (hi : i < 7) :
    Adjacent D t 384 (dkAt D t s i) (dkAt D t s (i+1)) :=
  single (.key hs (by omega)) (.key hs (by omega)) (by unfold dkAt; omega)

theorem dv_next (hs : s < work D t) (hi : i < 7) :
    Adjacent D t 128 (dvAt s i) (dvAt s (i+1)) :=
  single (.value hs (by omega)) (.value hs (by omega)) (by unfold dvAt; split <;> omega)

theorem dk_more (hs : s+1 < work D t) :
    Adjacent D t 384 (dkAt D t s 7) (dkAt D t (s+1) 0) := by
  refine ⟨.key (by omega) (by decide),.key hs (by decide),?_,?_⟩
  · unfold dkAt; split_ifs <;> omega
  intro j lo up hit
  cases hit
  unfold dkAt at lo up
  split_ifs at lo up <;> omega

theorem dv_more (hs : s+1 < work D t) :
    Adjacent D t 128 (dvAt s 7) (dvAt (s+1) 0) := by
  refine ⟨.value (by omega) (by decide),.value hs (by decide),?_,?_⟩
  · cases s <;> simp [dvAt] <;> omega
  intro j lo up hit
  cases hit
  unfold dvAt at lo up
  split_ifs at lo up <;> omega

private theorem dq_pair {p j : Nat} (hs : s < work D t)
    (hq : q < 2) (hi : i < 8) (hp : p < 2) (hj : j < 8)
    (next : 8*p+j = 8*q+i+1) :
    Adjacent D t 64 (dqAt D t s q i) (dqAt D t s p j) := by
  refine ⟨.query hs hq hi,.query hs hp hj,?_,?_⟩
  · unfold dqAt; omega
  intro k lo up hit
  cases hit
  unfold dqAt at lo up
  split_ifs at lo up <;> omega

theorem dq_next (hs : s < work D t) (hq : q < 2) (hi : i < 7) :
    Adjacent D t 64 (dqAt D t s q i) (dqAt D t s q (i+1)) :=
  dq_pair hs hq (by omega) hq (by omega) (by omega)

theorem dq_more (hs : s < work D t) (hq : q+1 < 2) :
    Adjacent D t 64 (dqAt D t s q 7) (dqAt D t s (q+1) 0) :=
  dq_pair hs (by omega) (by decide) hq (by decide) (by omega)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.dk_more
#print axioms Lachesis.Backward.Main.Issuer.dq_more
