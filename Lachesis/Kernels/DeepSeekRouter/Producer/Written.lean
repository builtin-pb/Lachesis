import Kernels.DeepSeekRouter.Producer.Posted
import Kernels.DeepSeekRouter.Producer.Chosen

/-! # The three stores per choice and all 512 scratch zeroes -/

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {E : Election P} {r i : Nat} {W : Token g A.ℓ S r}

theorem Complete.emitted (C : E.Complete) {t : S.Thread} {x : Arr} {o n v : Nat}
    (ht : t.1.val = 0) (d : Emission (E.laneTrace t ht) i x o n v)
    (mem : (i,write (arrayBytes (S:=S) A.ℓ t x o n) v) ∈ (E.laneTrace t ht).events) :
    E.Wrote x o n v :=
  let ⟨⟨e,ev⟩,_⟩ := C.seen ht mem
  ⟨t,ht,i,e,d,ev⟩

theorem Complete.scratch (C : E.Complete) (i : Nat) (hi : i < 512) :
    E.Wrote .scratch (4*i) 4 0 := by
  have rows := H.contract.tokens
  by_cases h : i < 256*Router.rows A.ℓ
  · obtain ⟨t,ht,hr,hu⟩ := exists_lane H (r:=i/256) (i:=i%256) (by omega) (by omega)
    have slotEq : slot t = i := by unfold slot; omega
    rw [← slotEq]
    refine C.emitted ht (.clear (by omega)) ((E.laneTrace t ht).has_clear ?_)
    simp [stores,show slot t < 512 by omega,Producer.clear]
  obtain ⟨t,ht,hr,hu⟩ := exists_lane H (r:=0) (i:=i-256) (by omega) (by omega)
  have slotEq : slot t + 256 = i := by unfold slot;omega
  have one : Router.rows A.ℓ = 1 := by omega
  rw [← slotEq]
  refine C.emitted ht (.extra one (by omega)) ((E.laneTrace t ht).has_clear ?_)
  simp [stores,one,show slot t < 512 by omega,Producer.clear]

theorem Traced.records (T : E.Traced W) (C : E.Complete)
    (hi : i < 8) (ok : W.expert i ≤ 256) :
    W.weight i < 65536 ∧ E.Wrote .packed (4*(8*r+i)) 2 (W.weight i) ∧
    E.Wrote .packed (4*(8*r+i)+2) 2 (W.expert i) ∧
    E.Wrote .weight (2*(8*r+i)) 2 (W.weight i) := by
  have hi' : i < 256 := by omega
  have ht := W.producer i hi'
  have h := W.zero i (by omega)
  have eq : lane (W.lane i) = i := by unfold lane;rw [W.thread _ hi'];omega
  have hl : lane (W.lane i) < 8 := by omega
  have slotEq : out (W.lane i) = 8*r+i := by rw [out,eq,W.cta i hi']
  let d := E.laneTrace _ ht
  have lo := C.emitted ht (.lo h hl) (d.has_packed_lo h hl)
  have high := C.emitted ht (.hi h hl) (d.has_packed_hi h hl)
  have weight := C.emitted ht (.weight h hl) (d.has_weight h hl)
  rw [slotEq,← T i hi'] at lo high weight
  change E.Wrote .packed _ 2 ((W.choice i (by omega)).expert%65536) at high
  rw [Token.expert,dite_eq_left hi] at ok ⊢
  rw [Nat.mod_eq_of_lt (show (W.choice i (by omega)).expert < 65536 by omega)] at high
  rw [Token.weight,dite_eq_left hi]
  exact ⟨Nat.mod_lt _ (by decide),lo,high,weight⟩

#print axioms Traced.records
end Lachesis.Router.Producer.Election
