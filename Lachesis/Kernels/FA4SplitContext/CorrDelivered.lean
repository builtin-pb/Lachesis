import Kernels.FA4SplitContext.CorrPublished

/-! # One delivered row for a specified script
The logarithm is a scalar store. The vector component is a field of
one of two words, after the correction group's shared transpose. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {A : Nat → Nat → Factors}
  {F : Nat → Final} {z : Nat → Packed} {i e : Nat}
  (R : Replayed H) (G : Frame H) (ht : t.1.val=1) (pres : H.Present t)
  (P : Along 0 (B.trace p f t A F z) (H.runs t))
  (tile : B.m = i/256) (hi : i<c.nq B.b)

include R G ht pres P tile hi

theorem Replayed.log (lane : t.2.2.val=logThread i) :
    ∃ v, (F (i/128%2)).log 0x3e47c895 v ∧
      Once f.ℓ H.X (1,t.2.1.val) (c.base .logs+4*c.logIndex (c.q B.b+i) B.h B.s) 4 (v%2^32) := by
  let u := i/128%2
  have stage : u<2 := Nat.mod_lt _ (by decide)
  have ok : B.live t.2.2.val u ∧ B.logOff t.2.2.val u = 4*c.logIndex (c.q B.b+i) B.h B.s := by
    rw [lane]
    exact B.log_owner H.contract tile hi
  have site : B.Site p.ℓ t F z (B.logAt p.ℓ t.2.2.val u (F u)) := .logs stage ok.1
  obtain ⟨q,_,_,hr,⟨v,hv,rfl⟩,_⟩ := site.realized P
  have raw : ownAt H.runs t q 0 0 =
      some (.acc ⟨B.logLoc p.ℓ t.2.2.val u,.write .weak (v%2^32)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨w,ev⟩ := pres raw
  have word := R.word G ht (B:=B) (.log stage ok.1) ev (le_refl 4 : 0+4 ≤ 4)
  rw [Nat.add_zero,ok.2,Nat.field,pow_zero,Nat.div_one,show 256^4=2^32 by decide,Nat.mod_mod] at word
  exact ⟨v,hv,word⟩

theorem Replayed.vector (he : e<128) (lane : t.2.2.val=vecThread i e) :
    Once f.ℓ H.X (1,t.2.1.val) (c.base .part+4*c.vector (c.q B.b+i) B.h e B.s) 4
      ((Block.payload (z (i/128%2)) (i/16%8) (e/32) (e/2%2)).field (4*(e%2)) 4) := by
  let u := i/128%2
  let j := i/16%8
  let d := e/2%2
  have stage : u<2 := Nat.mod_lt _ (by decide)
  have index : j<8 := Nat.mod_lt _ (by decide)
  have stripe : e/32<4 := by omega
  have pair : d<2 := Nat.mod_lt _ (by decide)
  have live : B.has t.2.2.val u j ∧ B.out t.2.2.val u j (e/32) + 8*d + 4*(e%2) =
      4*c.vector (c.q B.b+i) B.h e B.s := by
    rw [lane]
    exact B.vec_owner H.contract tile hi he
  have site : B.Site p.ℓ t F z (B.packetAt p.ℓ t.2.2.val u j (e/32) (z u)) :=
    .part stage index stripe live.1
  obtain ⟨q,_,_,hr,shape,_⟩ := site.realized P
  have raw : ownAt H.runs t q 0 d =
      some (.acc ⟨B.bytes p.ℓ t.2.2.val u j (e/32) d,.write .weak (Block.payload (z u) j (e/32) d)⟩) := by
    rw [ownAt,hr,Option.bind_some]
    exact Block.packet_word shape pair
  obtain ⟨w,ev⟩ := pres raw
  have word := R.word G ht (B:=B) (.part stage index stripe pair live.1) ev
    (show 4*(e%2)+4 ≤ 8 by omega)
  rw [live.2] at word
  exact word

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Replayed.vector
