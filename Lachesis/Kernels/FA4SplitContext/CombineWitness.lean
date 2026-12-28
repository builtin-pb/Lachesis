import Kernels.FA4SplitContext.CombineReplace
import Kernels.FA4SplitContext.CombineRounds

/-! # Values actually offered in the floating-point reductions

Each sender contributes a member of the allowed PTX result set. The
peer uses exactly that chosen word, including any choice of NaN bits.
The final weight is read from the shared store, after rounding to the
width of the destination.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec

structure Contributions (R : Replies) (d j : Nat) : Prop where
  p8 : peak (R.padded d) R.max j [] (R.max 8 j)
  p4 : peak (R.padded d) R.max j [8] (R.max 4 j)
  p2 : peak (R.padded d) R.max j [8,4] (R.max 2 j)
  p1 : peak (R.padded d) R.max j [8,4,2] (R.max 1 j)
  s16 : total (R.padded d) R.max R.sums j [] (R.sums 16 j)
  s8 : total (R.padded d) R.max R.sums j [16] (R.sums 8 j)
  s4 : total (R.padded d) R.max R.sums j [16,8] (R.sums 4 j)
  s2 : total (R.padded d) R.max R.sums j [16,8,4] (R.sums 2 j)
  s1 : total (R.padded d) R.max R.sums j [16,8,4,2] (R.sums 1 j)
  weight : ∃ l w, Result (R.padded d) R.max R.sums j l w ∧ R.weight j = w % 2^32

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b pc : Nat} {z : State}
  {P : Lane H t b z} {test : Nat → Prop} {values : Nat → Nat}

theorem proposed (F : Frame H) (G : Supply H) (U : H.Units)
    (A : Active c t b) (done : firstBar t c p a b + 17 < P.done.length)
    (lim : i < 15)
    (entry : (series t ((expected H t b).padded (c.count b)) (expected H t b).max
      (expected H t b).sums)[i]? =
      some (options (S.prog.env t) pc test values)) :
    test (spoken H t.2.1.val (t.2.2.val/32) (scanCount b + 1 + i) (S.prog.env t).lane) := by
  have ix := (series_entry t c p a b (expected H t b) lim).trans entry
  obtain ⟨r,hr,_,shape,_⟩ := ran P (by omega) ix
  rw [(synced F G U b lim.le t z A P).count] at shape
  obtain ⟨v,ok,s,u,_,hm,reply⟩ := shape
  have raw : ownAt H.runs t (P.along.pos (firstBar t c p a b+2+i)) 0 0 =
      some (.meet ((S.prog.env t).meet full (scanCount b+1+i)) ⟨s.pc,v⟩ u.ins) := by
    rw [ownAt,hr,←hm]
    rcases reply with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  rw [spoken_eq A.third rfl rfl raw]
  exact ok

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem contributed (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pres : H.Present t) (done : firstBar t c p a b + 17 < P.done.length) :
    Contributions (expected H t b) (c.count b) (S.prog.env t).lane := by
  let R := expected H t b
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact proposed F G U A done (pc:=256) (values:=R.max 8)
      (test:=peak (R.padded (c.count b)) R.max (S.prog.env t).lane []) (i:=1) (by decide) rfl
  · exact proposed F G U A done (pc:=258) (values:=R.max 4)
      (test:=peak (R.padded (c.count b)) R.max (S.prog.env t).lane [8]) (i:=2) (by decide) rfl
  · exact proposed F G U A done (pc:=260) (values:=R.max 2)
      (test:=peak (R.padded (c.count b)) R.max (S.prog.env t).lane [8,4]) (i:=3) (by decide) rfl
  · exact proposed F G U A done (pc:=262) (values:=R.max 1)
      (test:=peak (R.padded (c.count b)) R.max (S.prog.env t).lane [8,4,2]) (i:=4) (by decide) rfl
  · exact proposed F G U A done (pc:=283) (values:=R.sums 16)
      (test:=total (R.padded (c.count b)) R.max R.sums (S.prog.env t).lane []) (i:=10) (by decide) rfl
  · exact proposed F G U A done (pc:=285) (values:=R.sums 8)
      (test:=total (R.padded (c.count b)) R.max R.sums (S.prog.env t).lane [16]) (i:=11) (by decide) rfl
  · exact proposed F G U A done (pc:=287) (values:=R.sums 4)
      (test:=total (R.padded (c.count b)) R.max R.sums (S.prog.env t).lane [16,8]) (i:=12) (by decide) rfl
  · exact proposed F G U A done (pc:=289) (values:=R.sums 2)
      (test:=total (R.padded (c.count b)) R.max R.sums (S.prog.env t).lane [16,8,4]) (i:=13) (by decide) rfl
  · exact proposed F G U A done (pc:=291) (values:=R.sums 1)
      (test:=total (R.padded (c.count b)) R.max R.sums (S.prog.env t).lane [16,8,4,2]) (i:=14) (by decide) rfl
  obtain ⟨r,hr,_,⟨w,⟨l,res⟩,rfl⟩,_⟩ := ran P done weight_entry
  obtain ⟨e,ev⟩ := (History.Present.visible H pres hr) (k:=0) (j:=0) rfl
  refine ⟨l,w,res,?_⟩
  rw [History.combine_lane]
  exact weight_word F G U A P done ev

end Lachesis.FA4SplitContext.Combine
