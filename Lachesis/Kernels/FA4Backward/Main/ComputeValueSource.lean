import Kernels.FA4Backward.Main.ComputeValueCover
import Kernels.FA4Backward.Main.ComputeValueEncounter

/-! # The first MMA in each stream has no accumulator input

Wherever a C read exists, a strictly earlier MMA has written the
entire footprint. Its location is computed even in a prefix. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad} {p : Product t} {slot : Option Nat}

theorem earlier (h : Kind D t k p slot) (read : p.x.accumulate = true) :
    ∃ j, Destination D t p.x.d j ∧ j < k ∧
      (p.x.d = 0 → ∃ s, j = scoreAt s 0 ∧ k ≤ scoreAt s 7) ∧
      (p.x.d = 256 → ∃ s, j = gvAt s 0 ∧ k ≤ gvAt s 7) ∧
      (p.x.d = 64 → ∃ s, j = dqAt D t s 0 0 ∧ k ≤ dqAt D t s 1 7) := by
  cases h with
  | @score s i hs hi =>
    have ne : (i != 0) = true := read
    refine ⟨scoreAt s 0,.score hs (by decide),?_,fun _ => ⟨s,rfl,?_⟩,nofun,nofun⟩
    simp at ne
    all_goals unfold scoreAt; split <;> omega
  | @gv s i hs hi =>
    have ne : (i != 0) = true := read
    refine ⟨gvAt s 0,.gv hs (by decide),?_,nofun,fun _ => ⟨s,rfl,?_⟩,nofun⟩
    simp at ne
    all_goals unfold gvAt; split <;> omega
  | @value s i hs hi =>
    have ne : (if i=0 then s != 0 else true) = true := read
    refine ⟨dvAt 0 0,.value (by omega) (by decide),?_,nofun,nofun,nofun⟩
    simp at ne
    unfold dvAt
    split_ifs <;> omega
  | @key s i hs hi =>
    have ne : (if i=0 then s != 0 else true) = true := read
    refine ⟨dkAt D t 0 0,.key (by omega) (by decide),?_,nofun,nofun,nofun⟩
    simp at ne
    unfold dkAt
    split_ifs <;> omega
  | @query s q i hs hq hi =>
    have ne : (if i=0 then q != 0 else true) = true := read
    refine ⟨dqAt D t s 0 0,.query hs (by decide) (by decide),?_,nofun,nofun,fun _ => ⟨s,rfl,?_⟩⟩
    simp at ne
    all_goals unfold dqAt; omega

def Covered (H : History S) (c r d : Nat) (e : H.E) :=
  ∃ w, Visit H w (some 1,.cell c r d) ∧ Payload H w ∧ H.X.Writes w ∧ H.X.BaseCause w e

theorem Matrix.covers (s : Matrix D H pos t c r d a z k)
    (wr : H.X.Writes a) (edge : H.X.BaseCause a e) : Covered H c r d e :=
  ⟨a,⟨s.act.touch.ordinary,.inr wr,s.act.touch.hit⟩,s.act.payload,wr,edge⟩

theorem matrix_covered (path : Load.Evidence D H pos) (root : Pairing D t c)
    (s : Matrix D H pos t c r d e z k) (rd : H.X.Reads e) : Covered H c r d e := by
  obtain ⟨p,_,_,_,h,rfl,_,acc⟩ := s.source
  obtain ⟨j,step,lt,_⟩ := earlier h (acc rd)
  obtain ⟨w,init,wr⟩ := cell_writer path root step s.act.here
    (by unfold site; omega) s.row s.lo s.hi
  exact init.covers wr (init.before s path lt (.inl wr))

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.matrix_covered
