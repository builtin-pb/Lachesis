import Kernels.FA4Backward.Main.PulseQuery

/-! # All five issuing-warp tests labelled by positive phase -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

def issuing (t : S.Thread) := warp t = 12 ∧ block t%2 = 0

def at72 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (mmaBook D t).baseAt (j-1) + (wait72 D t j)

def at88 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (mmaBook D t).baseAt (j) + (wait88 D t j)

def at96 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (mmaBook D t).baseAt (j) + (wait96 D t (j-1))

def at352 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (mmaBook D t).baseAt (j) + (wait96 D t (j-1)+1)

def at152 (D : Setup S) (t : S.Thread) (j : Nat) :=
  (mmaBook D t).baseAt (j+1) + (wait152 D t j)

theorem seen72 (hw : issuing t) (hi : i ≤ work D t) :
    Series D t 72 (at72 D t) i := by
  refine series (turn:=fun j => j-1) (slot:=fun j => wait72 D t j) (mma_exact D hw.1 hw.2) ?_ ?_
  · intro j hj bot
    refine ⟨show j-1 < work D t-1+2 by omega,?_⟩
    exact get72 (hj.trans hi)
  intros
  omega

theorem seen88 (hw : issuing t) (hi : i ≤ work D t) :
    Series D t 88 (at88 D t) i := by
  refine series (turn:=fun j => j) (slot:=fun j => wait88 D t j) (mma_exact D hw.1 hw.2) ?_ ?_
  · intro j hj bot
    refine ⟨show j < work D t-1+2 by omega,?_⟩
    exact get88 (hj.trans hi)
  intros
  omega

theorem seen96 (hw : issuing t) (hi : i ≤ work D t) (lo : 0 < i) :
    Series D t 96 (at96 D t) i := by
  refine series (turn:=fun j => j) (slot:=fun j => wait96 D t (j-1)) (mma_exact D hw.1 hw.2) ?_ ?_
  · intro j hj bot
    refine ⟨show j < work D t-1+2 by omega,?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (dq_polls (D:=D) (t:=t) (i:=k) (by omega)).1
  intros
  omega

theorem seen352 (hw : issuing t) (hi : i ≤ work D t) (lo : 0 < i) :
    Series D t 352 (at352 D t) i := by
  refine series (turn:=fun j => j) (slot:=fun j => wait96 D t (j-1)+1) (mma_exact D hw.1 hw.2) ?_ ?_
  · intro j hj bot
    refine ⟨show j < work D t-1+2 by omega,?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (dq_polls (D:=D) (t:=t) (i:=k) (by omega)).2.1
  intros
  omega

theorem seen152 (hw : issuing t) (hi : i < work D t) :
    Series D t 152 (at152 D t) i := by
  refine series (turn:=fun j => j+1) (slot:=fun j => wait152 D t j) (mma_exact D hw.1 hw.2) ?_ ?_
  · intro j hj bot
    refine ⟨show j+1 < work D t-1+2 by omega,?_⟩
    exact (dq_polls (D:=D) (t:=t) (i:=j) (by omega)).2.2
  intros
  omega

/-- The last credit for dQ is taken inside the same interval as
the preceding +152 test, just after the two commits. -/
theorem drained152 (hw : issuing t) (hi : i+1 = work D t) :
    Series D t 152 (fun j => if j = i+1 then
      (mmaBook D t).baseAt (i+1) + ((Issuer.a1446 D t i).length-2)
      else at152 D t j) (i+1) := by
  have last : work D t-1 = i := by omega
  have s := seen152 hw (show i < work D t by omega)
  have later : at152 D t i <
      (mmaBook D t).baseAt (i+1) + ((Issuer.a1446 D t i).length-2) := by
    simp only [at152,wait152,last,lt_self_iff_false,↓reduceIte,Issuer.a1446,tail96,
      List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [ite_eq_left rfl]
    refine (mma_exact D hw.1 hw.2).get (show i+1 < work D t-1+2 by omega) ?_
    simp only [mmaBook,Book.sandwich,last,lt_self_iff_false,↓reduceIte]
    unfold Issuer.a1446
    rw [List.length_append,show [Issuer.waitAt t 152 ((i+2)%2),Issuer.after].length = 2 by rfl,
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
      Issuer.waitAt,Feed.produce_parity (i+1)]
    rfl
  · intro j lo lt
    simp only [ite_eq_right lt.ne,↓reduceIte]
    by_cases eq : j = i
    · subst j
      exact ⟨s.hit,later⟩
    obtain ⟨hit,le⟩ := s.earlier _ lo (by omega)
    exact ⟨hit,le.trans later⟩
  intro j k pos lt lim
  rw [ite_eq_right (lt.trans lim).ne,ite_eq_right lim.ne]
  by_cases eq : k = i
  · subst k
    exact (s.earlier j pos lt).2
  exact s.ordered j k pos lt (by omega)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.seen152
