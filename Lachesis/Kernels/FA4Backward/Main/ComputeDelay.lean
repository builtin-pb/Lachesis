import Kernels.FA4Backward.Main.ComputeRead

/-! # Returning a dS buffer

No arrival on the first iteration. On subsequent iterations, the
elected lane signals the even CTA after its warp has waited for both
score loads. The dS-empty phase advances with the arrival. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (Piece)
open Reduce (Fragment)

variable {p : Fragment}

def post96 (t : S.Thread) :=
  Act.signal (sharedBytes (block t-block t%2) 96 8) .cluster .relaxed 0

def prior (D : Setup S) (t : S.Thread) : List Act :=
  [.tcWait t 1749 false,fixed tcBefore,.warpBarrier t 1751,
    fixed tcAfter,fixed tcBefore] ++
    picked D t 1754 [post96 t]

def a1769 (D : Setup S) (t : S.Thread) (i : Nat) := gate (i ≠ 0) (prior D t)

def delayed (i : Nat) := if i = 0 then 0 else 3

def r1781 (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) : Regs :=
  values pairs (xPair p) ++ middle D t i

theorem s1774 (h : Active D t) : Piece t 1754 1760 (r1769 D t i p) (r1769 D t i p)
    1 (picked D t 1754 [post96 t]) := by
  refine Piece.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.arrive rfl rfl (addr:=1024+96) rfl rfl rfl
    (h.mbar_zero (p:=96) (by decide) rfl) (by decide) ?_
  intro u x
  exact Go.sel (by trivial)
    (cont [signalRecord (sharedBytes (block t-block t%2) 96 8) .cluster .relaxed 0 u] rfl trivial)

theorem s1769 (h : Active D t) (hi : i < work D t) :
    Piece t 1747 1761 (r1769 D t i p) (r1781 D t i p) (delayed i) (a1769 D t i) := by
  intro n m log f done cont
  have count := h.tiles
  have eq : AluOp.apply (.setp .eq 32 false) [i,0] = ind (i=0) := by
    rw [a_eq,Nat.mod_eq_of_lt (by omega : i < 2^32)]
    rfl
  refine Go.alu h.text rfl rfl rfl rfl rfl eq ?_
  unfold delayed at cont
  unfold a1769 gate at cont ⊢
  by_cases zero : i = 0
  · subst i
    simp only [ne_eq,not_true_eq_false,↓reduceIte,List.nil_append] at cont ⊢
    refine Go.taken h.text rfl rfl (w:=ind (0=0)) rfl (by decide) ?_
    exact Go.sel (b':=r1781 D t 0 p) (by trivial) ((cont [] rfl trivial).mono (by omega))
  rw [ite_eq_left zero] at cont ⊢
  rw [ite_eq_right zero] at cont
  refine Go.past h.text rfl rfl (w:=ind (i=0)) rfl (ind_zero zero) ?_
  refine Go.sel (b':=r1769 D t i p) (by trivial) ?_
  rw [prior,List.append_assoc]
  refine h.tcWait rfl rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine h.warpBarrier rfl rfl ?_
  intro v
  refine plain h rfl rfl ?_
  refine plain h rfl rfl ?_
  refine Piece.run (n:=n+1) (s1774 h) ?_
  intro rs len _
  have flip : AluOp.apply (.xor 32) [if i=0 then 1 else i%2,1] = (i+1)%2 := by
    rw [ite_eq_right zero,nextOdd]
  refine Go.alu h.text rfl rfl rfl rfl rfl flip ?_
  refine Go.sel (b':=r1781 D t i p) (by trivial) ?_
  have tail := cont
    ([sync t m 1749 0 false u [[.asyncWait (.tc false)]],tcBefore,
      sync t (m+1) 1751 0 true v [],tcAfter,tcBefore] ++ rs)
    (by simp only [prior,List.length_append,len]; rfl) trivial
  rw [List.reverse_append,List.append_assoc] at tail
  exact tail

theorem s1781 (h : Active D t) (hi : i < work D t)
    (cont : ∀ y, masked D t i (xPair p) y → (script t done).Walk t (round 2)
      n 2049 m (raw D t i y) f log) :
    (script t done).Walk t (round 2) (n+288) 1761 m (r1781 D t i p) f log := by
  have ht := tile_lt hi
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have run := Mask.bypass D.inv.sizes hp ht rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨adv,test⟩ := run
  iterate 11 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  by_cases free : skipAll D t i
  · refine Go.taken h.text rfl rfl rfl (test.mpr free) ?_
    rw [adv]
    refine Go.sel (b':=raw D t i (xPair p)) (by trivial) ?_
    refine (cont _ ?_).mono (by omega)
    intro g hg b hb
    dsimp only
    rw [Mask.bypass_keep free (key_bounds h).2 _ _ _,ite_eq_left rfl]
  refine Go.past h.text rfl rfl rfl (not_not.mp (mt test.mp free)) ?_
  rw [adv]
  exact Go.sel (b':=raw D t i (xPair p)) (by trivial) (s1793 h hi free cont)

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s1769
#print axioms Lachesis.Backward.Main.Compute.s1781
