import Kernels.AllReduce.Clear.Atomic
import Kernels.AllReduce.Push.Trigger
import Kernels.AllReduce.Ring.Clear

/-! # A clear iteration, common to both halves

The second loop reuses the initial lane index as its cursor. Only the first loop needs to save that index across iterations. Both advance by the width of the entire launch. -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow Push

def head (second : Bool) : Nat := if second then 641 else 114
def next (second : Bool) : Nat := if second then 656 else 129
def finish (second : Bool) : Nat := if second then 663 else 132

structure Lane where
  C : Calls
  r : Nat
  n : Nat
  x : Nat
  y : Nat
  u : Nat
  w : Turn

def Lane.saved (L : Lane) (second : Bool) : Regs :=
  if second then [(1,128),(4,7),(5,L.n)] else fields L.C L.r L.n L.x L.y L.u L.w

def Lane.live (L : Lane) (second : Bool) (a stop idx : Nat) : Regs :=
  [(if second then 89 else 105,idx),(if second then 586 else 97,stop),
   (if second then 591 else 102,a),
   (if second then 592 else 103,(L.C.buffer L.r L.r+a)%2^64),
   (if second then 593 else 104,3*L.C.size-16)] ++ L.saved second

def batch (κ r b o i : Nat) (v : Nat → Val) : Actions :=
  [(i+8,atomic κ r b (o+0) (v 0)),(i+10,atomic κ r b (o+4) (v 1)),
   (i+12,atomic κ r b (o+8) (v 2)),(i+14,atomic κ r b (o+12) (v 3))]

def access (κ r b size o i : Nat) (v : Nat → Val) : Actions :=
  if o+16 ≤ 3*size then batch κ r b o i v else []

def later (size o i : Nat) : Nat := if o+16 ≤ 3*size then i+15 else i+5

variable {S : Launches} {t : S.Thread} {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {L : Lane} {second : Bool} {i a idx stop : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

theorem body (H : History S L.C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] L.r L.r (L.C.buffer L.r L.r) (3*L.C.size))
    (lt : idx < stop) (small : stop ≤ 2^28)
    (p : T.Walk i i (head second) 0 (L.live second a stop idx) []) :
    let o := (a+16*idx)%2^64
    ∃ v, T.Walk i (later L.C.size o i) (next second) 0 (L.live second a stop idx)
      (access t.1.val L.r (L.C.buffer L.r L.r) L.C.size o i v) := by
  let o := (a+16*idx)%2^64
  let b := L.C.buffer L.r L.r
  have hb : b + 3*L.C.size < 2^64 := g.bound
  have ol : o < 2^64 := Nat.mod_lt _ (by decide)
  dsimp only [later,access]
  cases second
  all_goals
    have p := p.alu (ns := [idx]) (w := idx) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
    have p := p.alu (ns := [idx,16]) (w := 16*idx) h rfl rfl rfl rfl rfl
      (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
    have p := p.alu (ns := [a,16*idx]) (w := o) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [o,3*L.C.size-16]) (w := ind (¬o+16 ≤ 3*L.C.size))
      h rfl rfl rfl rfl rfl (outside H ol)
    have p := p.branch (w := ind (¬o+16 ≤ 3*L.C.size)) h rfl rfl rfl
    by_cases yes : o+16 ≤ 3*L.C.size
    · rw [ite_eq_left yes]
      rw [ite_eq_left (ind_zero (not_not.mpr yes))] at p
      have p := p.alu (ns := [idx,4]) (w := 16*idx) h rfl rfl rfl rfl rfl
        (by rw [a_shl (P := 16) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm])
      have p := p.alu (ns := [(b+a)%2^64,16*idx]) (w := b+o) h rfl rfl rfl rfl rfl (by
        rw [more,← Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt (show b+o < 2^64 by omega))
      have p := p.alu (ns := [2147483648]) (w := 2^31) h rfl rfl rfl rfl rfl rfl
      obtain ⟨_,v0,p⟩ := minimum (off := o+0) H h g (by omega) p rfl rfl
        (show some (ofInt 64 (↑(b+o) + 0)) = some (b+(o+0)) from
          congrArg some (ofInt_add (by omega) (by omega))) rfl
      have p := p.alu (ns := [b+o,4]) (w := b+o+4) h rfl rfl rfl rfl rfl
        (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
      obtain ⟨_,v1,p⟩ := minimum (off := o+4) H h g (by omega) p rfl rfl
        (show some (ofInt 64 (↑(b+o+4) + 0)) = some (b+(o+4)) from
          congrArg some (ofInt_add (by omega) (by omega))) rfl
      have p := p.alu (ns := [b+o,8]) (w := b+o+8) h rfl rfl rfl rfl rfl
        (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
      obtain ⟨_,v2,p⟩ := minimum (off := o+8) H h g (by omega) p rfl rfl
        (show some (ofInt 64 (↑(b+o+8) + 0)) = some (b+(o+8)) from
          congrArg some (ofInt_add (by omega) (by omega))) rfl
      have p := p.alu (ns := [b+o,12]) (w := b+o+12) h rfl rfl rfl rfl rfl
        (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
      obtain ⟨_,v3,p⟩ := minimum (off := o+12) H h g (by omega) p rfl rfl
        (show some (ofInt 64 (↑(b+o+12) + 0)) = some (b+(o+12)) from
          congrArg some (ofInt_add (by omega) (by omega))) rfl
      refine ⟨fun | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3,?_⟩
      rw [ite_eq_left yes]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    · rw [ite_eq_right yes]
      have nn : ind (¬o+16 ≤ 3*L.C.size) ≠ 0 := ind_ne.mpr yes
      rw [ite_eq_right nn] at p
      refine ⟨fun _ => .num 0,?_⟩
      rw [ite_eq_right yes]
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Clear
