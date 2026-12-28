import Kernels.AllReduce.Push.Store
import Kernels.AllReduce.Push.Math
import Kernels.AllReduce.Push.Trigger

/-! # The owner's store

The same offset test as the unicast, now against the base of the eight views. A non-owner skips the reduction and store together. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

def Turn.sum (w : Turn) (x l : Nat) : Nat :=
  (w.half*((w.twice+1)%2^32)+14336*x+16*l)%2^64

def publishSum (κ : Nat) (C : Calls) (o i v : Nat) : Actions :=
  if o+16 ≤ 3*C.size then [(i+20,groupStore κ o v)] else []

def afterSum (C : Calls) (o i : Nat) : Nat := if o+16 ≤ 3*C.size then i+21 else i+12

variable {S : Launches} {C : Calls} {t : S.Thread} {r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {w : Turn} {R : Nat → Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

theorem reduction (H : History S C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hr : t.1.val % 8 = r) (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (packed : PushPack R)
    (p : T.Walk i i 621 0 (narrowed R (fields C r n x y u w)) []) :
    T.Walk i (afterSum C (w.sum x (128*y+u)) i) 642 0 (fields C r n x y u w)
      (publishSum t.1.val C (w.sum x (128*y+u)) i (R 595)) := by
  let b := C.group r
  let l := 128*y+u
  let a := w.half*((w.twice+1)%2^32)
  have p := p.alu (ns := [w.twice,1]) (w := (w.twice+1)%2^32) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [w.first.get 2,1]) (w := w.half) h rfl rfl rfl rfl rfl (a_shr_div rfl)
  have p := p.alu (ns := [w.half,(w.twice+1)%2^32]) (w := a) h rfl rfl rfl rfl rfl
    (a_wide (by unfold Turn.half; omega) (by omega))
  have p := p.alu (ns := [b,a]) (w := (b+a)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [7168*x,2]) (w := 14336*x) h rfl rfl rfl rfl rfl
    (by rw [wideSigned (by omega) (by decide)]; omega)
  have p := p.alu (ns := [(b+a)%2^64,14336*x]) (w := (b+(a+14336*x))%2^64)
    h rfl rfl rfl rfl rfl (more _ _ _)
  have p := p.alu (ns := [l,16]) (w := 16*l) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by unfold l; omega) (by decide),Nat.mul_comm])
  let o := w.sum x l
  have p := p.alu (ns := [(b+(a+14336*x))%2^64,16*l]) (w := (b+o)%2^64)
    h rfl rfl rfl rfl rfl (by rw [more]; unfold o Turn.sum; rw [Nat.add_mod_mod])
  have lo : o < 2^64 := Nat.mod_lt _ (by decide)
  have p := p.alu (ns := [(b+o)%2^64,b]) (w := o) h rfl rfl rfl rfl rfl
    (by rw [offset,Nat.mod_eq_of_lt lo])
  have p := p.alu (ns := [3*C.size,18446744073709551600]) (w := 3*C.size-16)
    h rfl rfl rfl rfl rfl (lastStart H)
  have p := p.alu (ns := [o,3*C.size-16]) (w := ind (¬o+16 ≤ 3*C.size))
    h rfl rfl rfl rfl rfl (outside H lo)
  have p := p.branch (w := ind (¬o+16 ≤ 3*C.size)) h rfl rfl rfl
  unfold afterSum publishSum
  by_cases yes : o+16 ≤ 3*C.size
  · rw [ite_eq_left yes,ite_eq_left yes]
    rw [ite_eq_left (ind_zero (not_not.mpr yes))] at p
    let s := (587,(b+o)%2^64)::fields C r n x y u w
    have p := pack (b' := s) h p packed (by intro k hk; interval_cases k <;> rfl) (by
      have valid : s.all (fun z => decide (z.1 < 591)) = true := rfl
      intro z v hz
      have kv : (z,v) ∈ s := by
        obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hz
        rw [eq]; simp
      refine ⟨of_decide_eq_true (List.all_eq_true.mp valid (z,v) kv),?_⟩
      exact Keeps.lookup (b' := s) (by repeat' first | refine ⟨rfl,?_⟩ | trivial) hz)
    have p := issue H h hr yes p
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right yes,ite_eq_right yes]
    have nn : ind (¬o+16 ≤ 3*C.size) ≠ 0 := ind_ne.mpr yes
    rw [ite_eq_right nn] at p
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Push

#print axioms Lachesis.AllReduce.Push.reduction
