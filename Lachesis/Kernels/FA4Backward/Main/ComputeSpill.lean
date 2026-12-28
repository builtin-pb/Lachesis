import Kernels.FA4Backward.Main.ComputeDS
import Kernels.FA4Backward.Main.ComputeSwizzle

/-! # Three sets of four stores per compute lane

Only one of the first two sets runs. The rank selects the half that
stays local, and the four stores at 2708 supply the other half to
the peer. Keep the register order even when rank one moves all
sixteen words. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Segment (word)
variable {o j pc : Nat} {b : Regs} {z s w : State}

def words (d : Nat) (s : State) (k : Nat) := word s (d+3*k)

def pieceWords (p : Nat → Nat) (j : Nat) :=
  [p (4*j),p (4*j+1),p (4*j+2),p (4*j+3)]

def writes (t : S.Thread) (o : Nat) :=
  (List.range 4).map fun j => Act.store4 t (offset t o j)

def stores (t : S.Thread) (o : Nat) (p : Nat → Nat) :=
  (List.range 4).map fun j => Reduce.spill t (offset t o j) (pieceWords p j)

private theorem store (h : Active D t) {p : Nat → Nat} {r : Reg} {xs : List (Src Reg)}
    (ho : o+16384 ≤ 231424) (ha : o%1024 = 0) (hj : j < 4)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.st .weak (.sp .shared) 4 (.disp r 32 0) xs))
    (addr : b.lookup r = some (base t+offset t o j))
    (data : vals (block t%2*PTX.ctaSharedWindow) b xs = some (pieceWords p j))
    (len : xs.length = 4)
    (cont : (script t done).Walk t (round 2) n (pc+1) m b f
      (Reduce.spill t (offset t o j) (pieceWords p j)::log)) :
    (script t done).Walk t (round 2) (n+1) pc m b (.store4 t (offset t o j)::f) log := by
  obtain ⟨fit,al⟩ := slot t ho ha hj
  refine h.store4 hp hc ?_ data len fit al cont
  rw [opd,addr]
  exact congrArg some (ofInt_add (a:=base t+offset t o j) (j:=0) (by omega) (h.shared_lt (by omega)))

def other (t : S.Thread) (s w : State) :=
  if block t%2 = 0 then words 2359 w else words 2187 s

def r2697 (D : Setup S) (t : S.Thread) (i : Nat) (s w : State) :=
  [(2235,bit128 (tid t)),(2234,tid t)] ++
    ((List.range 16).map fun j => (2359+3*j,other t s w j)) ++ rest D t i

def a2505 (t : S.Thread) := gate (block t%2 ≠ 1) (writes t 181248)

def log2505 (t : S.Thread) (s : State) (log : List Record) :=
  if block t%2 ≠ 1 then (stores t 181248 (words 2187 s)).reverse ++ log else log

theorem s2505 (h : Active D t)
    (cont : (script t done).Walk t (round 2) n 2631 m (r2654 D t i s w) f
      (log2505 t s log)) :
    (script t done).Walk t (round 2) (n+27) 2604 m (r2505 D t i s w)
      (a2505 t ++ f) log := by
  unfold log2505 at cont
  unfold a2505 gate
  by_cases stay : block t%2 ≠ 1
  case neg =>
    rw [ite_eq_right stay] at cont ⊢
    refine Go.past h.text rfl rfl (w:=ind (block t%2 ≠ 1)) rfl (ind_zero stay) ?_
    refine Go.jump h.text rfl rfl ?_
    exact Go.sel (by trivial) (cont.mono (by omega))
  rw [ite_eq_left stay] at cont ⊢
  refine Go.taken h.text rfl rfl (w:=ind (block t%2 ≠ 1)) rfl (by rw [ind_one stay]; decide) ?_
  refine Go.mono (n:=n+25) ?_ (by omega)
  iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (corner_eq h) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=181248) (j:=3) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=181248) (j:=2) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=181248) (j:=1) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=181248) (j:=0) h (by decide) rfl (by decide)) ?_
  refine store (p:=words 2187 s) (j:=0) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2187 s) (j:=1) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2187 s) (j:=2) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2187 s) (j:=3) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  exact Go.sel (by trivial) cont

def a2654 (t : S.Thread) := gate (block t%2 ≠ 0) (writes t 197632)

def log2654 (t : S.Thread) (w : State) (log : List Record) :=
  if block t%2 ≠ 0 then (stores t 197632 (words 2359 w)).reverse ++ log else log

theorem s2654 (h : Active D t)
    (cont : (script t done).Walk t (round 2) n 2674 m (r2697 D t i s w) f
      (log2654 t w log)) :
    (script t done).Walk t (round 2) (n+43) 2631 m (r2654 D t i s w)
      (a2654 t ++ f) log := by
  unfold log2654 at cont
  unfold a2654 gate
  by_cases stay : block t%2 ≠ 0
  case neg =>
    rw [ite_eq_right stay] at cont ⊢
    refine Go.past h.text rfl rfl (w:=ind (block t%2 ≠ 0)) rfl (ind_zero stay) ?_
    refine Go.jump h.text rfl rfl ?_
    unfold r2697 other at cont
    simp only [ite_eq_left (not_not.mp stay)] at cont
    exact Go.sel (by trivial) (cont.mono (by omega))
  rw [ite_eq_left stay] at cont ⊢
  refine Go.taken h.text rfl rfl (w:=ind (block t%2 ≠ 0)) rfl (by rw [ind_one stay]; decide) ?_
  refine Go.mono (n:=n+41) ?_ (by omega)
  iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (corner_eq h) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=197632) (j:=3) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=197632) (j:=2) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=197632) (j:=1) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=197632) (j:=0) h (by decide) rfl (by decide)) ?_
  refine store (p:=words 2359 w) (j:=0) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2359 w) (j:=1) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2359 w) (j:=2) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=words 2359 w) (j:=3) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  iterate 16 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  unfold r2697 other at cont
  simp only [ite_eq_right stay] at cont
  exact Go.sel (by trivial) cont

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2505
#print axioms Lachesis.Backward.Main.Compute.s2654
