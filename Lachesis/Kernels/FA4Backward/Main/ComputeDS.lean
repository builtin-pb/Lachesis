import Kernels.FA4Backward.Main.ComputeDP
import Kernels.FA4Backward.Main.ComputeNotify

/-! # Register and Tensor Memory results for dS

The CTA's dot array is read in packed pairs of 32-bit words.
Use the original, unrounded probabilities in the products. The credit for
the two shared dS buffers is taken after both writes to tensor memory. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Segment (Values word)

def products (d : Nat) (s : State) := (dsCols d).map (word s)
def dotKeys (d : Nat) := (List.range 16).reverse.map (fun j => d+j)

variable {y z s w : State} {a : Stats.Reply} {u : Told} {v : Pick}

def a2500 (t : S.Thread) : List Act :=
  [.tcStore t 2480 (writeCol t 1 0)]
def a2652 (t : S.Thread) : List Act :=
  [.tcStore t 2600 (writeCol t 1 1)]
def reuse (t : S.Thread) (i : Nat) : List Act :=
  [Issuer.waitAt t 104 ((i+1)%2),fixed proxy]

def r2420 (D : Setup S) (t : S.Thread) (i : Nat) (y z : State)
    (u : Told) (v : Pick) (a : Stats.Reply) : Regs :=
  Post.rawRegs 2121 (Stats.raw true a) 16 ++ r2412 D t i y z u v

def r2500 (D : Setup S) (t : S.Thread) (i : Nat) (y z : State)
    (u : Told) (v : Pick) (a : Stats.Reply) (s : State) : Regs :=
  values (dsCols 2187) (word s) ++ r2420 D t i y z u v a

theorem s2420 (h : Active D t)
    (cont : ∀ s, Knows s (r2420 D t i y z u v a) →
      Values (S.prog.env t) s 2400 2480 →
      (script t done).Walk t (round 2) n 2480 m (r2500 D t i y z u v a s) f log) :
    (script t done).Walk t (round 2) (n+80) 2400 m (r2420 D t i y z u v a) f log := by
  refine Segment.run h 80 (dotKeys 2121 ++ halfCols 2105 ++
    [2068,2067,2059,2058,2057] ++ expCols 1909 ++ expCols 1733 ++ [1684] ++ 1398::frameKeys)
    (dsCols 2187) rfl (by decide +kernel) ?_
  exact cont

theorem s2500 (h : Active D t)
    (cont : ∀ b, (script t done).Walk t (round 2) n 2481 (m+1)
      (r2532 D t i z s) f (Reduce.tcWrite t m 2480 (writeCol t 1 0) b (products 2187 s) :: log)) :
    (script t done).Walk t (round 2) (n+1) 2480 m (r2500 D t i y z u v a s)
      (a2500 t ++ f) log := by
  refine h.tcStore (ws:=products 2187 s) rfl rfl rfl rfl rfl
    (write_bound t (by decide) (by decide)) ?_
  intro b
  exact Go.sel (by trivial) (cont b)

def r2572 (D : Setup S) (t : S.Thread) (i : Nat) (z s : State)
    (u : Told) (v : Pick) (a : Stats.Reply) : Regs :=
  Post.rawRegs 2293 (Stats.raw true a) 16 ++ r2564 D t i z s u v

def r2652 (D : Setup S) (t : S.Thread) (i : Nat) (z s : State)
    (u : Told) (v : Pick) (a : Stats.Reply) (w : State) : Regs :=
  values (dsCols 2359) (word w) ++ r2572 D t i z s u v a

def r2654 (D : Setup S) (t : S.Thread) (i : Nat) (s w : State) : Regs :=
  [(2235,bit128 (tid t)),(2234,tid t),(2233,ind (block t%2 ≠ 0))] ++
    values (dsCols 2359) (word w) ++ values (dsCols 2187) (word s) ++ rest D t i

/-- The low half's registers beside those of the high half: its shared stores come after both transfers. -/
def r2505 (D : Setup S) (t : S.Thread) (i : Nat) (s w : State) : Regs :=
  [(2059,bit128 (tid t)),(2058,tid t),(2057,ind (block t%2 ≠ 1))] ++ r2654 D t i s w

theorem s2572 (h : Active D t)
    (cont : ∀ w, Knows w (r2572 D t i z s u v a) →
      Values (S.prog.env t) w 2520 2600 →
      (script t done).Walk t (round 2) n 2600 m (r2652 D t i z s u v a w) f log) :
    (script t done).Walk t (round 2) (n+80) 2520 m (r2572 D t i z s u v a) f log := by
  refine Segment.run h 80 (dotKeys 2293 ++ halfCols 2277 ++
    [2244,2243,2235,2234,2233,2059,2058,2057] ++ dsCols 2187 ++ expCols 1909 ++ 1398::frameKeys)
    (dsCols 2359) rfl (by decide +kernel) ?_
  exact cont

theorem s2652 (h : Active D t)
    (cont : ∀ b, (script t done).Walk t (round 2) n 2601 (m+1)
      (r2505 D t i s w) f (Reduce.tcWrite t m 2600 (writeCol t 1 1) b (products 2359 w) :: log)) :
    (script t done).Walk t (round 2) (n+1) 2600 m (r2652 D t i z s u v a w)
      (a2652 t ++ f) log := by
  refine h.tcStore (ws:=products 2359 w) rfl rfl rfl rfl rfl
    (write_bound t (by decide) (by decide)) ?_
  intro b
  exact Go.sel (by trivial) (cont b)

theorem reusing (h : Active D t)
    (cont : ∀ x, (script t done).Walk t (round 2) n 2604 m (r2505 D t i s w) f
      (proxy :: pollRecord (sharedBytes (block t) 104 8) .cluster (Phase.odd .parity ((i+1)%2)) x :: log)) :
    (script t done).Walk t (round 2) (n+3) 2601 m (r2505 D t i s w) (reuse t i ++ f) log := by
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=104) (by decide)) ?_
  refine h.poll rfl rfl (addr:=base t+104) (Load.localDisp h (p:=104) (by decide)) rfl
    (h.shared_mbar (p:=104) (by decide) rfl) rfl ?_
  intro x
  refine plain h rfl rfl ?_
  exact Go.sel (by trivial) (cont x)

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2500
#print axioms Lachesis.Backward.Main.Compute.s2652
#print axioms Lachesis.Backward.Main.Compute.reusing
