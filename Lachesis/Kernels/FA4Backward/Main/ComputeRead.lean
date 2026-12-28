import Kernels.FA4Backward.Main.ComputeColumns
import Kernels.FA4Backward.Main.FinalPiece
import Kernels.FA4Backward.Main.ComputeMask
import Kernels.FA4Backward.Main.ReduceRead

/-! # Reading S

Two 32-column loads. A true register dependence suffices for the
packs at 1714 and 1731 (S:41400–05). All memory handoffs are later
than the explicit waits. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Chunks
open Reduce (Fragment tcRead word)

def tcBefore : Record := ⟨[[.fence .tcBefore]],[]⟩
def tcAfter : Record := ⟨[[.fence .tcAfter]],[]⟩
def proxy : Record := ⟨[[.fence (.proxy (.sp .shared))]],[]⟩

def ctaWait (t : S.Thread) (p v : Nat) :=
  Act.poll (sharedBytes (block t) p 8) .cta (Phase.odd .parity v)

def a1723 (t : S.Thread) (i : Nat) : List Act :=
  [ctaWait t 32 (i%2),Issuer.waitAt t 64 (i%2),Issuer.after]

def r1735 (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(1289,Reduce.address t (readCol t 0 1)),(1288,Reduce.address t (readCol t 0 0))] ++
    frame D t i

theorem s1723 (h : Active D t) :
    Final.Piece t 1701 1713 (frame D t i) (r1735 D t i) 0 (a1723 t i) := by
  intro n m log f done cont
  have tx := h.text
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  iterate 4 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=score (tid t)) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addresses h).2.1 ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (h.offset (p:=32) (by decide)) ?_
  refine h.poll rfl rfl (addr:=base t+32) (Load.localDisp h (p:=32) (by decide)) rfl
    (h.shared_mbar (p:=32) (by decide) rfl) rfl ?_
  intro u
  refine Go.alu tx rfl rfl rfl rfl rfl (h.offset (p:=64) (by decide)) ?_
  refine h.poll rfl rfl (addr:=base t+64) (Load.localDisp h (p:=64) (by decide)) rfl
    (h.shared_mbar (p:=64) (by decide) rfl) rfl ?_
  intro v
  refine plain h rfl rfl ?_
  rw [(addresses h).1]
  refine Go.sel (b':=r1735 D t i) (by trivial) ?_
  exact cont [pollRecord (sharedBytes (block t) 32 8) .cta (Phase.odd .parity (i%2)) u,
    pollRecord (sharedBytes (block t) 64 8) .cluster (Phase.odd .parity (i%2)) v .relaxed,
    ⟨[[.fence .tcAfter]],[]⟩] rfl trivial

def xPair (p : Fragment) (j : Nat) : Nat :=
  if j < 1374 then p.pair (2*(1341-j)) else p.pair (32+2*(1389-j))

theorem pair_val (p : Fragment) (g j : Nat) (hg : g < 2) (hj : j < 16) :
    xPair p (1341+48*g-j) = p.pair (32*g+2*j) := by
  unfold xPair
  split <;> congr 1 <;> omega

def a1735 (t : S.Thread) : List Act :=
  [.tcLoad t 1713 (readCol t 0 0),.tcLoad t 1730 (readCol t 0 1)]

def readLog (t : S.Thread) (m : Nat) (p : Fragment) (log : List Record) :=
  tcRead t (m+1) 1730 (readCol t 0 1) p.u' :: tcRead t m 1713 (readCol t 0 0) p.u :: log

def r1769 (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) :=
  values pairs (xPair p) ++ frame D t i

theorem frame_live (D : Setup S) (t : S.Thread) (i : Nat) : Live 1283 (frame D t i) :=
  ⟨rfl,by trivial⟩

theorem s1735 (h : Active D t)
    (cont : ∀ p, (script t done).Walk t (round 2) n 1747 (m+2) (r1769 D t i p) f
      (readLog t m p log)) :
    (script t done).Walk t (round 2) (n+34) 1713 m (r1735 D t i)
      (a1735 t ++ f) log := by
  have live := frame_live D t i
  refine h.tcLoad (d:=1294) rfl rfl rfl (read_bound t (by decide) (by decide)) ?_
  intro a b
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 31) (word a b 30)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 29) (word a b 28)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 27) (word a b 26)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 25) (word a b 24)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 23) (word a b 22)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 21) (word a b 20)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 19) (word a b 18)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 17) (word a b 16)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 15) (word a b 14)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 13) (word a b 12)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 11) (word a b 10)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 9) (word a b 8)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 7) (word a b 6)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 5) (word a b 4)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 3) (word a b 2)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word a b 1) (word a b 0)) rfl ?_
  refine h.tcLoad (d:=1342) rfl rfl rfl (read_bound t (by decide) (by decide)) ?_
  intro c d
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 31) (word c d 30)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 29) (word c d 28)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 27) (word c d 26)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 25) (word c d 24)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 23) (word c d 22)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 21) (word c d 20)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 19) (word c d 18)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 17) (word c d 16)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 15) (word c d 14)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 13) (word c d 12)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 11) (word c d 10)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 9) (word c d 8)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 7) (word c d 6)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 5) (word c d 4)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 3) (word c d 2)) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=cat 32 (word c d 1) (word c d 0)) rfl ?_
  let p : Fragment := ⟨a,b,c,d⟩
  exact Go.sel (retain live (args:=[]) (save:=values pairs (xPair p)) True.intro
    98 rfl rfl (by trivial)) (cont p)

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s1735
