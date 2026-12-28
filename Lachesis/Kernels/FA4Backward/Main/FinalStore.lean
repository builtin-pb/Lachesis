import Kernels.FA4Backward.Main.FinalLayout
import Kernels.FA4Backward.Main.FinalPiece

/-! # From the TMEM replies to the vector stores

The eight instructions use the registers in increasing order. Their
payload remains a function of the very same `Told` and `Pick` as the
load. Keep the optional TC fence inside this slice of the record log.
-/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {x : Grad} {s j d pc n m : Nat} {b : Regs} {u : Told} {v : Pick}
    {log : List Record} {tail : List Act} {done : List Record → Prop}

def before : Record := ⟨[[.fence .tcBefore]],[]⟩

def writes (t : S.Thread) (x : Grad) :=
  (List.range 8).map fun j => Act.store4 t (offset t x j)

def vector (u : Told) (v : Pick) (j : Nat) :=
  (List.range 4).map fun r => Reduce.word u v (j*4+r)

def stores (t : S.Thread) (x : Grad) (u : Told) (v : Pick) :=
  (List.range 8).map fun j => Reduce.spill t (offset t x j) (vector u v j)

def burst (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :=
  Act.tcLoad t pc (column t x s) :: Act.tcWait t (pc+1) false ::
    writes t x

def readLog (t : S.Thread) (pc : Nat) (x : Grad) (s m : Nat)
    (u : Told) (v : Pick) (w : Told) : List Record :=
    Reduce.tcRead t m pc (column t x s) u ::
    sync t (m+1) (pc+1) 0 false w [[.asyncWait (.tc false)]] ::
    stores t x u v

def Captured (t : S.Thread) (pc : Nat) (x : Grad) (s m : Nat) (rs : List Record) : Prop :=
  ∃ u v w, rs = readLog t pc x s m u v w

def inputs (d j : Nat) : List (Src Reg) :=
  [.reg (d+4*j),.reg (d+4*j+1),.reg (d+4*j+2),.reg (d+4*j+3)]

private theorem emit (h : Active D t) (hj : j < 8) (room : pc + 8 ≤ 3164)
    (hc : backward.line (pc+j) = (none,.st .weak (.sp .shared) 4
      (.disp 2554 32 ((region x+2048*j : Nat) : Int)) (inputs d j)))
    (ptrEq : b.lookup 2554 = some (ptr t))
    (hv : vals (block t%2*PTX.ctaSharedWindow) b (inputs d j) = some (vector u v j))
    (cont : (script t done).Walk t (round 2) n (pc+j+1) m b tail
      (Reduce.spill t (offset t x j) (vector u v j)::log)) :
    (script t done).Walk t (round 2) (n+1) (pc+j) m b
      (.store4 t (offset t x j)::tail) log := by
  obtain ⟨fit,al⟩ := reach t x hj
  refine h.store4 (Nat.blt_eq.mpr (by omega)) hc ?_ hv rfl fit al cont
  rw [opd,ptrEq]
  exact congrArg some (disp h x hj)

theorem eight (h : Active D t) (room : pc + 8 ≤ 3164)
    (hc : ∀ j < 8, backward.line (pc+j) = (none,.st .weak (.sp .shared) 4
      (.disp 2554 32 ((region x+2048*j : Nat) : Int)) (inputs d j)))
    (ptrEq : b.lookup 2554 = some (ptr t))
    (hv : ∀ j < 8, vals (block t%2*PTX.ctaSharedWindow) b (inputs d j) = some (vector u v j))
    (cont : (script t done).Walk t (round 2) n (pc+8) m b tail
      ((stores t x u v).reverse ++ log)) :
    (script t done).Walk t (round 2) (n+8) pc m b (writes t x ++ tail) log := by
  refine emit (j:=0) h (by decide) room (hc 0 (by decide)) ptrEq (hv 0 (by decide)) ?_
  refine emit (j:=1) h (by decide) room (hc 1 (by decide)) ptrEq (hv 1 (by decide)) ?_
  refine emit (j:=2) h (by decide) room (hc 2 (by decide)) ptrEq (hv 2 (by decide)) ?_
  refine emit (j:=3) h (by decide) room (hc 3 (by decide)) ptrEq (hv 3 (by decide)) ?_
  refine emit (j:=4) h (by decide) room (hc 4 (by decide)) ptrEq (hv 4 (by decide)) ?_
  refine emit (j:=5) h (by decide) room (hc 5 (by decide)) ptrEq (hv 5 (by decide)) ?_
  refine emit (j:=6) h (by decide) room (hc 6 (by decide)) ptrEq (hv 6 (by decide)) ?_
  exact emit (j:=7) h (by decide) room (hc 7 (by decide)) ptrEq (hv 7 (by decide)) cont

theorem vector_at (u : Told) (v : Pick) (j : Nat) {r : Nat} (hr : r < 4) :
    (vector u v j)[r]? = some (Reduce.word u v (j*4+r)) := by
  rw [vector,List.getElem?_map,List.getElem?_range hr]; rfl

theorem offset_eq (t : S.Thread) (x : Grad) (j r : Nat) :
    offset t x j + 4*r = src t x + 4*(4*(tid t%128)+512*j+r) := by
  unfold offset
  omega

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.eight
