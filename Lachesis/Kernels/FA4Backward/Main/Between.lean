import Kernels.FA4Backward.Main.Chunks
import Kernels.FA4Backward.Main.Issuer
import Kernels.FA4Backward.Main.Commit
import Kernels.FA4Backward.Main.Signal
import Kernels.FA4Backward.Main.Counted

/-! # The waits, commits and fences between paired products

The warp's issue lane reports each milestone to both blocks. Only the
election consumes a meeting. An acquisition belongs to every lane.
Temporary registers used here are all above the live set. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow Chunks

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {pc m n k p r l q : Nat} {b : Regs} {done : List Record → Prop}
  {log : List Record} {f : List Act}

theorem Chunks.Live.up {j : Nat} (h : Live l b) (le : l ≤ j) : Live j b := by
  refine ⟨List.all_eq_true.mpr ?_,h.2⟩
  intro z hz
  exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp h.1 z hz)) le)

theorem Chunks.Live.drop (h : Live l b) (le : l ≤ r) (x : Nat) :
    Keeps ((r,x)::b) b := restore h (args:=[]) True.intro 1 rfl (by simpa using le)

namespace Issuer

def waitAt (t : S.Thread) (p q : Nat) :=
  Act.poll (sharedBytes (block t) p 8) .cluster (Phase.odd .parity q) (pollOrder p)

def report (D : Setup S) (t : S.Thread) (pc p : Nat) :=
  picked D t pc [.commitBoth t p]

def fence := fixed ⟨[[.fence (.thread .release .cluster)]],[]⟩

theorem waitAt_step (h : Active D t) {d g : Reg} (hb : Live l b)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.waitLoop (pollOrder p) .cluster d (.disp r 32 0) .parity
      (.reg g) [] d false (some (.imm 10000000))))
    (addr : b.lookup r = some (base t+p)) (bit : b.lookup g = some q)
    (hd : l ≤ d) (room : p+8 ≤ 231424) (al : p%8 = 0)
    (cont : ∀ z, (script t done).Walk t (round k) n (pc+1) m b f z) :
    (script t done).Walk t (round k) (n+1) pc m b (waitAt t p q :: f) log := by
  refine h.poll hp hc (addr:=base t+p) ?_ bit (h.shared_mbar room al) rfl ?_
  · rw [opd,addr]
    exact congrArg some (ofInt_add (a:=base t+p) (j:=0) (by omega) (h.shared_lt (by omega)))
  intro u
  exact Go.sel (hb.drop hd 1) (cont _)

theorem multicast (h : Active D t) (he : block t%2 = 0)
    {a d g r' : Reg} {z : Int} {j : Nat}
    (hb : Live l b)
    (hp : Nat.blt (pc+4) 3164 = true)
    (hc : backward.line pc = (none,.elect d a (.imm full)))
    (neg : backward.line (pc+1) = (none,.alu (.not 1) g [.reg a]))
    (br : backward.line (pc+2) = (some (g,true),.bra (pc+5)))
    (mov : backward.line (pc+3) = (none,.alu .mov r' [.imm 3]))
    (issue : backward.line (pc+4) = (none,.commit (.disp r 32 z) (some (.reg r'))))
    (fresh : l ≤ g ∧ l ≤ a ∧ l ≤ d ∧ l ≤ r' ∧ r ≠ r')
    (addr : b.lookup r = some (base t + j)) (off : (j : Int)+z = p)
    (room : p+8 ≤ 231424) (al : p%8 = 0) :
    Span t pc (pc+5) k k b b 1 (report D t pc p) := by
  have small := Nat.blt_eq.mp hp
  obtain ⟨hg,ha,hd,hr,ne⟩ := fresh
  intro nn mm ll ff dd cc
  refine Span.pick (g:=[.commitBoth t p]) h (Nat.blt_eq.mpr (by omega)) hc neg br (by omega)
    (elect_keep hb hg ha hd) ?_ cc
  intro n m log f done cont
  rw [show pc+5-(pc+3)=2 by omega]
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) mov (ns:=[3]) (w:=3) rfl rfl rfl rfl ?_
  refine h.commit he hp issue ?_ (by simp [opd]) room al ?_
  · have baseEq : ((r',3)::b).lookup r = some (base t+j) := by
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,addr]
    rw [opd,baseEq]
    exact congrArg some (ofInt_add (a:=base t+j) (j:=z) (by omega) (h.shared_lt (by omega)))
  intro u
  exact Go.sel (hb.drop hr 3) (cont _)

end Issuer
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Issuer.multicast
