import Kernels.FA4Backward.Main.Span
import Kernels.FA4Backward.Main.Shared

/-! # Fresh barrier words in the issuing CTA

Every init uses an aligned eight-byte interval in the dynamic array.
The count below is the exact count from an immediate or the CTA rank. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {n pc m p k j : Nat}
    {b : Regs} {f : List Act} {done : List Record → Prop} {log : List Record}

def seed (t : S.Thread) (p : Nat) (c : MbCount) : Record :=
  ⟨[[.acc ⟨sharedBytes (block t) p 8,.fresh c⟩]],[]⟩

theorem plant (h : Active D t) {r : Src Reg} {a : Reg} {d : Int}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.mbInit (.disp a 32 d) r))
    (c : MbCount) (hv : opd ((block t%2)*PTX.ctaSharedWindow) b r = some c.val)
    (ha : b.lookup a = some (base t + p)) (add : (p : Int)+d = j)
    (room : j+8 ≤ 231424) (al : j%8 = 0)
    (cont : (script t done).Walk t (round k) n (pc+1) m b f (seed t j c::log)) :
    (script t done).Walk t (round k) (n+1) pc m b (fixed (seed t j c)::f) log := by
  refine fixed_step h hp hc ?_ simple_access cont
  intro s hs u v
  have addr := h.shared_disp (hs.kn ha) add (by omega)
  have lim := c.property.2
  have valid : mbCount (c.val % 2^32) = some c := by
    rw [Nat.mod_eq_of_lt (by omega : c.val < 2^32),mbCount,dite_eq_left c.property]
  simp only [Instr.step,addr,Option.bind_eq_bind,Option.bind_some,h.shared_mbar room al,
    hs.kn.opd h.text hv,valid]
  rfl

theorem Active.offset (h : Active D t) (hp : p < 231424) :
    AluOp.apply (.add 32) [base t,p] = base t + p := Nat.mod_eq_of_lt (h.shared_lt hp)

theorem Active.warp_ne (h : Active D t) (hp : p < 2^32) :
    AluOp.apply (.setp .ne 32 false) [warp t,p] = ind (warp t ≠ p) := by
  have ht := (D.main_bounds t h.launch).1
  rw [a_ne,Nat.mod_eq_of_lt (by unfold warp; omega : warp t < 2^32),Nat.mod_eq_of_lt hp]

theorem Span.run {i j v w x : Nat} {c : Regs} {g : List Act}
    (s : Span t i j v w b c x g)
    (cont : ∀ l, (script t done).Walk t (round w) n j (m+x) c f l) :
    (script t done).Walk t (round v) (n+(j-i)) i m b (g++f) log := s cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.plant
