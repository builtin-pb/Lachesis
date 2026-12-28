import Kernels.FA4Backward.Post.Bank
import Kernels.FA4Backward.Steps
import Proofs.Kit.Realizable.Front.LayoutDecode

/-! # The three instructions that permute a shared vector address

Both sides of the barrier use the same shifts, mask and XOR. Each
instance preserves the registers below its temporaries, so the next
one needs only the invariant on that part of the register file. -/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

variable {S : Launches} {t : S.Thread} {A : Type} {p : Script A}
  {K : State → Prop} {f : List A} {l : List Record} {line : Nat → Flow.Line}
  {N n m pc d a r i v : Nat} {b b' : Regs}

def Below (d : Nat) (b b' : Regs) := ∀ j < d, b'.lookup j = b.lookup j

theorem lookup_low {j : Nat} (h : j < d) :
    ((d,v)::b).lookup j = b.lookup j := by
  simp only [List.lookup_cons,show (j == d) = false by simpa using h.ne]

theorem Below.keep (hb : Below d b b') (bound : ∀ z ∈ b, z.1 < d)
    (go : p.Walk t K n pc m b f l) :
    p.Walk t K n pc m b' f l := by
  intro s hs
  refine go s ⟨hs.pc,hs.mt,?_,hs.rest⟩
  intro j w hit
  have hm := Lachesis.Realizable.Layout.lookup_mem hit
  exact hs.kn (by rw [hb j (bound _ hm),hit])

structure Permutes (line : Nat → Flow.Line) (pc d a : Nat) : Prop where
  shr : line pc = (none,.alu (.shr 32 false) d [.reg a,.imm 3])
  mask : line (pc+1) = (none,.alu (.and 32) (d+1) [.reg d,.imm 112])
  xor : line (pc+2) = (none,.alu (.xor 32) (d+2) [.reg (d+1),.reg a])

theorem permute (tx : OfText (S.prog.env t) line N 0) (room : pc+3 ≤ N)
    (code : Permutes line pc d a) (low : a < d)
    (addr : b.lookup a = some (plain r i)) (hr : r < 128) (hi : i < 16)
    (cont : ∀ z, Below d b z → z.lookup (d+2) = some (bank r i) →
      p.Walk t K n (pc+3) m z f l) :
    p.Walk t K (n+3) pc m b f l := by
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.shr
    (ns:=[plain r i,3]) (by simp [vals,opd,addr]) rfl rfl rfl ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.mask
    (ns:=[AluOp.apply (.shr 32 false) [plain r i,3],112])
    (by simp [vals,opd]) rfl rfl rfl ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.xor
    (ns:=[AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [plain r i,3],112],plain r i])
    (by simp only [vals,opd,lookup_low low,lookup_low (show a < d+1 by omega),addr]; simp)
    rfl rfl (swizzle hr hi) ?_
  apply cont
  · intro j hj
    rw [lookup_low (by omega),lookup_low (by omega),lookup_low hj]
  simp

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.permute
