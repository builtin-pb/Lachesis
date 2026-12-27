import Kernels.SparseAttention.Cancel
import Proofs.Kit.Flow.Arith

/-! # Reading the scheduler's reply

Six occurrences have the same six instructions. The three coordinate
queries are guarded. On failure none of their destinations is written. -/

namespace Lachesis.SparseAttention
open Front Flow

theorem response_phase (p : Nat) : Phase.odd .parity (p%2) = ((p+1)%2 == 0) := by
  rw [Phase.odd, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  omega

theorem flip_phase (p : Nat) : AluOp.apply (.xor 32) [p%2,1] = (p+1)%2 := by
  rw [a_flip (by omega) (by decide)]
  omega

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {n pc m raw : Nat} {b : Regs} {q : Tree}

def replyRegs (b : Regs) (u x raw : Nat) : Option Nat → Regs
  | none => (u+2,0)::(u+1,0)::(u,raw)::b
  | some r => (u+4,0)::(u+3,0)::(x,r)::(u+2,1)::(u+1,1)::(u,raw)::b

theorem interpret (h : Setup k d) {u x : Nat} {a : Src Nat} {next : Option Nat}
    (ans : clcAnswer k.clusters raw = some next) (hp : pc+5 < Site.length)
    (c₀ : line pc = (none, .ld .weak (.sp .shared) 16 [u] a))
    (c₁ : line (pc+1) = (none, .clcQuery (u+1) (.reg u) 64 none))
    (c₂ : line (pc+2) = (none, .alu .selp (u+2) [.imm 1, .imm 0, .reg (u+1)]))
    (c₃ : line (pc+3) = (some (u+1,true), .clcQuery x (.reg u) 64 (some (0,32))))
    (c₄ : line (pc+4) = (some (u+1,true), .clcQuery (u+3) (.reg u) 64 (some (32,16))))
    (c₅ : line (pc+5) = (some (u+1,true), .clcQuery (u+4) (.reg u) 64 (some (48,16))))
    (hx : x < u) (ha : opd 0 b a = some (adr 230688))
    (cont : Walk (env k d t) n (pc+6) m (replyRegs b u x raw next) q) :
    Walk (env k d t) (n+6) pc m b
      (Tree.fixed 16 [smBytesAt t.1 230688 16] (fun _ => raw) q) := by
  have T := h.ofText t
  have f₁ : (u == u+1) = false := beq_eq_false_iff_ne.mpr (by omega)
  refine reply h (Nat.blt_eq.mpr (by omega)) c₀ ha ?_
  refine query h (raw := raw) (Nat.blt_eq.mpr (by omega)) c₁ (by simp [opd]) ?_
  cases next with
  | none =>
    rw [answer_no ans]
    refine Go.alu T (Nat.blt_eq.mpr (by omega)) c₂
      (ns := [1,0,0]) (by simp [vals, opd]) rfl rfl (w := 0) rfl ?_
    have hg : ((u+2,0)::(u+1,0)::(u,raw)::b).lookup (u+1) = some 0 := by
      simp [List.lookup_cons, f₁]
    refine Go.skip T (Nat.blt_eq.mpr (by omega)) c₃ (fun _ hs => by rw [hs.guard hg]; rfl) ?_
    refine Go.skip T (Nat.blt_eq.mpr (by omega)) c₄ (fun _ hs => by rw [hs.guard hg]; rfl) ?_
    exact Go.skip T (Nat.blt_eq.mpr hp) c₅ (fun _ hs => by rw [hs.guard hg]; rfl) cont
  | some r =>
    obtain ⟨yes,ex,ey,ez,_⟩ := h.answer_yes ans
    rw [yes]
    refine Go.alu T (Nat.blt_eq.mpr (by omega)) c₂
      (ns := [1,0,1]) (by simp [vals, opd]) rfl rfl (w := 1) rfl ?_
    have f₂ : (u == u+2) = false := beq_eq_false_iff_ne.mpr (by omega)
    have f₃ : (u == u+3) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h₀ : (u == x) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h₁ : (u+1 == x) = false := beq_eq_false_iff_ne.mpr (by omega)
    refine coordinate h (Nat.blt_eq.mpr (by omega)) c₃ ?_ ?_ yes ex ?_
    · simp [List.lookup_cons, f₁]
    · simp [opd, List.lookup_cons, f₂, f₁]
    refine coordinate h (Nat.blt_eq.mpr (by omega)) c₄ ?_ ?_ yes ey ?_
    · simp [List.lookup_cons, h₁, f₁]
    · simp [opd, List.lookup_cons, h₀, f₂, f₁]
    refine coordinate h (Nat.blt_eq.mpr hp) c₅ ?_ ?_ yes ez cont
    · simp [List.lookup_cons, h₁, f₂, f₁]
    · simp [opd, List.lookup_cons, h₀, f₃, f₂, f₁]

end Walk
end Lachesis.SparseAttention
