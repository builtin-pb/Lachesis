import Kernels.GatedDelta.LoaderPage
import Kernels.GatedDelta.LoaderProxy

/-! # The stage counters and parity bits of the three input rings

An absolute ordinal counts all earlier chunks, including those of
earlier tasks. Each stage advances after the arrival. The parity bit
flips on the transition from the last stage to zero. -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

def par (x : Channel) (z : Nat) := 1 - z / x.depth % 2

theorem parity (x : Channel) (z : Nat) :
    Phase.odd .parity (par x z) = (z/x.depth%2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one (z/x.depth) with h | h <;> simp [Phase.odd, par, h]

theorem depth (x : Channel) : x.depth ≤ 5 := by cases x <;> decide
theorem base (x : Channel) : x.base ≤ 528 := by cases x <;> decide

theorem wrap (x : Channel) (z : Nat) :
    let a := z%x.depth+1
    let p := ind (a = x.depth)
    AluOp.apply .selp [0,a,p] = (z+1)%x.depth ∧
      AluOp.apply (.xor 32) [par x z,AluOp.apply .selp [1,0,p]] = par x (z+1) := by
  have hd : x.depth = 1 ∨ x.depth = 2 ∨ x.depth = 3 ∨ x.depth = 4 ∨ x.depth = 5 :=
    by have := x.depth_pos; have := depth x; omega
  dsimp only
  rw [a_sel_ind, a_sel_ind]
  unfold par
  split
  · have hf : (z+1)%x.depth = 0 ∧ (z+1)/x.depth = z/x.depth+1 := by
      rcases hd with h | h | h | h | h <;> simp only [h] at * <;> omega
    rw [hf.1,hf.2]
    rcases Nat.mod_two_eq_zero_or_one (z/x.depth) with h | h
    · rw [h,show (z / x.depth + 1) % 2 = 1 by omega]
      exact ⟨rfl,rfl⟩
    · rw [h,show (z / x.depth + 1) % 2 = 0 by omega]
      exact ⟨rfl,rfl⟩
  · rw [a_xor_zero (by omega)]
    rcases hd with h | h | h | h | h <;> simp only [h] at * <;> omega

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc n m : Nat}
    {b : Regs} {q : Tree} {r s p : Nat}

structure Inc (x : Channel) (pc r s p u v a : Nat) : Prop where
  bound : Nat.blt (pc+4) Site.length = true
  disjoint : s < r ∧ p < r ∧ u ≠ p ∧ u ≠ r+1 ∧ p ≠ a
  add : line pc = (none,.alu (.add 32) r [.reg s,.imm 1])
  test : line (pc+1) = (none,.alu (.setp .eq 32 false) (r+1) [.reg r,.imm x.depth])
  stage : line (pc+2) = (none,.alu .selp u [.imm 0,.reg r,.reg (r+1)])
  bit : line (pc+3) = (none,.alu .selp a [.imm 1,.imm 0,.reg (r+1)])
  flip : line (pc+4) = (none,.alu (.xor 32) v [.reg p,.reg a])

theorem advance (h : Setup k d) (x : Channel) (z : Nat) {u v a : Nat}
    (code : Inc x pc r s p u v a)
    (hs : b.lookup s = some (z%x.depth)) (hp : b.lookup p = some (par x z))
    (cont : Walk (env k d t) n (pc+5) m
      ((v,par x (z+1))::(a,AluOp.apply .selp [1,0,ind (z%x.depth+1 = x.depth)])::
       (u,(z+1)%x.depth)::(r+1,ind (z%x.depth+1 = x.depth))::(r,z%x.depth+1)::b) q) :
    Walk (env k d t) (n+5) pc m b q := by
  have lim := Nat.blt_eq.mp code.bound
  obtain ⟨h3,h4,h5,h6,h7⟩ := code.disjoint
  have := depth x
  have := Nat.mod_lt z x.depth_pos
  have h1 : z%x.depth+1 < 2^32 := by omega
  have h2 : x.depth < 2^32 := by omega
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.add
    (ns := [z%x.depth,1]) (by simp [vals,opd,hs]) rfl rfl
    (w := z%x.depth+1) (by rw [a_add, Nat.mod_eq_of_lt h1]) ?_
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.test
    (ns := [z%x.depth+1,x.depth]) (by simp [vals,opd]) rfl rfl
    (w := ind (z%x.depth+1 = x.depth)) (by rw [a_eq,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2]) ?_
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.stage
    (ns := [0,z%x.depth+1,ind (z%x.depth+1 = x.depth)])
    (by simp (disch := omega) only [vals,opd,regPush,ite_true,ite_eq_right]) rfl rfl (wrap x z).1 ?_
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.bit
    (ns := [1,0,ind (z%x.depth+1 = x.depth)])
    (by simp (disch := omega) only [vals,opd,regPush,ite_true,ite_eq_right]) rfl rfl rfl ?_
  exact Go.alu (h.ofText t) code.bound code.flip
    (ns := [par x z,AluOp.apply .selp [1,0,ind (z%x.depth+1 = x.depth)]])
    (by simp (disch := omega) only [vals,opd,regPush,ite_true,ite_eq_right,hp]) rfl rfl (wrap x z).2 cont

structure Await (x : Channel) (pc r s p : Nat) : Prop where
  bound : Nat.blt (pc+3) Site.length = true
  disjoint : 95 < r ∧ p < r
  shift : line pc = (none,.alu (.shl 32) r [.reg s,.imm 3])
  plus : line (pc+1) = (none,.alu (.add 32) (r+1) [.reg 95,.reg r])
  back : line (pc+2) = (none,.alu (.add 32) (r+2) [.reg (r+1),.imm (x.base+8*x.depth)])
  wait : line (pc+3) = (none,.waitLoop .acquire .cta (r+3) (.disp (r+2) 32 0) .parity
    (.reg p) [] (r+3) false (some (.imm 10000000)))

theorem await (h : Setup k d) (x : Channel) (z : Nat)
    (code : Await x pc r s p)
    (low : b.all (fun y => y.1 < r) = true)
    (ha : b.lookup 95 = some 1024)
    (hs : b.lookup s = some (z%x.depth)) (hp : b.lookup p = some (par x z))
    (cont : Walk (env k d t) n (pc+4) m ((r+1,adr (8*(z%x.depth)))::b) q) :
    Walk (env k d t) (n+4) pc m b (Tree.wait t.1 (x.word true z) (z/x.depth) q) := by
  have lim := Nat.blt_eq.mp code.bound
  obtain ⟨h3,h4⟩ := code.disjoint
  have := depth x
  have := base x
  have hm := Nat.mod_lt z x.depth_pos
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.shift (ns := [z%x.depth,3])
    (by simp [vals,opd,hs]) rfl rfl (w := 8*(z%x.depth)) (by rw [a_shl (P := 8) rfl]; omega) ?_
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.plus
    (ns := [1024,8*(z%x.depth)]) (by simp (disch := omega) only [vals,opd,regPush,ite_true,ite_eq_right,ha])
    rfl rfl (w := adr (8*(z%x.depth))) (by rw [a_add]; unfold adr; omega) ?_
  refine Go.alu (h.ofText t) (Nat.blt_eq.mpr (by omega)) code.back
    (ns := [adr (8*(z%x.depth)),x.base+8*x.depth]) (by simp [vals,opd])
    rfl rfl (w := adr (x.word true z).off) ?_ ?_
  · rw [a_add]
    simp only [adr, Channel.word, MbWord.off, ↓reduceIte]
    omega
  refine Walk.wait h code.bound code.wait ?_ ?_ rfl hm (parity x z) ?_
  · simp only [opd,regPush,ite_true]
    change some (ofInt 32 ((adr (x.word true z).off : Int) + 0)) = _
    rw [Int.add_zero]
    rw [ofInt_nat]
    simp only [adr, Channel.word, MbWord.off, ↓reduceIte]
    omega
  · simp (disch := omega) only [opd,regPush,ite_eq_right,hp]
  · refine Walk.select (base := b) (keep := [(r+1,adr (8*(z%x.depth)))]) 4 r cont low
      (by simp) rfl ?_
    exact ⟨by simp (disch := omega) only [regPush,ite_true,ite_eq_right], trivial⟩

end Lachesis.GatedDelta.Loader
