import Kernels.SparseAttention.SoftFinishBits
import Kernels.SparseAttention.SoftStart
import Kernels.SparseAttention.Remember
import Proofs.Kit.AluTotal

/-! # PC 1137–1163. The logarithm and the correction by the last center -/

namespace Lachesis.SparseAttention
open Front Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.sumRegs (t : Thread k) (r p i top shift u : Nat) : Regs :=
  [(1498,64),(1497,u),(1491,shift),(1482,t.2.val),(117,top),(129,i/3%2),
   (132,adr (8*(i%3))),(120,i)] ++ row t r p (i+1)

def Tree.softLog (u shift : Nat) (next : Nat → Tree) : Tree :=
  remember (fun f => ∃ l, LogWord u l ∧ G .fma [shift,ln2,l] (f 0)) fun f => next (f 0)

namespace Walk

private theorem firstCoeff {a b c w : Nat} (h : G .fma [a,b,c] w) : G .fma [b,a,c] w := by
  have comm (x y : Float.Ex) : x.mul y = y.mul x := by
    cases x <;> cases y <;> simp [Float.Ex.mul,Nat.mul_comm,add_comm,bne_comm]
  have eq : (op .fma).lanes [a,b,c] = (op .fma).lanes [b,a,c] := by
    rw [op,AluOp.lanes_flt_one,AluOp.lanes_flt_one]
    simp only [List.map_cons,List.map_nil,Float.Arith.eval]
    rw [comm]
  unfold op at eq
  simpa only [G,op,AluOp.gives,AluOp.unspec,AluOp.apply,eq] using h

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option pp.maxSteps 300

local macro "log_step" T:term:max y:ident e:ident : tactic =>
  `(tactic| refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $y $e => ?_)

theorem softLog (h : Setup k d) {r p i top shift u n m : Nat} {next : Nat → Tree} (hu : u < 2^32)
    (cont : ∀ z, z < 2^32 → Walk (env k d t) n 1164 m
      ((1526,z)::sumRegs t r p i top shift u) (next z)) :
    Walk (env k d t) (n+27) 1137 m (sumRegs t r p i top shift u) (Tree.softLog u shift next) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  log_step T scaled hs
  let tiny := cmp ⟨true,false,false,false⟩ u 0x00800000
  let x := if tiny then scaled else u
  have hx : x < 2^32 := by unfold x; split; exact AluOp.gives_f32_lt hs; exact hu
  refine Go.alu T rfl rfl rfl rfl rfl (w := x) (selectFlag _ _ _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (logAdd _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (logAnd _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  log_step T y hy
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  log_step T bad hb
  refine Go.alu T rfl rfl rfl rfl rfl (w := ind (0x7f7fffff < x))
    (by rw [a_gtu,Nat.mod_eq_of_lt hx]; rfl) ?_
  log_step T p1 h1
  log_step T p2 h2
  log_step T p3 h3
  log_step T p4 h4
  log_step T p5 h5
  log_step T p6 h6
  log_step T p7 h7
  log_step T p8 h8
  log_step T a ha
  log_step T b hB
  log_step T c hc
  refine Go.alu T rfl rfl rfl rfl rfl (selectFlag _ _ _) ?_
  log_step T f hf
  log_step T good hg
  refine Go.alu T rfl rfl rfl rfl rfl (a_sel_ind _ _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (selectFlag _ _ _) ?_
  refine remember h rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun z hz => ?_
  let l := if cmp ⟨false,true,false,false⟩ x 0 then negInf else
    if 0x7f7fffff < x then bad else good
  refine ⟨fun _ => z,⟨l,?_,hz⟩,?_⟩
  · refine ⟨x,?_,?_⟩
    · change if tiny then G .mul [u,0x4b000000] x else x = u
      unfold x
      split <;> first | exact hs | rfl
    · unfold l
      split
      · rfl
      split
      · exact hb
      refine ⟨y,fun j => [0xbe055027,p1,p2,p3,p4,p5,p6,p7,p8].getD j 0,a,b,c,f,
        hy,rfl,?_,ha,hB,hc,hf,hg⟩
      intro j hj
      interval_cases j
      exact firstCoeff h1
      exact h2
      exact h3
      exact h4
      exact h5
      exact h6
      exact h7
      exact h8
  · refine Go.sel ?_ (cont z (AluOp.gives_f32_lt hz))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
