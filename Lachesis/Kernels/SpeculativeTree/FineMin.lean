import Kernels.SpeculativeTree.FineMeet
import Kernels.SpeculativeTree.FinalSharedAccess

/-! # A relaxed shared atomicMin at a comparison edge

The destination register never becomes an operand. The event keeps the
read value for consistency and requires no hypothesis on it here. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (dynName bytes)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m dst pred src z : Nat} {b : Regs} {rs : List (Nat × Record)}

def takeMin (t : S.Thread) (z : Nat) (old : Val) : Record :=
  ⟨[[.acc ⟨bytes t dynName 2048,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.min 32 true)) [z] 4) (some .ret) old⟩]],[]⟩

def more (change : Bool) : Nat := if change then 1 else 0

def propose (t : S.Thread) (j z : Nat) (change : Bool) (old : Val) :=
  if change then [(j+1,takeMin t z old)] else []

include H
set_option maxHeartbeats 500000

theorem update (ht : t.1.val%3 = 2) (p : T.Walk i j pc m b rs)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.atom (.strong (.relaxed,.relaxed) .gpu)
      (.sp .shared) 4 (.alu (.min 32 true)) dst (.shared 9232) [.reg src]))
    (hz : z < 2^32) (hv : b.lookup src = some z) (hd : b.lookup dst = none) :
    ∃ v, T.Walk i (j+1) (pc+1) m b (rs ++ [(j,takeMin t z v)]) := by
  have h := H.final_text (t:=t) ht
  have mem := FinalShared.dyn_bytes H ht (k:=4) (o:=2048) (by decide) (by decide) rfl rfl
  let op : Instr Reg := .atom (.strong (.relaxed,.relaxed) .gpu)
    (.sp .shared) 4 (.alu (.min 32 true)) dst (.shared 9232) [.reg src]
  have step (u : Told) (c : Pick) : Instr.step (S.prog.env t) (T.state j) u c op =
      some (takeMin t z (u.own 0),((T.state j).set dst (reply u c 0)).adv) := by
    have ha : opd 0 b (.shared 9232) = some (7184+2048) := rfl
    have hw : vals 0 b [.reg src] = some [z] := by simp [vals,opd,hv]
    simp only [op,Instr.step,p.here.kn.opd h ha,p.here.kn.opds h hw,Option.bind_eq_bind,
      Option.bind_some,mem,List.map_cons,List.map_nil,show z % 2^(8*4) = z from Nat.mod_eq_of_lt hz]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  refine ⟨_,p.path.act (p.live h hp) hr,?_⟩
  rw [hz]
  have q := (p.here.set dst (reply u c 0)).next
  refine ⟨q.pc,q.mt,?_,trivial⟩
  intro x v hx
  have ne : x ≠ dst := by intro e;rw [e,hd] at hx;contradiction
  apply q.kn
  simp only [List.lookup_cons,show (x == dst) = false from Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h)),hx]

theorem conditional (ht : t.1.val%3 = 2) {change : Bool} (p : T.Walk i j pc m b rs)
    (hp : Nat.blt (pc+1) 681 = true)
    (hb : finalText.line pc = (some (pred,true),.bra (pc+2)))
    (hc : finalText.line (pc+1) = (none,.atom (.strong (.relaxed,.relaxed) .gpu)
      (.sp .shared) 4 (.alu (.min 32 true)) dst (.shared 9232) [.reg src]))
    (hr : b.lookup pred = some (ind (¬change)))
    (hz : z < 2^32) (hv : b.lookup src = some z) (hd : b.lookup dst = none) :
    ∃ v, T.Walk i (j+1+more change) (pc+2) m b (rs ++ propose t j z change v) := by
  have h := H.final_text (t:=t) ht
  have q := p.branch h (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.blt_eq.mp hp))) hb hr
  cases change
  · refine ⟨.num 0,?_⟩
    rw [show propose t j z false (.num 0) = [] by rfl,List.append_nil]
    exact q
  · exact update H ht q hp hc hz hv hd

end Lachesis.SpeculativeTree.Fine
