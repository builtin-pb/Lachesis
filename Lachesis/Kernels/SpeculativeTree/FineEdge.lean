import Kernels.SpeculativeTree.FineFlag

/-! # PC 573–581. The first token compares against false or the
preceding thread's last comparison. The other three compare locally. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

def flagRead (t : S.Thread) (v : Val) := Dispatch.oneRead (byte t (t.2.2.val-1)) v

structure EdgeReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  prev : t.2.2.val ≠ 0 → ∀ v, allow (flagRead t v) ↔
    v = .num (back x t.2.1.val c (t.2.2.val-1))
  sync : BarAt (S:=S) t (warpMeets t+1) 581 allow

def edgeSteps (t : S.Thread) := if t.2.2.val = 0 then 6 else 7

def edgeEvents (x : Batch) (t : S.Thread) (c j : Nat) (d : Told) :=
  (if t.2.2.val = 0 then [] else
    [(j+4,flagRead t (.num (back x t.2.1.val c (t.2.2.val-1))))]) ++
  [(j+(edgeSteps t-1),Dispatch.barrier (S:=S) t (warpMeets t+1) 581 d)]

def at582 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let b := t.2.1.val
  let z := base c t.2.2.val
  [(526,ind (¬changeAt x b c z)),(525,ind (changeAt x b c (z+2))),(524,ind (changeAt x b c (z+3))),
   (511,ind (hit x b c z)),(514,ind (hit x b c (z+1)))] ++ at595 x t c y

private theorem xor_hit (p q : Bool) :
    (AluOp.xor 1).apply [ind p,ind q] = ind (p ^^ q) := by
  cases p <;> cases q <;> rfl

theorem xor_step {c z : Nat} (x : Batch) (b : Nat) (hz : 4096*c ≤ z) :
    (AluOp.xor 1).apply [ind (hit x b c (z+1)),ind (hit x b c z)] =
      ind (changeAt x b c (z+1)) := by
  rw [xor_hit,changeAt,decide_eq_true (show 4096*c < z+1 by omega),Bool.true_and,Nat.add_sub_cancel]

private theorem eq_earlier {u : Nat} (x : Batch) (b c : Nat) (hu : u ≠ 0) :
    (AluOp.setp .eq 16 false).apply [back x b c (u-1), ind (hit x b c (base c u))] =
      ind (¬changeAt x b c (base c u)) := by
  rw [changeAt,decide_eq_true (show 4096*c < base c u by unfold base; omega),Bool.true_and,
    show base c u - 1 = base c (u-1)+3 by unfold base;omega,back]
  cases hit x b c (base c u) <;> cases hit x b c (base c (u-1)+3) <;> rfl

private theorem known_byte {w : Nat} (ok : ∀ v, allow (flagRead t v) ↔ v = .num w) :
    Dispatch.Known (Follows (S:=S) t.1 allow) (byte t (t.2.2.val-1)) w := by
  intro v
  refine ⟨fun h => (ok _).mp h.2.2,fun he => ⟨?_,by simp [Dispatch.oneRead,refused],(ok _).mpr he⟩⟩
  intro j p off n y _ _ he
  simp only [Dispatch.oneRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at he
  have := congrArg (fun xs => xs[0]?) he.1
  cases n <;> simp [byte,AllReduce.sharedBytes,paramBytes] at this

set_option maxHeartbeats 900000
set_option maxRecDepth 8192
include H

theorem edges (ht : t.1.val%3 = 2) (ok : EdgeReads (S:=S) x t c allow)
    (p : T.Walk j j 573 (warpMeets t+1) (at573 x t c y) []) :
    ∃ d, T.Walk j (j+edgeSteps t) 582 (warpMeets t+2) (at582 x t c y)
      (edgeEvents x t c j d) := by
  let b := t.2.1.val
  let u := t.2.2.val
  let z := base c u
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hz : 4096*c ≤ z := by unfold z base;omega
  have h := H.final_text (t:=t) ht
  have q := p.alu (ns:=[ind (hit x b c (z+3)),ind (hit x b c (z+2))]) h rfl rfl rfl rfl rfl
    (xor_step (c:=c) (z:=z+2) x b (by omega))
  have q := q.alu (ns:=[ind (hit x b c (z+2)),ind (hit x b c (z+1))]) h rfl rfl rfl rfl rfl
    (xor_step (c:=c) (z:=z+1) x b (by omega))
  have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq,not_not] at q
  by_cases hl : u = 0
  · rw [ite_eq_left hl] at q
    have first : changeAt x b c z = hit x b c z := by
      rw [changeAt,decide_eq_false (show ¬4096*c < z by unfold z base;omega)]
      simp
    have q := q.alu (ns:=[ind (hit x b c z)]) (w:=ind (¬changeAt x b c z))
      h rfl rfl rfl rfl rfl (by rw [first];exact ind_not)
    have q := q.jump h rfl rfl
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [edgeSteps,edgeEvents,show t.2.2.val = 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right hl] at q
    have q := q.alu (ns:=[1,0,ind (hit x b c z)]) (w:=ind (hit x b c z)) h rfl rfl rfl rfl rfl
      (a_sel_ind ..)
    have mem : (S.prog.env t).elems (.sp .shared) 1 1 (7184+(1024+(u-1))) =
        some [byte t (u-1)] := FinalShared.dynamic H ht (k:=1) (u:=1) (o:=1024+(u-1))
        (by decide) (by omega) (Nat.mod_one _) rfl
    have q := q.readKnown h rfl rfl
      (by exact congrArg some (ofInt_add (a:=7184+u) (j:=1023) (w:=32) (by omega) (by omega)))
      mem (known_byte (ok.prev hl)) (back_lt x b c (u-1))
    have q := q.alu (ns:=[back x b c (u-1),ind (hit x b c z)]) h rfl rfl rfl rfl rfl
      (eq_earlier x b c hl)
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [edgeSteps,edgeEvents,show t.2.2.val ≠ 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
