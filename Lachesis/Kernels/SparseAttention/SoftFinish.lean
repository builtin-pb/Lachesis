import Kernels.SparseAttention.SoftCenter
import Kernels.SparseAttention.SoftFinishStore
import Kernels.SparseAttention.SoftFinishVote

/-! # End of the row for the four softmax warps

Each head gets both partial sums, but just its first warp writes
the maximum and log-sum-exp. Both sides continue to the live vote. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.finalRegs (t : Thread k) (r p i top total center : Nat) : Regs :=
  [(117,top),(118,total),(119,center),(120,i),(129,i/3%2),(132,adr (8*(i%3))),
   (210,t.2.val),(528,4*t.2.val),(532,other t)] ++ row t r p (i+1)

def Tree.softFinish (t : Thread k) (r p top total center : Nat) (next : Bool → Nat → Tree) : Tree :=
  let sum := if top%2^32 = negInf then 0 else total
  let shift := if top%2^32 = negInf then negInf else center
  wait t.1 229568 (p+1) <|
  store 4 [smBytesAt t.1 (230176+4*t.2.val) 4] [sum] <|
  bar t 1129 .all <|
  .ask (read [smBytesAt t.1 (230176+other t) 4] (fun _ _ => True)) fun v pick =>
  remember (fun f => G .add [sum,values 4 v pick 0] (f 0)) fun f =>
  param k 8 4 <|
  let q := softReciprocal t shift (f 0) next
  if t.2.val < 64 then softLog (f 0) shift fun z => softStats t r top z q else q

namespace Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.maxSteps 300

private theorem statsGate (h : Setup k d) {r p i top shift u n m : Nat} {q : Tree}
    (hr : r < rows k) (hu : u < 2^32)
    (cont : Walk (env k d t) n 1177 m (sumRegs t r p i top shift u) q) :
    Walk (env k d t) (n+43) 1134 m ((1483,ind (63<t.2.val))::sumRegs t r p i top shift u)
      (if t.2.val < 64 then Tree.softLog u shift fun z => Tree.softStats t r top z q else q) := by
  have T := h.ofText t
  by_cases ht : t.2.val < 64
  · rw [ite_eq_left ht]
    refine Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 0)
      (by rw [a_ges,signed32 (by decide : 64 < 2^31),signed32 (by omega),ind_zero (by omega)]) ?_
    refine Go.past T rfl rfl rfl rfl ?_
    refine Go.sel ?_ (softLog h hu fun z hz => softStats h hr ht hz cont)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · rw [ite_eq_right ht]
    refine Go.taken T rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    refine Go.mono (Go.sel ?_ cont) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem softFinish (h : Setup k d) {r p i top total center n m : Nat} {next : Bool → Nat → Tree}
    (hw : wp t < 4) (hr : r < rows k) (hi : i < 2^28)
    (cont : ∀ (live : Bool) (a : Nat), a < 2^32 →
      Walk (env k d t) n 1202 (m+2) (Output.inRegs t r i live a ++ row t r p (i+1)) (next live a)) :
    Walk (env k d t) (n+88) 1114 m (finalRegs t r p i top total center)
      (Tree.softFinish t r p top total center next) := by
  have T := h.ofText t
  have lt : t.2.val < 128 := by unfold wp at hw; omega
  obtain ⟨bound,align⟩ := other_ok hw
  let shift := if top%2^32 = negInf then negInf else center
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := t.2.val)
    ((a_low (k := 7) (y := 127) rfl (by decide)).trans (Nat.mod_eq_of_lt lt)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := ind (63<t.2.val))
    (by rw [a_gtu,Nat.mod_eq_of_lt (show t.2.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := p%2)
    (by rcases Nat.mod_two_eq_zero_or_one p with e|e <;> rw [e] <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1024) rfl ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (selectInf 0 total top) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := shift) (selectInf negInf center top) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (4*t.2.val))
    (by rw [a_add]; unfold adr; omega) ?_
  refine store h (a := adr (230176+4*t.2.val)) rfl rfl ?_ rfl ?_ ?_
  · change some (ofInt 32 (((adr (4*t.2.val)) : Int) + 230176)) = _
    exact congrArg some (ofInt_add (by unfold adr; omega) (by unfold adr; omega))
  · have he := h.bytesOwn t (.inl rfl) (by unfold smBytes; omega : 230176+4*t.2.val+4 ≤ smBytes)
      (by decide) (by omega : (230176+4*t.2.val)%4=0) (by decide)
    rw [List.length_singleton,Env.elems_one,he]; rfl
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine bar h rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (other t))
    (by rw [a_add]; unfold adr; omega) ?_
  refine load h (a := adr (230176+other t)) rfl rfl ?_ ?_ fun v pick _ => ?_
  · change some (ofInt 32 (((adr (other t)) : Int) + 230176)) = _
    exact congrArg some (ofInt_add (by unfold adr; omega) (by unfold adr; omega))
  · have he := h.bytesOwn t (.inl rfl) (by unfold smBytes; omega : 230176+other t+4 ≤ smBytes)
      (by decide) (by omega : (230176+other t)%4=0) (by decide)
    rw [List.length_singleton,Env.elems_one,he]; rfl
  refine remember h rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun u hu => ?_
  refine ⟨fun _ => u,hu,?_⟩
  refine param h rfl rfl rfl (by decide) ?_
  rw [h.host.heads]
  refine Go.sel ?_ (statsGate h (top := top) (shift := shift) (p := p) (m := m+1)
    hr (AluOp.gives_f32_lt hu) (softReciprocal h hi cont))
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.softFinish
