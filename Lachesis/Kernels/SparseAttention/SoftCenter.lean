import Kernels.SparseAttention.SoftPeak
import Kernels.SparseAttention.SoftVote
import Kernels.SparseAttention.SoftApprox
import Kernels.SparseAttention.SoftAdd

/-! # The paired peak and warp-wide recentering decision

The comparison is local, the branch is uniform in a warp, and a
successful vote still leaves each head its own rescaling factor. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.other (t : Thread k) := 4*t.2.val ^^^ 256

def Soft.centerRegs (t : Thread k) (top center factor : Nat) (moves : Bool) : Regs :=
  [(117,top),(119,center),(525,scale2 k),(528,4*t.2.val),(532,other t),
   (540,factor),(541,(!moves).toNat)]

def Tree.softCenter (t : Thread k) (prev old peak : Nat)
    (next : Nat → Nat → Nat → Bool → Tree) : Tree :=
  bar t 517 .all <|
  .ask (read [smBytesAt t.1 (229664+other t) 4] (fun _ _ => True)) fun u p =>
  remember (fun f => G high [peak,values 4 u p 0] (f 0) ∧ G high [prev,f 0] (f 1) ∧
    G .sub [f 0,old] (f 2)) fun f =>
  vote t 526 (cmp ⟨false,false,true,false⟩ (f 2) 0x40c00000) fun moves =>
    if moves then
      remember (fun g => G high [f 0,old] (g 0) ∧
        ∃ delta, G .sub [old,g 0] delta ∧ Float.Holds .ex2 false [delta] (g 1))
        fun g => next (f 1) (g 0) (g 1) true
    else next (f 1) old one false

namespace Walk
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem other_ok (hw : wp t < 4) : other t < 512 ∧ other t % 4 = 0 := by
  have h : ∀ i < 128, 4*i ^^^ 256 < 512 ∧ (4*i ^^^ 256) % 4 = 0 := by decide +kernel
  exact h _ (by unfold wp at hw; omega : t.2.val < 128)

theorem softCenter (h : Setup k d) {peak prev old n m : Nat} {b : Regs} {score : Nat → Nat}
    {next : Nat → Nat → Nat → Bool → Tree}
    (hw : wp t < 4) (live : ∀ x v, b.lookup x = some v → x < 228)
    (top : b.lookup 117 = some prev) (center : b.lookup 119 = some old)
    (base : b.lookup 208 = some 1024)
    (cont : ∀ hi c f yes, Walk (env k d t) n 534 (m+2)
      (centerRegs t hi c f yes ++ (sums score ++ b)) (next hi c f yes)) :
    Walk (env k d t) (n+19) 515 m (peakRegs t peak ++ (sums score ++ b))
      (Tree.softCenter t prev old peak next) := by
  have T := h.ofText t
  have lim : ∀ x v, (sums score ++ b).lookup x = some v → x < 460 :=
    under rfl fun x v hv => (live x v hv).trans (by decide)
  have lt : t.2.val < 128 := by unfold wp at hw; omega
  obtain ⟨bound,align⟩ := other_ok hw
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine bar h rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := other t) (a_xor (by omega) (by decide)) ?_
  refine Go.alu T rfl rfl (valsPair base rfl) rfl rfl (w := adr (other t))
    (by rw [a_add]; unfold adr; omega) ?_
  refine load h (a := adr (229664+other t)) rfl rfl ?_ ?_ fun u pick _ => ?_
  · change some (ofInt 32 (((adr (other t)) : Int) + 229664)) = _
    exact congrArg some (ofInt_add (by unfold adr; omega) (by unfold adr; omega))
  · have he := h.bytesOwn t (.inl rfl) (by unfold smBytes; omega : 229664+other t+4 ≤ smBytes)
      (by decide) (by omega : (229664+other t)%4=0) (by decide)
    rw [List.length_singleton,Env.elems_one,he]; rfl
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun both hb => ?_
  refine Go.any T rfl rfl (valsPair top rfl) rfl (AluOp.gives_total _ (by decide) _) fun hi ht => ?_
  refine remember h rfl rfl (valsPair rfl center) rfl (AluOp.gives_total _ (by decide) _) fun delta hd => ?_
  refine ⟨fun i => [both,hi,delta].getD i 0,⟨hb,ht,hd⟩,?_⟩
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine vote h rfl rfl rfl rfl fun yes => ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := one) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := (!yes).toNat) (by cases yes <;> rfl) ?_
  cases yes
  · refine Go.taken T rfl rfl rfl (by decide) ?_
    refine Go.mono (n := n) ?_ (by omega)
    refine carry 16 (cont hi old one false) lim rfl rfl ?_
    exact ⟨rfl,center,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine Go.past T rfl rfl rfl rfl ?_
    refine Go.any T rfl rfl (valsPair rfl center) rfl (AluOp.gives_total _ (by decide) _) fun c hc => ?_
    refine Go.any T rfl rfl (valsPair center rfl) rfl (AluOp.gives_total _ (by decide) _) fun z hz => ?_
    refine approx h rfl rfl rfl rfl fun factor hf => ?_
    refine remember h (pc := 533) (o := .mov) (x := 119) (as := [.reg 542]) (ns := [c])
      (P := fun g => G high [both,old] (g 0) ∧
        ∃ delta, G .sub [old,g 0] delta ∧ Float.Holds .ex2 false [delta] (g 1))
      (next := fun g => next hi (g 0) (g 1) true)
      rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun c' hc' => ?_
    have same : c' = c := (gives_apply rfl).mp hc'
    subst c'
    refine ⟨fun i => [c,factor].getD i 0,⟨hc,z,hz,hf⟩,?_⟩
    refine carry 20 (cont hi c factor true) lim rfl rfl ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Walk
end Lachesis.SparseAttention
