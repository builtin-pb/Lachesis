import Kernels.DeepSeekRouter.Cluster.MapEvents
import Kernels.DeepSeekRouter.Cluster.BeforeRoute
import Kernels.DeepSeekRouter.Cluster.Remote
import Kernels.DeepSeekRouter.Cluster.Token

/-! # Reusing the expert and the ticket

After the offset barrier, a live slot with an in-range expert loads
the base for that expert and adds its own ticket. An out-of-range expert
gives -1 and performs no shared read. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i m : Nat} {d : Contribution}

def testEnd (d : Contribution) (i : Nat) : Nat := if d.high.bits < 256 then i+10 else i+8

def conversion (t : S.Thread) (k : KLaunch) (d : Contribution) : Regs :=
  (1420,ind (d.high.bits < 256))::routeRegs t k d

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem testAgain (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ)
    (p : Segment T i i 1912 m 4 (routeRegs t A.ℓ d) []) :
    Segment T i (testEnd d i) 1922 m 4 (conversion t A.ℓ d) [] := by
  have h := text H ht
  let z := extension d.high.raw
  let neg := ind (toInt 32 z < toInt 32 0)
  let large := ind (toInt 32 256 ≤ toInt 32 z)
  let bad := ind (256 ≤ d.high.bits)
  simp only [routeRegs,Contribution.retained,ite_eq_left hs] at p
  have p := p.alu (ns := [slot t,8*rows A.ℓ]) (w := 0) h rfl rfl rfl rfl rfl
    ((slot_test H ht).trans (ind_zero (by omega)))
  have p := p.next h rfl rfl rfl
  have p := p.alu (ns := [z,0]) (w := z) h rfl rfl rfl rfl rfl
    (a_sub_nat (Nat.zero_le _) (extension_lt _))
  have p := p.alu (ns := [z,0]) (w := neg) h rfl rfl rfl rfl rfl (a_lts _ _)
  have p := p.alu (ns := [z,256]) (w := large) h rfl rfl rfl rfl rfl (a_ges _ _)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [neg,large]) (w := bad) h rfl rfl rfl rfl rfl (outside _)
  simp only [conversion,routeRegs,Contribution.retained,ite_eq_left hs,testEnd]
  by_cases hy : d.high.bits < 256
  · rw [ite_eq_left hy,ind_one hy]
    have p := p.next h rfl rfl (congrArg some (ind_zero (show ¬256 ≤ d.high.bits by omega)))
    have p := p.alu (ns := [z,0]) (w := 0) h rfl rfl rfl rfl rfl (by simp [AluOp.apply])
    have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right hy,ind_zero hy]
    have p := p.branch h rfl rfl (congrArg some (ind_one (show 256 ≤ d.high.bits by omega)))
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

def mapsRegs (t : S.Thread) (k : KLaunch) (d : Contribution) (u : Word) : Regs :=
  [(1423,highWord (slot t)),(1424,slot t),(1425,placeWord d u),(1426,ind (256 ≤ d.high.bits))] ++
    routeRegs t k d

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem identify (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ)
    (p : Segment T i i 1912 m 4 (routeRegs t A.ℓ d) []) :
    ∃ u : Word, (d.high.bits < 256 →
      u.preferred (Follows (S := S) t.1 allow) (Region.offsets.word (rank t) d.high.bits)) ∧
      Segment T i (beforeMaps d i) 1932 m 4 (mapsRegs t A.ℓ d u) (offsetRead t d i u) := by
  have h := text H ht
  have hr := (limits H ht).1
  have hx := (slot_bound H ht).1
  have p := testAgain H ht hs p
  have p := p.alu (ns := [0x80000001,slot t]) (w := highWord (slot t)) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [slot t,1]) (w := slot t) h rfl rfl rfl rfl rfl (by rw [a_mul]; omega)
  have p := p.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [ind (d.high.bits < 256)]) (w := ind (256 ≤ d.high.bits))
    h rfl rfl rfl rfl rfl (by rw [ind_not]; simp [ind])
  simp only [testEnd,conversion,routeRegs,Contribution.retained,ite_eq_left hs] at p
  simp only [beforeMaps,mapsRegs,placeWord,routeRegs,Contribution.retained,ite_eq_left hs,offsetRead]
  by_cases hy : d.high.bits < 256
  · simp only [ite_eq_left hy] at p ⊢
    have p := p.next h rfl rfl (congrArg some (ind_zero (show ¬256 ≤ d.high.bits by omega)))
    have p := p.alu (ns := [extension d.high.raw,2]) (w := 4*d.high.bits) h rfl rfl rfl rfl rfl
      (by rw [a_shl (P := 4) rfl,extension_small _ hy]; unfold Half.bits at *; omega)
    have p := p.alu (ns := [window t+2176]) (w := window t+2176) h rfl rfl rfl rfl rfl rfl
    let addr := window t+2176+4*d.high.bits
    have lt : addr < 2^32 := by unfold addr window; omega
    have p := p.alu (ns := [window t+2176,4*d.high.bits]) (w := addr)
      h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt lt)
    have mem := own_word H ht .offsets (i := d.high.bits) (by change 4*d.high.bits+4 ≤ 1024; omega)
    obtain ⟨u,gu,p⟩ := p.word h rfl rfl
      (show some (ofInt 32 (↑addr + 0)) = some addr from congrArg some (ofInt_add (by omega) lt)) mem
    have p := p.alu (ns := [d.ticket,u.value]) (w := placed d u) h rfl rfl rfl rfl rfl rfl
    exact ⟨u,fun _ => gu,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  · simp only [ite_eq_right hy] at p ⊢
    have p := p.branch h rfl rfl (congrArg some (ind_one (show 256 ≤ d.high.bits by omega)))
    exact ⟨⟨.leftover,0⟩,fun bad => (hy bad).elim,
      p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.Router.Cluster
