import Kernels.GemmFp4.Secure
import Kernels.GemmFp4.BarRules
import Kernels.GemmFp4.RoundWord
import Proofs.Kit.Warp.Protect

/-! # Memory safety of the warp, cluster and CTA barriers -/
namespace Lachesis.GemmFp4
open Front Exec Warp
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs X)
  (ad : X.Admitted)
include hr hx ad

theorem secure_meet (c w μ m : Nat) : Secure X (.meet c w μ m) ((ℓ.prog text.program).Complete runs) := by
  have hc := meet_counted (meet_apart rfl) hr.later hx.upTo c w μ m
  exact .resource ad (by rw [hx.space]; rfl) hc.reads hc.atomic
    (fun _ _ hl _ acc => hc.defined hx.upTo ad hl acc)
    (fun _ _ hw _ hl _ => hc.owed hx.upTo ad hw hl)

theorem secure_cluster (u n : Nat) : Secure X (.cround u n) ((ℓ.prog text.program).Complete runs) := by
  have hc := cluster_counted hr hx.upTo u n
  exact .resource ad (by rw [hx.space]; rfl) hc.reads hc.atomic
    (fun _ _ hl _ acc => hc.defined hx.upTo ad hl acc)
    (fun _ _ hw _ hl _ => hc.owed hx.upTo ad hw hl)

include a h

theorem secure_bar (u : Nat) (b : BarId) : Secure X (.bar u b) ((ℓ.prog text.program).Complete runs) := by
  have rules := (Window.full hx).bar_rules h a hr ad (fun _ => le_rfl) u fun one => by
    obtain ⟨z,hz⟩ := hx.initial (.bar u (barId one))
    exact ⟨z,_,hz⟩
  have form {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) (hl : X.In e (.bar u b)) :
      X.Reads e ∧ X.obj e ∧ X.fp e = [.bar u b] := by
    obtain ⟨_,_,⟨t,q,k,op,ev,obj,rd,_⟩,_⟩ := (Window.full hx).bar_event h a hr ad hi hm hl
    simp [Reads,Exec.obj,acc?,fp,ev,Ev.fp,obj,rd]
  refine .resource ad (by rw [hx.space]; rfl) (fun hm hi hl =>
    ⟨(form hm hi hl).1,(form hm hi hl).2.1⟩) ?_ ?_ ?_
  · intro e f me mf ie iff_ he hf
    obtain ⟨_,oe,fe⟩ := form me ie he
    obtain ⟨_,of',ff⟩ := form mf iff_ hf
    exact .inr ⟨oe,of',fun l => by rw [Exec.In,Exec.In,fe,ff]⟩
  · intro e hi hm hl x hit
    obtain ⟨w,_,⟨t,q,k,op,ev,_,_,wait⟩,arr⟩ := (Window.full hx).bar_event h a hr ad hi hm hl
    by_cases wr : X.Writes e
    · obtain ⟨m,p,ar⟩ := arr wr
      exact ((rules.good ad e).arr ar).defined x hit
    have nw : op.writes = false := by simpa [Writes,acc?,ev,writes_mapR] using wr
    obtain ⟨p,y,rfl⟩ := wait nw
    have ans := ad.waitsSatisfied e x hit
    simp [acc?,ev] at hit
    subst x
    simp [Op.blocks,Op.answers] at ans
    simp [Op.defined,ans]
  · intro _ e hw hi hl _
    obtain ⟨w,_,_,arr⟩ := (Window.full hx).bar_event h a hr ad hi (.inr hw) hl
    obtain ⟨m,p,ar⟩ := arr hw
    obtain ⟨j,S,history⟩ := ((rules.good ad e).arr ar).history
    rw [history.value]
    rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.secure_bar
