import Kernels.FA4Backward.Main.ForwardDue
import Kernels.FA4Backward.Main.ForwardLocalAt
import Kernels.FA4Backward.Main.ForwardEmptyAt
import Kernels.FA4Backward.Main.ForwardStatFill

/-! # All requested phases are paid in a stall

Induction on the cut number. The predecessor hypotheses permit
the corresponding synchronized prefix to be passed, including
all its warp meetings and CTA syncs. Such a prefix is long enough
for every required producer seat. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


theorem Clock.feedDue {z : Load.Feed} (h : Active D t)
    (role : z.roleOf b t) (ok : z.Valid b (work D t) i)
    (label : j+1 = Load.Feed.phase b i)
    (ctx : Clock σ D pos (due (z.offset (!b)) j (block t))) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) (z.offset (!b))) j := by
  cases b
  · change j+1 = i+1 at label
    have ji := Nat.succ.inj label
    subst i
    have live : j < work D t := ok.1
    cases loc : z.localWord with
    | true =>
      have eq : due (z.offset (!false)) j (block t) = due z.ready j := by
        cases z <;> first | rfl | contradiction
      rw [eq] at ctx
      exact Clock.linear ctx h loc live
    | false => exact Clock.tensorFull ctx h loc live (fun e => (ok.2 e).2)
  change j+1 = i at label
  have live : j < work D t := label.trans_le (show i ≤ work D t from ok.1)
  have ne : z ≠ .kt := fun e => Bool.noConfusion (ok.2 e).1
  cases loc : z.localWord with
  | true => exact Clock.returnStats h live loc ctx
  | false => exact Clock.refund h live loc ne ctx

theorem Clock.pays (ctx : Clock σ D pos (due p i (block t))) (h : Active D t)
    (ask : Need D t p i) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) i := by
  cases ask with
  | load role ok label => exact Clock.feedDue h role ok label ctx
  | pulse path hi last label => exact Clock.pulseDue ctx h path hi last label
  | @probe z j _ ok label =>
    have limit : j ≤ work D t := ok.valid.1
    have live : i < work D t := by omega
    have tile : z.localWord = false := by
      rcases ok with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> rfl
    have kt : z = .kt → i = 0 := by
      rcases ok with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> simp
    exact Clock.tensorFull ctx h tile live kt

theorem clock (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (r : Nat) : Clock σ D pos r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    refine ⟨before,emb,?_⟩
    intro t p i h need time
    exact Clock.pays (ih _ time) h need

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.clock
