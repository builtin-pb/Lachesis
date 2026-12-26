import Kernels.MegaMoe.Foot
import Proofs.Kit.Warp.Arrivals

/-! # Only a meeting's own accesses are at a meeting's word, though blocks are in pairs -/

namespace Lachesis.MegaMoe
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call}

/-- No meeting's word. -/
def NM (l : Loc) : Prop := ∀ c w μ m, l ≠ .meet c w μ m

theorem foot (h : Setup k d C) {t : Thread k} {s z : TState Reg} {r : StepOut Loc} (hv : Valid (env k d t) s r z) : ∃ μ, Warp.Fp (fun _ l => NM l) (env k d t) s μ r :=
  ⟨_, foot_of (P := NM) h rfl (fun l hl c w μ m e => by subst e; cases hl) (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun) (fun _ => nofun) hv⟩

theorem Setup.apart (h : Setup k d C) : Warp.Apart k d := fun _ _ hL _ _ hr =>
  (Warp.later_at hL hr).imp_left fun ⟨q, s, _, hv, hu, hq⟩ => let ⟨μ, hF⟩ := foot h hv; ⟨q, s, μ, hF, hu, hq⟩
end Lachesis.MegaMoe
