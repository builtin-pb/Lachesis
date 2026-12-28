import Kernels.FA4SplitContext.InputHealthPacket
import Kernels.FA4SplitContext.InputHealthLoader
import Kernels.FA4SplitContext.InputHealthSoft
import Kernels.FA4SplitContext.InputHealthCorr
import Kernels.FA4SplitContext.InputHealthMatrix
import Kernels.FA4SplitContext.W15Reached

/-! # Finite issue and failure exclusion for forward warps 0 through 14

The largest simulation budget is the correction script with 1023
iterations. A visible prefix satisfies its role's script, including
the last instruction it issued. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}

theorem health (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H)
    (U : H.Units) (all : ∀ t, H.Present t) (ht : t.1.val=1) (hw : t.2.2.val/32<15) :
    (H.runs t).length ≤ 479281 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  have via {xs : List (Entry Location)} {n : Nat} :=
    Health.from_path (xs:=xs) (n:=n) F D G R U (all t) ht
  have exactPath {xs : List (Entry Location)} {n : Nat} {z : State}
      {P : Combine.Path H t xs z n} (good : W15.Exact P) :=
    via (xs:=xs) (n:=n) ⟨_,P,good.checked⟩
  obtain ⟨z,run⟩ := H.issued.1 t
  by_cases loader : t.2.2.val/32=14
  · rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
      exact via (Loader.live_path F D G R ht loader hb lo hi) (by decide) (Health.loaderActive loader)
    obtain ⟨P⟩ := segment (Loader.idle_loader H ht loader idle) run
    have ok : W15.Exact P := W15.Loader.resting F D ht loader idle P
    exact exactPath ok (by decide) Health.mapIdle
  by_cases relay : t.2.2.val/32=13
  · rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
      obtain ⟨P⟩ := segment (Relay.active_warp H ht relay hb lo hi) run
      have ok : W15.Exact P := W15.Relay.live F D G ht relay hb lo hi P
      exact exactPath ok (by decide) Health.relayActive
    obtain ⟨P⟩ := segment (Relay.idle_warp H ht relay idle) run
    have ok : W15.Exact P := W15.Relay.resting F D ht relay idle P
    exact exactPath ok (by decide) (Health.append.mpr
      ⟨Health.relaySetup,Health.cons.mpr ⟨Health.leave,Health.nil⟩⟩)
  by_cases matrix : t.2.2.val/32=12
  · have zero := Matrix.handles F t.2.1.val
    rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
      obtain ⟨P⟩ := segment (Matrix.issued_live H ht matrix hb lo hi) run
      have ok := Matrix.exact_live F D G R ht matrix zero hb lo hi P
      have n : Matrix.iterations c t.2.1.val b < 1024 :=
        Corr.Fix.few H.contract hb (Nat.mod_lt _ (H.contract.count_bounds b).1)
      exact exactPath ok (by omega) Health.matrixActive
    obtain ⟨P⟩ := segment (Matrix.issued_idle H ht matrix idle) run
    exact exactPath (Matrix.exact_idle F D ht matrix zero idle P) (by decide) Health.matrixIdle
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block H live
    by_cases soft : t.2.2.val<256
    · have := (Soft.extent B H.contract).2
      exact via (C.active ht soft B owner) (by unfold Soft.fuel; omega) Health.softActive
    have := Corr.Fix.few H.contract B.hb B.hs
    exact via (K.active ht (by omega) B owner)
      (by unfold Corr.Fix.Block.fuel; omega) Health.fixActive
  by_cases soft : t.2.2.val<256
  · exact via (C.idle ht soft idle) (by decide) Health.softIdle
  exact via (K.idle ht (by omega) idle) (by decide) Health.fixIdle

end Lachesis.FA4SplitContext.Tile.Input

#print axioms Lachesis.FA4SplitContext.Tile.Input.health
