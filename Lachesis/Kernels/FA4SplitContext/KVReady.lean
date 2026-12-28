import Kernels.FA4SplitContext.KVFilled

/-! # A supplied K or V slot cannot hold either warp -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {σ : Stall c S p f a} {v : S.Thread} {b : σ.E}
  {R : Runner σ.H B t} {M : Reader σ.H B u} {s i j k m n d p' : Nat}
  {e w q : σ.H.E} {full : Bool}

theorem loader_ready (rnd : σ.Round 1) (U : σ.H.Units) (R : Runner σ.H B t)
    (M : Reader σ.H B u) : Loader.Progress.Ready σ R M := by
  intro k hk paid returned early v ht hx _ sel i b _ wait test
  rw [hx,Runner.parity] at test
  have eq : atWord (k%4) sel = (if sel then fullOff k else emptyOff k) := by
    simp [atWord,fullOff,emptyOff]
  rw [← eq] at test
  rcases halt U rnd M (by omega) ht wait test R with ⟨j,phase,lack⟩|late
  · have prior : k-4<2*Soft.size B := by omega
    have same : (k-4)%4=k%4 := by omega
    have num : (k-4)/4=j := by omega
    rw [← same,← num] at lack
    cases sel with
    | false => exact lack (empty_phase.mpr ⟨prior,returned (by omega)⟩)
    | true => exact lack (full_phase.mpr (paid _ (by omega) prior))
  exact no_charge (exchange R M U) early late

theorem matrix_ready (rnd : σ.Round 1) (U : σ.H.Units)
    (paid : Loader.Progress.Paid R k) (no : ¬∃ e, M.Gave k e)
    (ht : v.1.val=1) (hx : v.2.1.val=u.2.1.val) (wait : σ.Waiting v b)
    (test : Soft.Testing σ v b i (shared v.2.1.val (fullOff k) 8)
      (Phase.odd .parity (consumer k))) : False := by
  have eq : atWord (k%4) true=fullOff k := by simp [atWord,fullOff]
  rw [hx,← M.owner,R.owner,← eq,consumer,Soft.wake_parity] at test
  rcases halt U rnd M (by omega) ht wait test R with ⟨j,phase,lack⟩|late
  · obtain rfl := Nat.succ.inj phase
    exact lack (full_phase.mpr paid)
  exact no_lap (exchange R M U) no late

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.loader_ready
#print axioms Lachesis.FA4SplitContext.Tile.KV.matrix_ready
