import Kernels.FA4SplitContext.KVExchange
import Kernels.FA4SplitContext.CopyProgressReady
import Kernels.FA4SplitContext.SoftLapse

/-! # A blocked parity test observes either too few or too many generations -/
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

theorem halt (U : σ.H.Units) (rnd : σ.Round 1) (M : Reader σ.H B u)
    (hs : s<4) (ht : v.1.val=1) (wait : σ.Waiting v b)
    (test : Soft.Testing σ v b i (shared t.2.1.val (atWord s full) 8) (m%2 == 0))
    (R : Runner σ.H B t) :
    (∃ j, m=j+1 ∧ ¬ (plan R M s).Filled full j) ∨ (plan R M s).Filled full m := by
  obtain ⟨x,y,ev,sample⟩ := test
  obtain ⟨r,hr⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) sample
  have active : ∃ e, σ.H.X.fp e=shared t.2.1.val (atWord s full) 8 ∧
      σ.H.X.Reads e ∧ σ.H.X.obj e := by
    let q : σ.H.E := r
    have hq : σ.H.X.ev q = .own v (v,i) 0 (.acc ⟨shared t.2.1.val (atWord s full) 8,
      .read (.strong .relaxed .cta) (.test (.parity (m%2 == 0))) y⟩) := hr
    exact ⟨q,W15.shared_fp hq,by rw [Exec.Reads,acc?,hq];rfl,by rw [obj,acc?,hq];rfl⟩
  obtain ⟨z,hz,word⟩ := isolated hs (fun _ h => classified U hs h)
    (R:=R) (M:=M) (full:=full) (.inr active)
  have hit : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    rw [In,In,hz,fp_own ev]
    simp only [Ev.fp,shared,List.map_map]
    rfl
  exact (exchange R M U s hs).parity_halt σ.H.ok word (rnd.blocked v ht b wait) hit
    (m:=m) (by simp only [plan,mode];split_ifs <;> rfl) ev

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.halt
