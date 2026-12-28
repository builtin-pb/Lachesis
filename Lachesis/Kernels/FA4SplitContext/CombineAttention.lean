import Kernels.FA4SplitContext.CombineAccurate
import Kernels.FA4SplitContext.CombineEvaluate

/-! # Per-component attention for the complete context, from the three-launch handoff

The two Once witnesses exist for every valid output. The finite-input
condition enters only after the row and the witnesses are fixed.
-/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Front Finset
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}

theorem attention (F : Frame H) (G : Supply H) (U : H.Units)
    (all : ∀ t, H.Present t) (access : Accesses c f.ℓ H.X c.count)
    (done : S.prog.Complete H.runs) (accuracy : Accurate H) :
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128,
      let who := (2, 2*c.q b + (h*c.nq b+i)/8)
      let r := c.q b+i
      ∃ o l, Once f.ℓ H.X who (c.base .out + 2*c.vector r h e 0) 2 o ∧
        Once f.ℓ H.X who (c.base .lse + 4*c.logIndex r h 0) 4 l ∧
        (Moderate c f.ℓ b i h → Close c f.ℓ b i h e (c.count b) o l) := by
  intro b hb i hi h hh e he who r
  obtain ⟨t,x,y,l,w,tk,hd,lane,all',res,out,vec,log⟩ := row F G U all access done hb hi hh he
  refine ⟨_,_,vec,log,fun m => Error.finish H.contract hb ?_⟩
  intro κ Z P V M B hk
  have pieces := accuracy.words hb hi hh he m tk hd lane hk
  obtain ⟨pos,one,_⟩ := Error.whole H.contract hb f.ℓ i h e
  have p0 (j : Nat) : 0 ≤ P j := div_nonneg (by unfold weight; positivity) pos.le
  have d := (H.contract.count_bounds b).1
  have bounds := (H.contract.block_bounds hb (s:=0) d).2.2.2
  have lo : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ c.width b (c.count b) from bounds.1)
  have upper : B ≤ 1024 := by unfold B; exact_mod_cast bounds.2.1
  exact evaluate (D:=blocks (expected H t b) c p t b) (e:=e)
    (P:=P) (V:=V) (M:=M) (Z:=Z) (B:=B) (κ:=κ) H.contract hb pos p0 one (le_max_left _ _) (vector_bound m he)
    lo upper (size_nonneg H.contract hb) (hk.trans (by norm_num)) pieces
    (fun _ => rfl) all' res out

#print axioms attention
end Lachesis.FA4SplitContext.Combine
