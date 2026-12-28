import Kernels.FA4SplitContext.CorrCertified
import Kernels.FA4SplitContext.CorrApplied
import Kernels.FA4SplitContext.CorrQueryFill
import Kernels.FA4SplitContext.CorrPosted
import Kernels.FA4SplitContext.CorrValue
import Kernels.FA4SplitContext.CorrScalarInputs
import Kernels.FA4SplitContext.SoftBell

/-! # Connecting the stored words to the score, softmax and matrix traces
The arithmetic supplied to a correction lane ends at its last shared
statistics and its Tensor Memory cells. This lemma carries the component
through the conditional divide, paired copy, transposition and log. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Partial
open FA4Causal.V (halfOf)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a}

set_option maxHeartbeats 1000000 in
theorem Certified.observed (C : Certified H) (G : Frame H)
    (domains : W15.Domains H) (setup : W15.Setup H)
    (receipts : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (soft : Soft.Certified H)
    (exits : ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e = .own t q k .exit)
    (all : ∀ t, H.Present t)
    (scores : ∀ (B : Block c) (s : S.Thread) i, s.1.val=1 →
      s.2.1.val=c.owner B.b (256*B.m) B.h B.s → s.2.2.val=i%256 →
      B.m=i/256 → i<c.nq B.b → ∀ j < Soft.size B, ∀ m < 64,
        let key := Partial.start (high c B.b B.s) j + m
        key < c.nk B.b → Products 12 (input c f.ℓ .q (c.q B.b+i) B.h)
          (input c f.ℓ .k (c.k B.b+key) B.h) 0 ((Soft.actual H s B).raw j m))
    (values : ∀ (B : Block c) (s t : S.Thread) i e, s.1.val=1 → t.1.val=1 →
      t.2.1.val=c.owner B.b (256*B.m) B.h B.s → t.2.1.val=s.2.1.val →
      s.2.2.val=i%256 → t.2.2.val=logThread i →
      B.m=i/256 → i<c.nq B.b → e<128 →
      let u := i/128%2
      let Z := Soft.actual H s B
      let V := fun j m => Partial.column c f.ℓ B.b B.h e (Partial.start (high c B.b B.s) j + m)
      ∃ O : Nat → Nat, Products 4 (halfOf (Z.cell 0)) (V 0) 0 (O 0) ∧
        (∀ j, j+1 < Soft.size B →
          let F := Block.factors H B t (turns c B.b B.s-(j+1)) u
          (F.mask u ≠ 0 → F.previous (e/16) (e%16) = O j) ∧
          Products 4 (halfOf (Z.cell (j+1))) (V (j+1))
            (Block.adjusted H B t j u e (O j)) (O (j+1))) ∧
        (Block.finals H B t u).accum (e/8) (e%8) = O (Soft.size B-1)) :
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128, ∀ s < c.count b, ∃ owner x l,
      Once f.ℓ H.X (1,owner) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 x ∧
      Once f.ℓ H.X (1,owner) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 l ∧
      Observed c f.ℓ b i h e s x l := by
  have D := C.shared_order G (Overlay.ordered_fills G domains setup receipts U C)
  have R := C.replay (fun t ht _ => exits t ht)
  intro b hb i hi h hh e he s hs
  let B := Block.forRow H.contract hb hi hh hs
  obtain ⟨l,hl,xl,tl,_⟩ := R.lane B (corrLanes i e).1
  obtain ⟨u,hu,xu,tu,_,_,_,⟨V⟩⟩ := R.lane B (corrLanes i e).2
  have warp : l.2.2.val/128=2 := by rw [tl]; exact (corrLanes i e).1
  obtain ⟨L⟩ := (C.active hl warp B xl.symm).complete (exits l hl)
  unfold Block.itinerary at L
  obtain ⟨v,computed,log⟩ := R.log G hl (all l) L (i:=i) rfl hi tl
  have vec := R.vector G hu (all u) V (i:=i) rfl hi he tu
  obtain ⟨r,hr,xr,tr⟩ := W15.at_lane H hl (l:=i%256) (by omega)
  have small : i/128%2<2 := by omega
  have same : r.2.2.val=l.2.2.val%128+128*(i/128%2) := by rw [tr,tl,logThread]; omega
  obtain ⟨P⟩ := (soft.active hr (by omega) B (xr.trans xl).symm).complete (exits r hr)
  obtain ⟨stats,scale⟩ := Block.statistics G soft (Soft.Link.exchange_rules G soft C _ small) P L
    (all r) (all l) hr hl warp small xl.symm xr.symm same
  obtain ⟨O,zero,next,out⟩ := values B r l i e hr hl xl xr.symm tr tl rfl hi he
  have prod := D.vector hl hu (xl.trans xu.symm) (all l) (all u) L V tl tu rfl hi he
  dsimp only at prod
  rw [out] at prod
  rw [xl,Nat.mod_eq_of_lt (Final.log_small computed)] at log
  rw [xu] at vec
  rw [← H.contract.scale] at computed
  refine ⟨_,_,_,vec,log,Soft.Transcript.observed (D:=Soft.actual H r B)
    (F:=Block.finals H B l (i/128%2)) H.contract hb hs
    (scores B r i hr (xr.trans xl) tr rfl hi) stats O zero (fun j hj => ?_) prod computed⟩
  change j+1 < Soft.size B at hj
  obtain ⟨prev,product⟩ := next j hj
  have adj := Block.rescale (B:=B) L warp (j:=j) (by rw [B.turns_size]; omega)
    small he prev
  rw [scale j hj] at adj
  exact ⟨_,adj,product⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.observed
