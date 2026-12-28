import Kernels.FA4SplitContext.W15Group
import Kernels.FA4SplitContext.PrepareAcross
import Kernels.FA4SplitContext.W15Actual

/-! # Assembling the warpgroup's four warps

A lane may be stopped before the adjustment. Its position in a
completed execution fixes one bit in the register round.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x g pc l i k : Nat} {v : Val}

def RegisterEvent (H : History c S p f a) (t : S.Thread) (pc : Nat) (w : H.E) :=
  ∃ i k v, H.X.ev w = .own t (t,i) k
    (.acc ⟨[(some 1,.wg t.2.1.val (t.2.2.val/128))],
      .rmw .weak (.wg pc ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes) none v⟩)

structure RegisterLane (H : History c S p f a) (t : S.Thread) (pc : Nat) : Prop where
  shape : ∀ ⦃w x g⦄, H.X.thOf w = some t → H.X.IsMemOp w → H.X.In w (some 1,.wg x g) →
    t.2.1.val=x ∧ t.2.2.val/128=g ∧ RegisterEvent H t pc w
  single : ∀ ⦃u v⦄, RegisterEvent H t pc u → RegisterEvent H t pc v → u=v
  full : S.prog.Complete H.runs → ∃ w, RegisterEvent H t pc w


theorem RegisterEvent.adjusted (ev : RegisterEvent H t pc w) (ht : t.1.val=1) :
    Adjusted H t.2.1.val (t.2.2.val/128) pc (t.2.2.val%128) w := by
  obtain ⟨_,_,_,he⟩ := ev
  rw [group_tid,group_mask H ht] at he
  exact ⟨_,_,_,_,he⟩

variable {site : Nat → Nat}
  (A : ∀ u : S.Thread, u.1.val=1 → RegisterLane H u (site (u.2.2.val/128)))
include A

theorem describe (wr : H.X.IsMemOp w) (hit : H.X.In w (some 1,.wg x g))
    (ni : ¬H.X.IsInit w) :
    ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/128=g ∧ RegisterEvent H t (site g) w := by
  obtain ⟨u,who,_⟩ := H.by_thread ni
  have hu : u.1.val=1 := by
    have eq := H.address_tag who hit
    simp at eq
    exact eq.symm
  obtain ⟨ux,rfl,ev⟩ := (A u hu).shape who wr hit
  exact ⟨_,hu,ux,rfl,ev⟩

theorem identify (h : Adjusted H x g (site g) l w) :
    ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/128=g ∧ t.2.2.val%128=l ∧
      RegisterEvent H t (site g) w := by

  have eq := h.index
  obtain ⟨_,_,_,_,ev⟩ := h
  obtain ⟨u,hu,hx,hg,he⟩ := describe A (x:=x) (g:=g) (w:=w)
    (.inr (by rw [Writes,acc?,ev]; rfl)) (by rw [In,fp_own ev]; exact .head _) (not_init_own ev)
  exact ⟨_,hu,hx,hg,(he.adjusted hu).index.symm.trans eq,he⟩

theorem registers (hx : x < c.grid) (hg : g < 4) : Adjustments H x g (site g) := by
  constructor
  · intro w wr hit ni
    obtain ⟨u,hu,rfl,rfl,he⟩ := describe A (.inr wr) hit ni
    exact ⟨_,Nat.mod_lt _ (by decide : 0 < 128),he.adjusted hu⟩
  · intro l _ u v eu ev
    obtain ⟨t,ht,rfl,rfl,rfl,ht'⟩ := identify A eu
    obtain ⟨z,hz,zx,zg,zb,hz'⟩ := identify A ev
    have eq : z=t := AllReduce.thread_ext (hz.trans ht.symm) zx (by omega)
    subst z
    exact (A t ht).single ht' hz'
  intro done l hl
  obtain ⟨t,ht,rfl,_⟩ := lane_zero H hx
  have fit : 128*g+l < S.launches[t.1].ℓ.nthreads := by
    rw [KLaunch.nthreads,(Tile.geometry H ht).2.1]
    change _ < 512
    omega

  let u : S.Thread := ⟨t.1,t.2.1,⟨128*g+l,fit⟩⟩
  obtain ⟨w,he⟩ := (A u ht).full done
  have word := he.adjusted ht
  have id : u.2.2.val = 128*g+l := rfl
  rw [show u.2.2.val/128=g by omega,show u.2.2.val%128=l by omega] at word
  exact ⟨_,word⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.registers
