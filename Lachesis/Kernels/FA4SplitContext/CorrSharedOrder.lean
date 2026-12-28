import Kernels.FA4SplitContext.CorrMarked
import Kernels.FA4SplitContext.CorrShared
import Kernels.FA4SplitContext.PrepareBarPath

/-! # The two ordering obligations at the transposition
Barrier one joins the four correction warps. The shared region also
held input tiles. Those earlier writes must precede each scalar store. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r : H.E}
  {l : Location} {j i s g d y v b q q' o k : Nat}

structure SharedOrder (H : History c S p f a) : Prop where
  joined : ∀ {t u : S.Thread} {i j s}, t.1.val=1 → u.1.val=1 →
    t.2.2.val/128=2 → u.2.2.val/128=2 → t.2.1.val=u.2.1.val →
    s<2 → H.Present t → H.Present u → Did H t i (marker t s) → Did H u j (marker u s) →
    ∃ a b x y p, H.X.ev a = .own t (t,i) 2 (.acc ⟨[(S.prog.env t).bar 1],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (128,none) 0 128 1) none x⟩) ∧
      H.X.ev b = .own u (u,j) 3 (.acc ⟨[(S.prog.env u).bar 1],
        .read (.strong .acquire .cta) (.wait (.past p)) y⟩) ∧ H.X.Sync a b
  latest : ∀ {t : S.Thread} {s g d k i q w v}, t.1.val=1 → t.2.2.val/128=2 →
    s<2 → g<16 → d<2 → k<4 → H.Present t → q < i → Did H t i (marker t s) →
    H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak v⟩) →
    ∀ b, H.X.Writes b → ¬H.X.IsInit b → H.X.Overlap b w → b=w ∨ H.X.Cause b w

theorem SharedOrder.cause (D : SharedOrder H)
    (ht : t.1.val=1) (hu : u.1.val=1)
    (wt : t.2.2.val/128=2) (wu : u.2.2.val/128=2) (cta : t.2.1.val=u.2.1.val)
    (stage : s<2) (pt : H.Present t) (pu : H.Present u)
    (before : q < i) (left : Did H t i (marker t s))
    (store : H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak v⟩))
    (after : j<q') (right : Did H u j (marker u s))
    (read : H.X.ev r = .own u (u,q') 0 (.acc ⟨shared u.2.1.val o 8,.read .weak .ret (.num y)⟩)) :
    H.X.Cause w r := by
  obtain ⟨a,b,_,_,_,ha,hb,sync⟩ := D.joined ht hu wt wu cta stage pt pu left right
  have first := CausalPo.ordinary (H.po store ha (.inl before))
    (by simp [tcgen05,store]) (by simp [tcgen05,ha])
  have last := CausalPo.ordinary (H.po hb read (.inl after))
    (by simp [tcgen05,hb]) (by simp [tcgen05,read])
  have link := sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)
  exact H.ok.base_cause (first.base.trans (link.trans last.base))
    (by rw [proxy,store]) (by rw [proxy,read])
    (by rw [Exec.address,store,Exec.address,read]; rfl)

theorem SharedOrder.source (D : SharedOrder H)
    (ht : t.1.val=1) (wt : t.2.2.val/128=2) (stage : s<2) (hg : g<16) (hd : d<2) (hk : k<4)
    (pt : H.Present t) (before : q < i) (left : Did H t i (marker t s))
    (store : H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak v⟩))
    (read : H.X.ev r = .own u (u,q') 0 (.acc ⟨shared u.2.1.val o 8,.read .weak .ret (.num y)⟩))
    (cause : H.X.Cause w r) : ∀ b l, H.X.In w l → H.X.rf b l r → b=w := by
  intro b l atW rf
  have write : H.X.Writes w := by rw [Writes,acc?,store]; rfl
  have ne : w ≠ r := by rintro rfl; rw [store] at read; cases read
  obtain ⟨wr,_,atB,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have ni : ¬H.X.IsInit b := fun init =>
    H.ok.no_read_init rf init write atW (not_init_own store) ne cause
  have ov : H.X.Overlap b w := ⟨l,atB,atW⟩
  rcases D.latest ht wt stage hg hd hk pt before left store b wr ni ov with eq|prior
  · exact eq
  by_contra neq
  exact H.ok.no_read_overwritten rf write atW (Ne.symm neq) ne cause
    (H.ok.co_of_cause wr write ov neq prior)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.SharedOrder.source
