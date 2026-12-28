import Kernels.FA4SplitContext.CorrOverlayPost
import Kernels.FA4SplitContext.CorrOverlayWord
import Kernels.FA4SplitContext.CorrVisible
import Kernels.FA4SplitContext.MatrixReadback

/-! # At most one elected signal can reach either final matrix word -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Exec Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {u b k i n x : Nat}
  {e j w : H.E} {v : Val} {z : State} {ι : Nat → Nat}

def Signal (H : History c S p f a) (x u : Nat) (e : H.E) :=
  ∃ (t : S.Thread) (j : H.E) (k : Nat) (v : Val),
    t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=12 ∧
    H.X.ev j = .own t (t,k) 0 (.issue .commit) ∧
    H.X.ev e = .unit j (.signal (shared x (160+8*u) 8) (.mb 1 0) v)

theorem active_matrix
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (live : t.2.1.val<c.tickets c.batch) :
    ∃ b z n, ∃ P : Combine.Path H t (Matrix.working c p f t b) z n,
      Combine.Checked P (Matrix.working c p f t b).length := by
  obtain ⟨_,z,n,P,exact_,⟨idle,_⟩|⟨_,_,_,_,rfl⟩⟩ :=
    Matrix.visible F D G R ht warp (Matrix.handles F t.2.1.val)
  · exact (live.not_ge idle).elim
  exact ⟨_,z,n,P,exact_.checked⟩

private theorem commit_position {P : Combine.Path H t (Matrix.working c p f t b) z n}
    (ok : Combine.Checked P (Matrix.working c p f t b).length)
    {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (sched : Schedule c p f t b ι) (hu : u<2)
    (ev : H.X.ev j = .own t (t,k) 0 (.issue .commit))
    (sig : H.X.ev e = .unit j (.signal (shared t.2.1.val (160+8*u) 8) (.mb 1 0) v)) :
    Combine.Point P k (ι (5+u)) ∧ name e = .unit t k 0 0 := by
  obtain ⟨r,hr,fire⟩ := stamp ev sig
  have unit : r.unit ≠ [] := by
    intro bad
    obtain ⟨_,_,mem⟩ := fire
    simp [bad] at mem
  obtain ⟨q,y,pt,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; exact unit rfl)
  obtain rfl := index sched hu get shape fire
  have entry : (sites t.2.1.val)[5+u]? =
      some (Matrix.signal (2110+30*u) t.2.1.val (160+8*u)) := by
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> rfl
  cases Option.some.inj (get.symm.trans (sched.2 _ _ entry))
  obtain ⟨_,rfl⟩ := shape
  obtain ⟨_,d,eq,named,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,l,_,_,tag,hr',hx,link,_⟩ := Prog.unit_name hn sig
  cases named.symm.trans link
  cases hr'.symm.trans hr
  cases d <;> cases l <;> simp at hx
  exact ⟨pt,tag⟩

theorem final_word
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (live : x<c.tickets c.batch) (hu : u<2)
    {A : Finset H.E} {y : H.E}
    (word : H.X.MbWord A y ⟨1,by decide⟩) (fp : H.X.fp y = shared x (160+8*u) 8)
    (fromSignal : ∀ e ∈ A, Signal H x u e) : FinalWord H x u A y := by
  have rep : ∀ e ∈ A, ∃ j raw, Posted H x u j ∧
      H.X.ev e = .unit j (.signal (shared x (160+8*u) 8) (.mb 1 0) raw) := by
    intro e he
    obtain ⟨t,j,k,v,ht,rfl,warp,ev,sig⟩ := fromSignal _ he
    obtain ⟨_,_,_,_,ok⟩ := active_matrix F D G R ht warp live
    exact ⟨j,v,posted ok ht warp hu ev sig,sig⟩
  refine ⟨word,fp,Finset.card_le_one.mpr ?_,rep⟩
  intro e he e' he'
  obtain ⟨_,_,⟨t,k,b,ι,ht,rfl,ev,sched,warp,_,_,P,ok,_⟩,sig⟩ := rep _ he
  obtain ⟨_,_,⟨s,k',b',ι',hs,same,ev',sched',warp',_⟩,sig'⟩ := rep _ he'
  have win {t : S.Thread} {b ι} (sch : Schedule c p f t b ι) :
      elect f t = (S.prog.env t).lane := by
    obtain ⟨_,_,get,shape,_,_,mem⟩ := scheduled sch hu
    exact winner get shape (by intro bad; simp [bad] at mem)
  obtain rfl := elected ht hs same.symm warp warp' (win sched) (win sched')
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  obtain ⟨pt,tag⟩ := commit_position ok hn sched hu ev sig
  obtain ⟨pt',tag'⟩ := commit_position ok hn sched hu ev' sig'
  obtain rfl := pt.same_index pt'
  exact inj (tag.trans tag'.symm)

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.final_word
