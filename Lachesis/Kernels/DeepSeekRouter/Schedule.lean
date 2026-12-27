import Kernels.DeepSeekRouter.Passage
import Kernels.DeepSeekRouter.Operand

/-! # Matching an issued offer with a site

A step at the cut may have received different operands. Its site and
its own shuffle contribution are already fixed by the preceding steps.
The issued meeting number increases even on failure. -/

namespace Lachesis.Router.Meet
open Front Exec Warp
open AllReduce.Meet (advance through)

variable {gate : Gate} {S : Launches} {A B : Launched} {H : History gate S A B}
  {t u : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
  {i m n j k a : Nat} {r : Record} {l : Location} {o : Offer} {ins : Offers}

def Peers (t u : S.Thread) : Prop :=
  u.1.val = t.1.val ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val / 32 = t.2.2.val / 32

theorem Peers.refl (t : S.Thread) : Peers (S := S) t t := ⟨rfl,rfl,rfl⟩

theorem Peers.trans {v : S.Thread} (h : Peers (S := S) t u) (h' : Peers (S := S) u v) :
    Peers (S := S) t v := ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2.trans h.2.2⟩

theorem same_place {b : Nat}
    (h : (S.prog.env u).meet a n = (S.prog.env t).meet b m) :
    Peers (S := S) t u ∧ a = b ∧ n = m := by
  simp only [History.meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at h
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem Peers.code (h : Peers (S := S) t u) : (S.prog.env u).code = (S.prog.env t).code := by
  obtain ⟨κ,c,d⟩ := t
  obtain ⟨j,b,v⟩ := u
  obtain rfl : j = κ := Fin.ext h.1
  simp only [Launches.prog]
  split <;> rfl

/-- An actual offer at or before the cut, including its operand. -/
structure Sent (P : H.Prefix t allow) (m i : Nat) (o : Offer) : Prop where
  le : i ≤ P.cut
  live : ¬Exited (S.prog.env t) (P.state i)
  index : (P.state i).meets = m
  pc : (P.state i).pc = o.site
  representative : ∃ b, MeetR (P.recd i) ((S.prog.env t).meet full m) o b
  compatible : Same (S.prog.env t) o.site o

/-- Only the walk up to the current meeting is needed. -/
def Plan (P : H.Prefix t allow) (site : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i ≤ P.cut → ¬Exited (S.prog.env t) (P.state i) → (P.state i).meets ≤ n →
    ∀ l o ins, MeetR (P.recd i) l o ins →
    Follows (S := S) t.1 allow (P.recd i) ∧
    l = (S.prog.env t).meet full (P.state i).meets ∧ o.site = site (P.state i).meets

theorem at_cut (hr : (H.runs t)[P.cut]? = some r) :
    ¬Exited (S.prog.env t) (P.state P.cut) ∧
    ∃ z, Next (S.prog.env t) (P.state P.cut) r z := by
  obtain ⟨z,hz⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at hz
  obtain ⟨b,hb,_⟩ := hz
  refine ⟨?_,b,hb⟩
  intro dead
  rcases hb with v|f
  · rw [Valid,show (S.prog.env t).code[_]? = none from dead] at v
    exact v
  · exact f.noStep.1 dead

variable {site : Nat → Nat}

theorem audit (plan : Plan P site n) (limit : (P.state P.cut).meets ≤ n)
    (hr : (H.runs t)[P.cut]? = some r) (hit : MeetR r l o ins) :
    l = (S.prog.env t).meet full (P.state P.cut).meets ∧ o.site = site (P.state P.cut).meets ∧
    Sent P (P.state P.cut).meets P.cut o ∧ ∃ z, Valid (S.prog.env t) (P.state P.cut) r z := by
  have live := (at_cut hr).1
  have good := plan P.cut le_rfl live limit
  rcases P.boundary _ hr with eq|⟨w,v⟩
  · rw [eq] at good
    exact (P.short _ hr (good _ _ _ hit).1).elim
  obtain ⟨g,i,line,st⟩ := stepFacts v
  obtain ⟨mask,on_,el,pos,arg,_⟩ := st.meet _ _ _ hit
  obtain ⟨g',i',line',st'⟩ := stepFacts (P.toTrack.valid (i := P.cut) ⟨_,_,v⟩)
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans line))
  subst g' i'
  obtain ⟨o',ins',mv⟩ := st'.fires on_ mask
  rw [← el] at mv
  obtain ⟨-,loc,at_⟩ := good _ _ _ mv
  obtain ⟨-,-,-,pos',arg',-⟩ := st'.meet _ _ _ mv
  have same := pos.trans pos'.symm
  have eqarg := Option.some.inj ((fixed H line v hit).symm.trans
      (fixed H line (P.toTrack.valid (i := P.cut) ⟨_,_,v⟩) mv))
  have eq : o = o' := by cases o; cases o'; exact congrArg₂ _ same eqarg
  refine ⟨loc,same.trans at_,⟨le_rfl,live,rfl,pos.symm,⟨ins',?_⟩,rfl,?_⟩,w,v⟩
  · rw [← loc,eq]; exact mv
  intro bar
  rw [pos,line] at bar
  cases bar
  exact (Option.some.inj (arg rfl)).symm

theorem own_position (h : ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    Peers (S := S) t u := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hz⟩ := H.issued.1 u
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  obtain ⟨_,eq,_⟩ := advance step (l := (S.prog.env t).meet full m) (o := o) (ins := ins) ⟨k,j,hx⟩
  exact (same_place eq.symm).1

theorem after_cut {Q : H.Prefix u allow} {x : Offer} {y : Offers} {l' : Location}
    (hr : (H.runs u)[Q.cut]? = some r) (first : First r l' x y)
    (later : Q.cut < i)
    (hm : ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    (Q.state Q.cut).meets < m := by
  obtain ⟨z,post⟩ := Q.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at post
  obtain ⟨b,step,rest⟩ := post
  obtain ⟨_,_,inc⟩ := advance step (l := l') (o := x) (ins := y) ⟨0,0,first⟩
  obtain ⟨a,hi,hx⟩ := Option.bind_eq_some_iff.mp hm
  have at_ : ((H.runs u).drop (Q.cut+1))[i-(Q.cut+1)]? = some a := by
    rw [List.getElem?_drop,Nat.add_sub_of_le later]; exact hi
  obtain ⟨_,_,pre,step',-⟩ := issues_at rest at_
  obtain ⟨_,eq,_⟩ := advance step' (l := (S.prog.env t).meet full m) (o := o) (ins := ins) ⟨k,j,hx⟩
  have le := (through pre).trans_eq (same_place eq.symm).2.2
  omega

end Lachesis.Router.Meet
#print axioms Lachesis.Router.Meet.audit
