import Kernels.FA4SplitContext.W15Sent
import Kernels.FA4SplitContext.W15Bare
import Kernels.FA4SplitContext.W15Receipt

/-! # Recovering the lane's protocol from the checked instruction path -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i n x : Nat} {e : H.E} {empty : Bool}

namespace Check
variable (C : Checked H t)
include C

theorem consumes : Consumer H t (ord H t) := by
  constructor
  · exact fun h => (heard C h).2.1
  · intro i b q n h eq
    obtain ⟨j,lt,tag,b,w,hj⟩ := ((heard C h).1.1.past n eq).2
    exact ⟨j,lt,b,w,hj,tag⟩
  · intro i j a b q w h g eq
    obtain ⟨pi,_,l,y,hr⟩ := heard C h
    obtain rfl := pi.same (heard C g).1 (by decide) eq
    obtain ⟨_,ev⟩ := h
    obtain ⟨_,ew⟩ := g
    exact one_at hr ev ew
  · intro i e h
    obtain ⟨j,lt,tag,b,w,hj⟩ := (given C h).1.1.read (by decide)
    exact ⟨j,lt,b,w,hj,tag⟩
  · intro i j e w h g eq
    obtain ⟨pi,_,hr⟩ := given C h
    obtain rfl := pi.same (given C g).1 (by decide) eq
    obtain ⟨_,ev⟩ := h
    obtain ⟨_,ew⟩ := g
    exact H.singleton hr ev ew

theorem produces : Producer H t (ord H t) (fun _ => True) := by
  constructor
  · exact fun _ h => (taken C h).2.1
  · intro i b q n _ h eq
    obtain ⟨j,lt,tag,b,w,hj⟩ := ((taken C h).1.1.past n eq).1
    exact ⟨j,lt,trivial,b,w,hj,tag⟩
  · intro i j a b q w _ _ h g eq
    obtain ⟨pi,_,l,y,hr⟩ := taken C h
    obtain rfl := pi.same (taken C g).1 (by decide) eq
    obtain ⟨_,ev⟩ := h
    obtain ⟨_,ew⟩ := g
    exact one_at hr ev ew
  · exact fun h => (told C h).1.1.sent rfl
  · intro i j e w h g eq
    obtain ⟨pi,_,_,hr⟩ := told C h
    obtain rfl := pi.same (told C g).1 (by decide) eq
    obtain ⟨_,ev⟩ := h
    obtain ⟨_,ew⟩ := g
    exact H.singleton hr ev ew
  · intro i d h
    obtain ⟨pi,valid⟩ := packed C h
    obtain ⟨j,lt,tag,b,w,take⟩ := pi.1.waited (by decide)
    exact ⟨valid,j,lt,trivial,b,w,take,tag⟩
  · intro i j d d' h g le
    exact ⟨order H t le,(packed C h).1.same (packed C g).1 (by decide)⟩
  exact fun ev wh hit in_ => (written C ev wh hit in_).2

end Check

def AllChecked (H : History c S p f a) :=
  ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/32 = 15 → Check.Checked H t

variable (A : AllChecked H)
include A

theorem producers : Producers H :=
  fun t pick => ⟨_,_,Check.produces (A t pick.1 pick.2.2.1)⟩

theorem consumers
    (other : ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/32 ≠ 15 → ∃ o, Consumer H t o) :
    Consumers H := by
  intro t ht
  by_cases w : t.2.2.val/32 = 15
  · exact ⟨_,Check.consumes (A t ht w)⟩
  exact other t ht w

theorem picked (h : Publication H x empty e) : Arrived H x empty e := by
  obtain ⟨t,i,v,ht,tx,warp,ev⟩ := h
  refine ⟨t,i,v,ht,tx,?_,ev⟩
  intro eq
  subst empty x
  exact ⟨warp rfl,(Check.told (A t ht (warp rfl)) (i:=i) (e:=e) ⟨v,ev⟩).2.1⟩

theorem pick_setup (G : BareSetup H) : Setup H := by
  refine ⟨?_,G.unique,?_⟩
  · intro x hx empty l hit e mem ni inside
    exact (G.traffic x hx empty l hit e mem ni inside).imp_right
      (Or.imp_left (picked A))
  intro x hx empty e h
  apply G.ready x hx empty e
  refine h.imp_left ?_
  rintro ⟨t,i,v,ht,tx,lead,ev⟩
  exact ⟨t,i,v,ht,tx,fun k => (lead k).1,ev⟩

theorem pick_mail (D : BareMail H) : MailOnly H := by
  intro x hx l hl e wr ni hit
  obtain ⟨t,i,k,fp,n,ht,tx,warp,ev,addr⟩ := D x hx l hl e wr ni hit
  subst x
  exact ⟨t,i,k,fp,n,ht,rfl,warp,
    (Check.written (A t ht warp) ev ⟨n,rfl⟩ (raw ev hl hit) hl).1,ev,addr⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.pick_setup
#print axioms Lachesis.FA4SplitContext.W15.producers
#print axioms Lachesis.FA4SplitContext.W15.consumers
