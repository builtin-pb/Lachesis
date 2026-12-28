import Kernels.FA4SplitContext.MapOrder

/-! # Once the lane has reached a read, all the stores needed for that read exist -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem edit_prior {y} (bands : Bands c p f t b i j)
    (point : Combine.Point P k q) (ev : H.X.ev e = .own t (t,k) h y)
    (lt : n < 10) (prior : j+n < q) : ∃ w, EditAt P j n w := by
  obtain ⟨_,_,_,_,get⟩ := update_at (c:=c) (p:=p) (f:=f) (x:=t.2.1.val) (b:=b) lt
  obtain ⟨first,_,hr,⟨v,z,rfl,_⟩,_⟩ := point.prior prior (bands.adjust get)
  obtain ⟨w,ev'⟩ := H.earlier ev (j:=0) (n:=0) (z:=replaceWord c p t.2.1.val z v)
    (.inl first) (by rw [ownAt,hr]; rfl)
  exact ⟨w,_,z,v,.inl ⟨by unfold Combine.Point at point;omega,rfl⟩,ev',hr⟩

theorem seeds_prior (bands : Bands c p f t b i j)
    (read : EditAt P j 0 e) (lt : n < 16) :
    ∃ w, SeedAt P i w ∧ ∃ k, H.X.ev w = .own t (t,k) 0 (put c p f t.2.1.val n) := by
  obtain ⟨_,_,_,point,ev,_⟩ := read
  have small : n/4 < 4 := by omega
  obtain ⟨_,get⟩ := seeds_get (c:=c) (p:=p) (f:=f) (t:=t) small
  have gap := bands.gap
  have prior : i+placeOf (n/4) < j+0 := by unfold placeOf; split <;> omega
  obtain ⟨first,v,hr,shape,_⟩ := point.prior prior (bands.copy get)
  have eq : v = quartet c p f t.2.1.val (n/4) := shape
  subst v
  obtain ⟨w,ev'⟩ := H.earlier ev (j:=n%4) (n:=0) (z:=put c p f t.2.1.val (4*(n/4)+n%4))
    (.inl first) (by rw [ownAt,hr,Option.bind_some]; exact quartet_get (by omega))
  refine ⟨w,⟨_,small,_,.inl ⟨by unfold Combine.Point at point;omega,rfl⟩,hr,_,by omega,ev'⟩,P.along.pos (i+placeOf (n/4)),?_⟩
  rwa [Nat.div_add_mod] at ev'

theorem EditAt.step (bands : Bands c p f t b i j) (lt : n < 10) (mark : EditAt P j n w)
    (chain : Chain H t.2.1.val b n w) (last : Latest H w r) :
    Chain H t.2.1.val b (n+1) r := by
  obtain ⟨pc,field,value,op,get⟩ := update_at (c:=c) (p:=p) (f:=f) (x:=t.2.1.val) (b:=b) lt
  obtain ⟨_,_,_,point,ev,hr⟩ := mark
  exact Chain.step chain last op (point.shape (bands.adjust get) hr) ev

theorem EditAt.chain (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (lt : n < 10) (here : EditAt P j n r) :
    Chain H t.2.1.val b n r := by
  induction n generalizing r with
  | zero =>
    apply Chain.seeds
    intro u hu
    obtain ⟨w,seed,k,ev⟩ := seeds_prior bands here hu
    exact ⟨w,t,k,SeedAt.latest L ok bands seed here,ev⟩
  | succ n ih =>
    obtain ⟨k,_,_,pt,ev,_⟩ := id here
    obtain ⟨w,prev⟩ := edit_prior (n:=n) bands pt ev (by omega) (by omega)
    apply EditAt.step bands (by omega) prev (ih (by omega) prev)
    apply EditAt.latest L ok bands prev (prev.before here (by omega))
    intro e l rf m _ src
    exact Nat.le_of_lt_succ (here.rf_earlier src rf)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.EditAt.chain
