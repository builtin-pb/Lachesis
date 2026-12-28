import Kernels.FA4SplitContext.CombineEvent
import Kernels.FA4SplitContext.CombineCertificate

/-! # Every global result byte has at most one writer in the third launch

The event name includes the index in the store's vector. Coordinates
select the same thread. Its single simulated path then selects the
same raw record and its vector index, even on an incomplete execution.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i k b n : Nat} {z : State}
  {es : List (Entry Location)} {P : Path H t es z n}
  {e w : H.E} {l : Location} {y : Ev Location} {buf : Buffer}

private theorem place (R : Route H t n es) (cert : Checked P es.length)
    (pres : H.Present t) {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (who : H.X.thOf w = some t) (wr : H.X.Writes w) (hit : H.X.In w l)
    (sp : H.X.space l = .global) :
    ∃ b buf off j, Active c t b ∧ Target c t b buf off j ∧
      name w = .own t (P.along.pos (storePlace H t b buf)) 0 j ∧
      ∃ k < 4, AtByte f.ℓ (c.base buf + (off+k)) l := by
  obtain ⟨⟨u,q,k,y,ev⟩,_⟩ := H.combine_confined R.third who wr hit sp
  simp [thOf,ev] at who
  subst u
  obtain ⟨i,j,rfl,named,at_⟩ := Prog.own_name hn ev
  obtain ⟨d,x,hx,pos,_,r,hr,shape,reply,_⟩ := cert.cover pres ev
  rw [ownAt,hr,Option.bind_some] at at_
  rcases (R.role hx).destination shape reply at_ with usual|⟨b,buf,off,v,A,T,h,rfl,rfl⟩
  · exact (usual.no_global R.third ev wr hit sp).elim
  rw [h] at pos
  rw [pos] at named
  obtain ⟨g,hg,addr⟩ := (H.combine_bytes (target_size H A T)).2 _ (fp_own ev) hit
  rw [Nat.add_assoc] at addr
  exact ⟨_,_,_,_,A,T,named,g,hg,addr⟩

private theorem same (A : Active c t b) (B : Active c u i)
    {off off' j j' d d' : Nat} {x x' : Buffer}
    (T : Target c t b x off j) (V : Target c u i x' off' j')
    (hd : d < 4) (hd' : d' < 4)
    (loc : AtByte f.ℓ (c.base x+(off+d)) l)
    (loc' : AtByte f.ℓ (c.base x'+(off'+d')) l) (H : History c S p f a) :
    t = u ∧ b = i ∧ x = x' ∧ j = j' := by
  have h := target_size H A T
  have h' := target_size H B V
  obtain ⟨rfl,eq⟩ := AtByte.same H.contract (by omega) (by omega) loc loc'
  obtain ⟨rfl,rfl,rfl,_⟩ := target_unique H A B T V hd hd' eq
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem unique (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (ht : t.1.val = 2) (hu : u.1.val = 2)
    (who : H.X.thOf w = some t) (who' : H.X.thOf e = some u)
    (wr : H.X.Writes w) (wr' : H.X.Writes e)
    (hit : H.X.In w l) (hit' : H.X.In e l) (sp : H.X.space l = .global) : w = e := by
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,_,R⟩ := route H ht
  obtain ⟨_,⟨P⟩⟩ := R.path
  have cert := R.certify F G U P
  obtain ⟨_,_,_,_,A,T,named,_,hd,loc⟩ := place R cert (all t) hn who wr hit sp
  have eq : t = u := by
    obtain ⟨_,_,Q⟩ := route H hu
    obtain ⟨_,⟨Y⟩⟩ := Q.path
    obtain ⟨_,_,_,_,B,V,_,_,hd',loc'⟩ :=
      place Q (Q.certify F G U Y) (all u) hn who' wr' hit' sp
    exact (same A B T V hd hd' loc loc' H).1
  subst u
  obtain ⟨_,_,_,_,B,V,named',_,hd',loc'⟩ := place R cert (all t) hn who' wr' hit' sp
  obtain ⟨_,rfl,rfl,rfl⟩ := same A B T V hd hd' loc loc' H
  exact inj (named.trans named'.symm)

end Lachesis.FA4SplitContext.Combine
