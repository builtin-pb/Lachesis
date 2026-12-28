import Kernels.FA4Backward.Main.InternalBasic
import Kernels.FA4Backward.Main.ReductionEq

/-! # Each observed reduction is at its unique site

Only valid strips are compared as addresses. A record presented by
the observer may itself use an out-of-bounds address or a zero size.
The first words of the two real records still determine the site. -/

namespace Lachesis.Backward.Main
open Front Setup Script

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {r : Record} {m i p a k : Nat} {u : Told}

theorem Loading.own (h : Loading D t r) : r.own = [[.issue .bulkMb]] := by
  rcases h with ⟨_,_,_,_,_,⟨_,rfl⟩,_⟩|⟨_,_,_,_,_,_,_,⟨_,rfl⟩,_⟩ <;> rfl

theorem Internal.no_reduce (h : Internal t (Reduce.bulk D t p a k u)) : False :=
  (h.1 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)).1 rfl

namespace Reduction

variable {z z' : Site} {b b' : Act}

def Site.addr (D : Setup S) (t : S.Thread) : Site → Nat
  | .query i s => Reduce.dest D t i s
  | .key x s => Final.dest D t x s

def Site.grad : Site → Grad
  | .query .. => .q
  | .key x _ => x

theorem Sends.resolve (h : Active D t) (s : Sends D t z b) (form : shape t b m r) :
    ∃ l p k u, Strip D t z.grad l p (z.addr D t) k ∧
      r = Reduce.bulk D t p (z.addr D t) k u := by
  cases s with
  | @query i s hw el hi hs =>
    obtain ⟨⟨u,rfl⟩,_⟩ := form
    refine ⟨pairX D t,Reduce.source s,1024,u,⟨h,el,?_⟩,rfl⟩
    rw [Site.grad,ite_eq_left rfl]
    exact ⟨hw,rfl,rfl,i,s,hi,hs,rfl,rfl⟩
  | @key x s hw sel el hx hs =>
    obtain ⟨⟨u,rfl⟩,_⟩ := form
    refine ⟨Load.pack D t%2,Final.src t x,4096,u,⟨h,el,?_⟩,rfl⟩
    rw [Site.grad,ite_eq_right hx]
    exact ⟨hw.1,hw.2,sel,rfl,rfl,s,hs,rfl,rfl⟩

theorem Sends.same (s : Sends D t z b) (s' : Sends D t z' b')
    (grad : z.grad = z'.grad) (addr : z.addr D t = z'.addr D t) : z = z' := by
  cases s <;> cases s' <;> simp only [Site.grad,Site.addr] at grad addr
  · obtain ⟨rfl,rfl⟩ := Reduce.dest_unique (by assumption) (by assumption) addr
    rfl
  · exact False.elim (by apply (show _ ≠ Grad.q by assumption); exact grad.symm)
  · exact False.elim (by apply (show _ ≠ Grad.q by assumption); exact grad)
  · subst_vars
    obtain rfl := Final.dest_unique addr
    rfl

theorem unique (D : Setup S) (ok : H.Sound) : Once D H := by
  intro t p a k m n u v h hr hs pm pn
  obtain ⟨pos,f⟩ := classify h ok
  have at_site {i : Nat} {w} (hr : (H.runs t)[i]? = some (Reduce.bulk D t p a k w))
      (pe : H.Present t i) :
      ∃ z b l p' k' u', i = pos z ∧ Sends D t z b ∧
        Strip D t z.grad l p' (z.addr D t) k' ∧
        Reduce.bulk D t p' (z.addr D t) k' u' = Reduce.bulk D t p a k w := by
    rcases f hr pe with q|⟨_,_,other,form⟩|⟨z,b,m,e,s,form⟩
    · cases Internal.quiet q
    · rcases other.traffic h form with p|p
      · exact p.no_reduce.elim
      cases p.own
    obtain ⟨_,_,_,_,tag,eq⟩ := s.resolve h form
    exact ⟨z,b,_,_,_,_,e,s,tag,eq.symm⟩
  obtain ⟨_,_,_,_,_,_,rfl,x,y,z⟩ := at_site hr pm
  obtain ⟨_,_,_,_,_,_,rfl,x',y',z'⟩ := at_site hs pn
  obtain ⟨grad,addr⟩ := y.equal_record y' z z'
  exact congrArg pos (x.same x' grad addr)

end Reduction
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Reduction.unique
