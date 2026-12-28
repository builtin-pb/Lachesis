import Kernels.FA4Backward.Main.Update
import Kernels.FA4Backward.Main.ComputeValueRows
import Kernels.FA4Backward.Post.SafeEvents
import Kernels.FA4Backward.Pre.SafeEvents

/-! # Physical ownership of the heap, at all execution prefixes

Reduce the argument about launch identity to a single use of
allocation disjointness. Read-only inputs may alias. No scratch or
output byte is permitted to alias an input, including an input of
a different type or shape. -/

namespace Lachesis.Backward
open Front Setup Exec

variable {S : Launches} {H : History S} {D : Setup S} {e : H.E}
  {x : Buffer} {l : Place} {z : Loc} {o : Nat}

theorem History.post_job (H : History S) (D : Setup S) {e : H.E}
    (ni : ¬H.X.IsInit e) (hp : (H.X.ctaOf e).1 ≠ 0) (hm : (H.X.ctaOf e).1 ≠ 1) :
    ∃ x, (H.X.ctaOf e).1 = Post.launchId x := by
  obtain ⟨t,_,eq⟩ := H.issuer ni
  rw [eq] at hp hm ⊢
  exact D.post_job t hp hm

def Written (D : Setup S) (H : History S) (e : H.E) (x : Buffer) :=
  ((x = .dot ∨ x = .log₂ ∨ x = .accum .q) ∧ (H.X.ctaOf e).1 = 0) ∨
  (∃ g, x = .accum g ∧ (H.X.ctaOf e).1 = 1 ∧ Main.Reduction.Issued D H e) ∨
  ∃ g, x = .result g ∧ ∃ t : S.Thread, Post.Active D g t ∧ ∃ i y, H.X.ev e = .own t (t,i) 0 y

namespace Written

theorem fresh (w : Written D H e x) : x.input = false := by
  rcases w with ⟨rfl|rfl|rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> rfl

theorem locate (D : Setup S) (ok : H.Sound) (wr : H.X.Writes e) (ni : ¬H.X.IsInit e)
    (hi : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ x, Written D H e x ∧ ∃ b < D.c.bytes x, ∃ z,
      D.A.ℓ.allocLoc 1 (D.c.base x+b) = Option.some z ∧ l = (none,z) := by
  by_cases hp : (H.X.ctaOf e).1 = 0
  · obtain ⟨_,_,a⟩ := Pre.global_event D ok hp ni hi sp
    obtain ⟨x,_,_,_,_,access,out,ev⟩ := a.writer wr
    exact ⟨x,.inl ⟨out,hp⟩,access.location ev hi⟩
  by_cases hm : (H.X.ctaOf e).1 = 1
  · have issued := Main.writer D ok hm ni hi sp wr
    obtain ⟨g,hg⟩ := issued.physical wr hi
    exact ⟨.accum g,.inr (.inl ⟨g,rfl,hm,issued⟩),hg⟩
  obtain ⟨g,hg⟩ := H.post_job D ni hp hm
  obtain ⟨t,ht,a⟩ := Post.global_event D g ok hg ni hi sp
  obtain ⟨_,_,_,_,_,access,rfl,ev⟩ := a.writer wr
  exact ⟨.result g,.inr (.inr ⟨g,rfl,t,ht,_,_,ev⟩),access.location ev hi⟩

theorem origin (D : Setup S) (ok : H.Sound) (size : o < D.c.bytes x)
    (loc : D.A.ℓ.allocLoc 1 (D.c.base x+o) = some z)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hi : H.X.In e (none,z)) :
    Written D H e x := by
  obtain ⟨y,why,_,bound,z',atY,eq⟩ := locate D ok wr ni hi (H.global _)
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨rfl,_⟩ := D.inv.fresh_byte why.fresh bound size atY loc
  exact why

theorem stats (D : Setup S) (ok : H.Sound) : Main.Compute.StatOrigin D H := by
  intro x hx w l o ho loc wr ni hi
  obtain ⟨t,who,eq⟩ := H.issuer ni
  rcases origin D ok ho loc wr ni hi with ⟨_,hp⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact ⟨t,⟨eq.symm.trans hp⟩,who⟩
  all_goals rcases hx with hx|hx <;> cases hx

theorem result (D : Setup S) (ok : H.Sound) (g : Grad) (e : H.E) (l : Loc) (o : Nat)
    (size : o < D.c.bytes (.result g))
    (loc : D.A.ℓ.allocLoc 1 (D.c.base (.result g)+o) = some l)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hi : H.X.In e (none,l)) :
    ∃ t : S.Thread, Post.Active D g t ∧ ∃ m k y, H.X.ev e = .own t (t,m) k y := by
  rcases origin D ok size loc wr ni hi with ⟨kind,_⟩|⟨_,eq,_⟩|⟨_,eq,t,ht,i,y,ev⟩
  · rcases kind with h|h|h <;> cases h
  · cases eq
  cases eq
  exact ⟨t,ht,i,0,y,ev⟩

end Written
end Lachesis.Backward
#print axioms Lachesis.Backward.Written.origin
#print axioms Lachesis.Backward.Written.stats
#print axioms Lachesis.Backward.Written.result
