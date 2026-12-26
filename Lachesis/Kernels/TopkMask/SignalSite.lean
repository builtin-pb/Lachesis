import Kernels.TopkMask.SignalTime

/-! # One leader signal in the script

The first fence, increment, two-stage poll and next barrier always
occupy four consecutive entries. All three occurrences use this form.
The index of that barrier is unique at a given rendezvous count. -/

namespace Lachesis.TopkMask.Signal
open Front
set_option Elab.async false
variable {S : Launches} {t : S.Thread} {xs ys : Actions} {p s m n : Nat}

structure Site (t : S.Thread) (xs : Actions) (m n : Nat) where
  index : Nat
  fence : Nat
  poll : Nat
  bar : Nat
  offer : Told
  old : Val
  test : Val
  read : Val
  first : xs[index]? = some (fence,⟨[[.fence (.thread .acqRel .gpu)]],[]⟩)
  second : xs[index+1]? = some (fence+2,Action.add (stateWord t 3080) 1 old false)
  third : xs[index+2]? = some (poll,Action.waiting (stateWord t 3080) (3*(m+1)) test read)
  fourth : xs[index+3]? = (Bar.item t bar n offer)[0]?
  clock : weight (xs.take index) = n

namespace Site

def from_block (t : S.Thread) (ht : t.2.2.val = 0)
    (f p b m n j : Nat) (a x y : Val) (v : Told)
    (part : ∀ r < 4, xs[j+r]? = (actions t f p (3*(m+1)) a x y ++ Bar.item t b n v)[r]?)
    (hw : weight (xs.take j) = n) : Site t xs m n where
  index := j
  fence := f
  poll := p
  bar := b
  offer := v
  old := a
  test := x
  read := y
  first := by
    have h := part 0 (by decide)
    rw [actions,ite_eq_left ht] at h
    exact h
  second := by rw [part 1 (by decide),actions,ite_eq_left ht]; rfl
  third := by rw [part 2 (by decide),actions,ite_eq_left ht]; rfl
  fourth := by rw [part 3 (by decide),actions,ite_eq_left ht]; rfl
  clock := hw

variable (a : Site t xs m n)

theorem third_clock : weight (xs.take (a.index+2)) = n := by
  have next {j f r} (h : xs[j]? = some (f,r)) (q : Lane.Quiet r) :
      weight (xs.take (j+1)) = weight (xs.take j) := by
    have hh := weight.quiet q f
    rw [weight.one] at hh
    rw [weight.next h,hh,Nat.add_zero]
  rw [next a.second Lane.Quiet.add,next a.first Lane.Quiet.fence,a.clock]

theorem fourth_clock : weight (xs.take (a.index+3)) = n := by
  have q := weight.quiet (Lane.Quiet.waiting (fp := stateWord t 3080)
    (n := 3*(m+1)) (x := a.test) (y := a.read)) a.poll
  rw [weight.one] at q
  rw [weight.next a.third,a.third_clock,q,Nat.add_zero]

theorem later : weight (xs.take (a.index+4)) = n+1 := by
  have h := a.fourth
  unfold Bar.item at h
  rw [List.getElem?_cons_zero] at h
  rw [weight.next h,a.fourth_clock,ite_eq_left]
  split <;> exact ⟨_,_,_,0,0,rfl⟩

theorem after {j} (h : n < weight (xs.take j)) : a.index+3 < j := by
  by_contra! bad
  exact h.not_ge ((weight.take_mono xs bad).trans a.fourth_clock.le)

theorem unique {u : Nat} (b : Site t xs u n) : a.index = b.index := by
  have left := a.after (j := b.index+4) (by rw [b.later]; omega)
  have right := b.after (j := a.index+4) (by rw [a.later]; omega)
  omega

end Site
end Lachesis.TopkMask.Signal
#print axioms Lachesis.TopkMask.Signal.Site.unique
