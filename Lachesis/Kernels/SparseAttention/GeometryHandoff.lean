import Kernels.SparseAttention.SoftTraceSite

/-! # The accumulator handoff, strip by strip

A rescale strip occupies five records and four meetings. A remembered
numeric output occupies the middle position and goes directly to tcSt. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {t : Thread k} {m n a u off : Nat}
  {xs : List Tree.Item} {q : Tree}

namespace Scale
open Lachesis.SparseAttention.Tree

structure Strip (t : Thread k) (a u m off : Nat) (xs : List Tree.Item) (x p : Nat → Nat) : Prop where
  read : Soft.Site xs off m (.ask (tcRead t (682+53*u) (tmemAt (address t u) 0 0)
    (cells t u) (fun _ _ => True)) fun _ _ => .done) (fun y => x = Soft.tensorWord y.told y.pick)
  ready : Soft.Site xs (off+1) (m+1) (tcWait t (683+53*u) false .done)
  multiply : Multiplied x a p
  store : Soft.Site xs (off+3) (m+2) (tcStore t (732+53*u) (tmemAt (address t u) 0 0)
    (cells t u) ((List.range 32).map (word p)) .done)
  finish : Soft.Site xs (off+4) (m+3) (tcWait t (733+53*u) true .done)

theorem Strip.frame {off' : Nat} {x p : Nat → Nat} (h : Strip t a u m off xs x p)
    (pre post : List Tree.Item) (idx : off' = pre.length+off) :
    Strip t a u m off' (pre ++ (xs ++ post)) x p :=
  ⟨((h.read.append post).after pre idx),((h.ready.append post).after pre (by omega)),h.multiply,
    ((h.store.append post).after pre (by omega)),((h.finish.append post).after pre (by omega))⟩

end Scale

namespace Tree.Trace

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 180

private theorem strips (size u : Nat)
    (tr : Trace m ((List.range' u size).foldr (fun v => strip t a v) q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = 5*size ∧
      (∀ v < size, ∃ x p, Scale.Strip t a (u+v) (m+4*v) (5*v) pre x p) ∧
      Trace (m+4*size) q ys n .done := by
  induction size generalizing m u xs with
  | zero => exact ⟨[],xs,rfl,rfl,by simp,tr⟩
  | succ size ih =>
    rw [List.range'_succ,List.foldr_cons] at tr
    obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
    obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
    obtain ⟨x2,xs,rfl,h2,tr⟩ := tr.uncons
    obtain ⟨x3,xs,rfl,h3,tr⟩ := tr.uncons
    obtain ⟨x4,xs,rfl,h4,tr⟩ := tr.uncons
    obtain ⟨pre,ys,rfl,hp,steps,tr⟩ := ih (m := m+4) (u+1) tr
    let b := [x0,x1,x2,x3,x4]
    refine ⟨b ++ pre,ys,rfl,?_,?_,?_⟩
    · rw [List.length_append,hp,show b.length = 5 by rfl]; omega
    · rintro (_|v) hv
      · exact ⟨_,_,⟨x0,rfl,h0,rfl⟩,⟨x1,rfl,h1,trivial⟩,
          h2.effect.2,⟨x3,rfl,h3,trivial⟩,⟨x4,rfl,h4,trivial⟩⟩
      · obtain ⟨x,p,step⟩ := steps v (by omega)
        rw [show u+(v+1) = u+1+v by omega,show m+4*(v+1) = m+4+4*v by omega]
        have h := step.frame (off' := 5*(v+1)) b [] (by rw [show b.length = 5 by rfl]; omega)
        rw [List.append_nil] at h
        exact ⟨x,p,h⟩
    · rw [show m+4*(size+1) = m+4+4*size by omega]
      exact tr

theorem rescale (tr : Trace m (Tree.rescale t a q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = 42 ∧
      Soft.Site pre 0 m (fence .tcAfter .done) ∧
      (∀ u < 8, ∃ x p, Scale.Strip t a u (m+4*u) (1+5*u) pre x p) ∧
      Soft.Site pre 41 (m+32) (fence .tcBefore .done) ∧
      Trace (m+32) q ys n .done := by
  obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
  obtain ⟨pre,xs,rfl,hp,steps,tr⟩ := strips (t := t) (a := a) (m := m)
    (q := fence .tcBefore q) 8 0 tr
  obtain ⟨x,ys,rfl,h,tr⟩ := tr.uncons
  refine ⟨[x0] ++ (pre ++ [x]),ys,?_,?_,⟨x0,rfl,h0,trivial⟩,?_,⟨x,?_,h,trivial⟩,tr⟩
  · simp only [List.append_assoc,List.cons_append,List.nil_append]
  · rw [List.length_append,List.length_append,hp]; rfl
  · intro u hu
    obtain ⟨r,p,step⟩ := steps u hu
    rw [Nat.zero_add] at step
    exact ⟨r,p,step.frame [x0] [x] rfl⟩
  · change (pre ++ [x])[40]? = some x
    rw [List.getElem?_append_right (by omega),hp]; rfl

end Tree.Trace
end Lachesis.SparseAttention
