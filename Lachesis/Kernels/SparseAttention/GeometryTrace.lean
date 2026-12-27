import Kernels.SparseAttention.GeometryHandoff

/-! # What a lane contributes to a PV product

The first iteration omits the wait for the old PV and all rescaling.
Later iterations publish P after that wait and may rescale eight strips.
The arrival is after all writes in both cases. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {t : Thread k} {i j a m n : Nat} {moves : Bool}
  {f : Nat → Nat} {xs : List Tree.Item} {q : Tree}

namespace Soft
open Lachesis.SparseAttention.Tree

def oldPV (j : Nat) := if j = 0 then 0 else 1
def scaleLength (j : Nat) (moves : Bool) := if j ≠ 0 ∧ moves then 42 else 0
def scaleMeets (j : Nat) (moves : Bool) := if j ≠ 0 ∧ moves then 32 else 0

def pSite (t : Thread k) (f : Nat → Nat) (z : Nat) :=
  store 4 ((List.range 4).map fun u => smBytesAt t.1 (prob t z+u*4) 4)
    ((List.range 4).map fun u => f (4*z+u)) .done

structure Handoff (t : Thread k) (i j a : Nat) (moves : Bool) (f : Nat → Nat)
    (m : Nat) (xs : List Tree.Item) : Prop where
  length : xs.length = oldPV j+7+scaleLength j moves
  previous : j ≠ 0 → Site xs 0 m (wait t.1 (229464+8*((i-1)%3)) ((i-1)/3+1) .done)
  before : Site xs (oldPV j) m (fence (.proxy (.sp .shared)) .done)
  publish : ∀ z < 4, Site xs (oldPV j+1+z) m (pSite t f z)
  enter : j ≠ 0 ∧ moves → Site xs (oldPV j+5) m (fence .tcAfter .done)
  scale : j ≠ 0 ∧ moves → ∀ u < 8, ∃ x p, Scale.Strip t a u (m+4*u) (oldPV j+6+5*u) xs x p
  leave : j ≠ 0 ∧ moves → Site xs (oldPV j+46) (m+32) (fence .tcBefore .done)
  after : Site xs (oldPV j+5+scaleLength j moves) (m+scaleMeets j moves)
    (fence (.proxy (.sp .shared)) .done)
  arrive : Site xs (oldPV j+6+scaleLength j moves) (m+scaleMeets j moves)
    (Tree.arrive t.1 229552 i t.2 0 .done)

end Soft

namespace Tree.Trace
open Soft

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 180

private theorem beforeP {c : Nat} (tr : Trace m (previousPV c i j q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = oldPV j ∧
      (j ≠ 0 → Site pre 0 m (wait c (229464+8*((i-1)%3)) ((i-1)/3+1) .done)) ∧
      Trace m q ys n .done := by
  unfold previousPV at tr
  split at tr
  · rename_i h
    exact ⟨[],xs,rfl,by simp [oldPV,h],fun e => (e h).elim,tr⟩
  · rename_i h
    obtain ⟨x,ys,rfl,hx,tr⟩ := tr.uncons
    exact ⟨[x],ys,rfl,by simp [oldPV,h],fun _ => ⟨x,rfl,hx,trivial⟩,tr⟩

private theorem publish (tr : Trace m (publishP t f q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = 5 ∧
      Site pre 0 m (fence (.proxy (.sp .shared)) .done) ∧
      (∀ z < 4, Site pre (1+z) m (pSite t f z)) ∧ Trace m q ys n .done := by
  obtain ⟨x,xs,rfl,h,tr⟩ := tr.uncons
  obtain ⟨x0,xs,rfl,h0,tr⟩ := tr.uncons
  obtain ⟨x1,xs,rfl,h1,tr⟩ := tr.uncons
  obtain ⟨x2,xs,rfl,h2,tr⟩ := tr.uncons
  obtain ⟨x3,ys,rfl,h3,tr⟩ := tr.uncons
  refine ⟨[x,x0,x1,x2,x3],ys,rfl,rfl,⟨x,rfl,h,trivial⟩,?_,tr⟩
  intro z hz
  interval_cases z
  · exact ⟨x0,rfl,h0,trivial⟩
  · exact ⟨x1,rfl,h1,trivial⟩
  · exact ⟨x2,rfl,h2,trivial⟩
  · exact ⟨x3,rfl,h3,trivial⟩

private theorem scaled (tr : Trace m (continuePV t j a moves q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = scaleLength j moves ∧
      (j ≠ 0 ∧ moves → Site pre 0 m (fence .tcAfter .done) ∧
        (∀ u < 8, ∃ x p, Scale.Strip t a u (m+4*u) (1+5*u) pre x p) ∧
        Site pre 41 (m+32) (fence .tcBefore .done)) ∧
      Trace (m+scaleMeets j moves) q ys n .done := by
  unfold continuePV at tr
  split at tr
  · rename_i h
    obtain ⟨pre,ys,rfl,hp,h0,steps,h1,tr⟩ := rescale tr
    rw [scaleLength,scaleMeets,ite_eq_left h,ite_eq_left h]
    exact ⟨pre,ys,rfl,hp,fun _ => ⟨h0,steps,h1⟩,tr⟩
  · rename_i h
    rw [scaleLength,scaleMeets,ite_eq_right h,ite_eq_right h]
    exact ⟨[],xs,rfl,rfl,fun e => (h e).elim,tr⟩

theorem handoff (tr : Trace m (Tree.handoff t i j a moves f q) xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ Handoff t i j a moves f m pre ∧
      Trace (m + (if j ≠ 0 ∧ moves then 32 else 0)) q ys n .done := by
  unfold Tree.handoff at tr
  obtain ⟨w,xs,rfl,lw,hw,tr⟩ := beforeP tr
  obtain ⟨p,xs,rfl,lp,hp,writes,tr⟩ := publish tr
  obtain ⟨s,xs,rfl,ls,hs,tr⟩ := scaled tr
  obtain ⟨x,xs,rfl,hx,tr⟩ := tr.uncons
  obtain ⟨y,ys,rfl,hy,tr⟩ := tr.uncons
  let z := [x,y]
  refine ⟨w ++ (p ++ (s ++ z)),ys,by simp [z],?_,tr⟩
  have edge : (w ++ p).length = oldPV j+5 := by rw [List.length_append,lw,lp]
  have endAt : (w ++ p ++ s).length = oldPV j+5+scaleLength j moves := by rw [List.length_append,edge,ls]
  refine ⟨?_,fun h => (hw h).append _,(hp.append _).after w (by omega),
    fun u hu => ((writes u hu).append _).after w (by omega),?_,?_,?_,?_,?_⟩
  · simp only [List.length_append,lw,lp,ls,z,List.length_cons,List.length_nil]; omega
  · intro e
    rw [←List.append_assoc]
    exact (((hs e).1).append z).after (w ++ p) (by omega)
  · intro e u hu
    obtain ⟨x,p',step⟩ := (hs e).2.1 u hu
    rw [←List.append_assoc]
    exact ⟨x,p',step.frame (w ++ p) z (by omega)⟩
  · intro e
    rw [←List.append_assoc]
    exact (((hs e).2.2).append z).after (w ++ p) (by omega)
  · have h : Site z 0 (m+scaleMeets j moves) (fence (.proxy (.sp .shared)) .done) :=
      ⟨x,rfl,hx,trivial⟩
    rw [←List.append_assoc,←List.append_assoc]
    exact h.after (w ++ p ++ s) (by omega)
  · have h : Site z 1 (m+scaleMeets j moves) (Tree.arrive t.1 229552 i t.2 0 .done) :=
      ⟨y,rfl,hy,trivial⟩
    rw [←List.append_assoc,←List.append_assoc]
    exact h.after (w ++ p ++ s) (by omega)

end Tree.Trace
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Tree.Trace.handoff
