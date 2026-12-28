import Kernels.FA4SplitContext.MatrixScript
import Kernels.FA4SplitContext.SoftGuide
import Kernels.FA4SplitContext.SoftTensorRule

/-! # Position-aware meeting lists
The warp shares one list of offers. Each lane uses its own list of
record positions, allowing skipped loads and predicated stores. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare
open W15 (OfferAt Table)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j pc n : Nat} {z : State} {x : Entry Location}
  {u v : List OfferAt} {es ys xs : List (Entry Location)}
  {value : Nat → Nat} {P : Combine.Path H t xs z n}

def Covered (P : Combine.Path H t xs z n) (j : Nat) (u : List OfferAt)
    (es : List (Entry Location)) : Prop :=
  ∀ (K : Table) (m : Nat), K.accepts xs →
    (∀ i o, u[i]? = some o → K.site (m+i) = o.1 ∧ K.value (m+i) = o.2) →
    Guide P K m j es ∧ meetings es = u.length

theorem Covered.nil : Covered P j [] [] :=
  fun _ _ _ _ => ⟨.nil,rfl⟩

theorem Covered.script (A : Tile.Matrix.Tracks H t u es) : Covered P j u es := by
  intro K m ok get
  have plan := A K m get
  exact ⟨Guide.of_script ok plan,Nat.add_left_cancel plan.total⟩

theorem Covered.append (A : Covered P j u es) (B : Covered P (j+es.length) v ys) :
    Covered P j (u ++ v) (es ++ ys) := by
  intro K m ok get
  obtain ⟨left,eq⟩ := A K m ok (fun i o hi => get i o (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi))
  obtain ⟨right,eq'⟩ := B K (m+meetings es) ok (by
    intro i o hi
    rw [eq,Nat.add_assoc]
    exact get (u.length+i) o (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hi]))
  exact ⟨.append left right,by simpa [meetings] using congrArg₂ Nat.add eq eq'⟩

theorem Covered.nonmeeting (mt : x.meets = 0)
    (make : ∀ {K : Table} {m}, K.accepts xs → Rule P K m j x)
    (A : Covered P (j+1) u es) : Covered P j u (x::es) := by
  intro K m ok get
  obtain ⟨tail,count⟩ := A K m ok get
  refine ⟨.step (make ok) (by rw [mt]; exact tail),?_⟩
  change x.meets + meetings es = _
  rw [mt,Nat.zero_add,count]

theorem Covered.meeting (mt : x.meets = 1)
    (make : ∀ {K : Table} {m}, K.accepts xs → K.site m = pc → K.value m = value → Rule P K m j x)
    (A : Covered P (j+1) u es) : Covered P j ((pc,value)::u) (x::es) := by
  intro K m ok get
  obtain ⟨s,a⟩ := get 0 _ rfl
  obtain ⟨tail,count⟩ := A K (m+1) ok (by
    intro i o hi
    rw [show m+1+i=m+(i+1) by omega]
    exact get (i+1) o hi)
  refine ⟨.step (make ok s a) (by rw [mt]; exact tail),?_⟩
  change x.meets + meetings es = u.length+1
  rw [mt,count,Nat.add_comm]

theorem Covered.named {id : BarId} {count wait}
    (A : Covered P (j+1) u es) :
    Covered P j ((pc,fun _ => id.val)::u)
      (Prepare.named (S.prog.env t) pc id count wait :: es) :=
  .meeting rfl (fun ok s a => .role ok (.named s a)) A

theorem Covered.exchange (A : Covered P (j+1) u es) :
    Covered P j ((pc,value)::u) (Prepare.exchange (S.prog.env t) pc value :: es) :=
  .meeting rfl (fun ok s a => .role ok (.shfl s a)) A

theorem Covered.tcWait {store}
    (A : Covered P (j+1) u es) :
    Covered P j ((pc,fun _ => 0)::u)
      (tensorWait (S.prog.env t) pc store :: es) :=
  .meeting rfl (fun ok s a => .role ok (.tcWait s a)) A

theorem Covered.fence {kind} (A : Covered P (j+1) u es) :
    Covered P j u (Tile.fenceAt pc kind::es) :=
  .nonmeeting rfl (fun ok => .role ok W15.Loader.fenceAt) A

theorem Covered.arrive {fp tx} (A : Covered P (j+1) u es) :
    Covered P j u (Tile.release pc fp tx::es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ (fun _ _ _ _ _ _ => trivial)) A
  rintro _ ⟨_,rfl⟩
  simp

theorem Covered.wait {fp odd} (A : Covered P (j+1) u es) :
    Covered P j u (Tile.observe pc fp odd::es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ (fun _ _ _ _ _ _ => trivial)) A
  rintro _ ⟨_,_,rfl⟩
  simp

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Covered.append
