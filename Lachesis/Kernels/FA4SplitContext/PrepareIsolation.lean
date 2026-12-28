import Kernels.FA4SplitContext.PrepareMemory
import Kernels.FA4SplitContext.PrepareParams

/-! # Events touching a non-allocation location belong to its launch

The location is private to the launch even in a bad suffix, where the
meaning of the numbered instructions has not yet been established. -/

namespace Lachesis.FA4SplitContext.History
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {i : Nat} {r : StepOut (Option Nat × Loc)}

theorem raw_record (hr : (H.runs t)[i]? = some r) :
    ∃ q : StepOut Loc, r = q.map (fun l => (some t.1.val,l)) := by
  have valid {s z r} (hv : Valid (S.prog.env t) s r z) :
      ∃ q : StepOut Loc, r = q.map (fun l => (some t.1.val,l)) := by
    have ren : Pair.Renames (fun l => (some t.1.val,l))
        (Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)).pair
        (S.prog.env t).pair := by
      unfold Launches.late
      split <;> exact Launches.pair_own t
    rw [Launches.env_own t] at hv
    obtain ⟨q,_,rfl⟩ := (Rename.valid ren).mp hv
    exact ⟨q,rfl⟩
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|fail
  · exact valid v
  cases fail with
  | error => exact ⟨StepOut.fail ⟨[],[]⟩,rfl⟩
  | unset _ _ _ v _ =>
    obtain ⟨q,rfl⟩ := valid v
    exact ⟨q.fail,(StepOut.map_fail _ _).symm⟩

theorem raw_owner {j k x κ l} (at_ : ownAt H.runs t i k j = some x)
    (hl : (κ,l) ∈ x.fp) : κ = some t.1.val := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨q,rfl⟩ := H.raw_record hr
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨b,_,rfl⟩ := Launches.mem_own
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩ :
      x ∈ (q.map (fun l => (some t.1.val,l))).own.flatten)
  cases b with
  | acc a =>
    have h : (κ,l) ∈ a.fp.map (fun l => (some t.1.val,l)) := hl
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    exact (Prod.mk.inj eq).1.symm
  | meet => exact (Prod.mk.inj (List.mem_singleton.mp hl)).1
  | _ => contradiction

theorem owner {e : H.E} {q k x κ l}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (κ,l)]
    (ev : H.X.ev e = .own t q k x) (hl : H.X.In e (κ,l)) : κ = some t.1.val := by
  obtain ⟨i,j,rfl,hx⟩ := H.own ev
  exact H.raw_owner hx (lone.mem.mp (by rwa [In,fp_own ev] at hl))

theorem unit_owner {e : H.E} {idx b κ l}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (κ,l)]
    (ev : H.X.ev e = .unit idx b) (hl : H.X.In e (κ,l)) :
    ∃ t : S.Thread, ∃ i : Nat, ∃ r : StepOut (Option Nat × Loc), κ = some t.1.val ∧ (H.runs t)[i]? = some r ∧ r.unit ≠ [] := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,x,_,hr,hx,_,hb⟩ := Prog.unit_name hn ev
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit ev,hb.1] at hl
  have raw := lone.mem.mp hl
  refine ⟨u,i,r,?_,hr,fun h => ?_⟩
  · obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩ :
        x ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact (Prod.mk.inj eq).1.symm
  · simp [h] at hx

end Lachesis.FA4SplitContext.History
