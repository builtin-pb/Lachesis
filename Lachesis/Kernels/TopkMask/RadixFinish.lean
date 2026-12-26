import Kernels.TopkMask.RadixCarry
import Kernels.TopkMask.RangePiece

/-! # Transferring the last prefix to the masking loop

Identify the raw reply at PC585. This suffices for every decomposition
of the mask because its first record is determined by the label. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i j : Nat} {A : Crew T κ c i}

theorem pivot (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (between : A.Between) (hj : j < 1024) :
    Transfer H.X (A.pair 4 0) (A.pair 4 0) ∧
      ((T (A.thread j)).seq.atRow i).Pivot (A.thread j) (assigned (A.thread j) i)
        (unkey (A.pair 4 0)) := by
  have ready := A.ready exec whole (show 3 < 4 by decide)
  obtain ⟨_,hit,own⟩ := A.leader 3 (show 0 < 2 by decide)
  obtain ⟨E,⟨store⟩⟩ := ready 0 (by decide) 24 (by decide) hit own
  let r := A.body j
  let t := A.thread j
  obtain ⟨y,p,_,_,first,shape,_⟩ := r.mask.contents
  have read : r.last[0]? = some (585,Action.reads [Lane.sharedWord t 2048] y) := by
    rw [shape,List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1,first]
  have get := r.mask_get read
  have seen : r.maskIndex 0 < (T t).path.count := by
    rw [whole]
    exact (List.getElem?_eq_some_iff.mp get).1
  let x : Ev (Option Nat × Loc) :=
    .acc ⟨Lane.sharedWord t 2048,.read .weak .ret (y.own 0)⟩
  obtain ⟨R,he⟩ := exec.own_event ((T t).ownAt_of (k := 0) (l := 0) (x := x) seen get rfl)
  let load : r.MaskAt 585 R x := ⟨0,0,0,_,read,rfl,seen,he⟩
  obtain ⟨tr,raw⟩ := adjacent (d := 4) (j := j) (o := 2048) clean between
    (.digit store) (.pivot load) hj (.inl rfl) (A.pair_bound 4 0) (Val.loads 4 (y.own 0) (p.num 0))
  rw [raw,Val.loaded,Nat.mod_eq_of_lt (A.pair_bound 4 0)] at tr
  refine ⟨tr, Turn.pivot_of r.eq r.mask read ?_⟩
  rw [key_unkey (A.pair_bound 4 0),raw]

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.pivot
