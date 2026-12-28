import Kernels.FA4Backward.Post.Program
import Kernels.FA4Backward.Logged

/-! # The two sides of a converter's shared-memory transfer -/

namespace Lachesis.Backward.Post
open Front Script Setup
open AllReduce (readVec writeVec)
variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {x : Grad}
  {c : Calculation} {j i k : Nat} {z : Nat → Nat} {v : Told} {r : Record}

theorem Computed.locate (h : Computed D H x t c) (hr : r ∈ c.records D x t) :
    ∃ i : Nat, (H.runs t)[i]? = some r := by
  obtain ⟨_,_,path⟩ := h
  exact path.mem (List.mem_reverse.mpr hr)

theorem Computed.spill (h : Computed D H x t c) (hj : j < 16) :
    ∃ i : Nat, (H.runs t)[i]? = some (spillRecord x t j c.scale.pairs) := by
  apply h.locate
  exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_reverse.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)))))

theorem Computed.gathered (h : Computed D H x t c) (hj : j < 16)
    (live : row t j < left D x t) :
    ∃ i : Nat, (H.runs t)[i]? = some (reload t j (c.answers j)) := by
  apply h.locate
  refine .tail _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  cases j with
  | zero =>
    apply List.mem_append_left
    rw [leading,ite_eq_left live]
    exact .tail _ (.head _)
  | succ j => exact List.mem_append_right _ (reload_mem _ _ (by omega) hj)

theorem quartet_at (z : Nat → Nat) (j : Nat) (hk : k < 4) :
    (quartet z j)[k]? = some (z (4*j+k)) := by
  interval_cases k <;> rfl

theorem spill_at (hr : (H.runs t)[i]? = some (spillRecord x t j z)) (hk : k < 4) :
    ownAt H.runs t i 0 k = some (.acc
      ⟨sharedWord t (scatter x t j) k,.write .weak (z (4*j+k) % 2^32)⟩) := by
  rw [ownAt,hr]
  interval_cases k <;> rfl

theorem reload_at (hr : (H.runs t)[i]? = some (reload t j v)) (hk : k < 4) :
    ownAt H.runs t i 0 k = some (.acc
      ⟨sharedWord t (gather t j) k,.read .weak .ret (v.own k)⟩) := by
  rw [ownAt,hr]
  interval_cases k <;> rfl

theorem Computed.sent_pair (h : Computed D H x t c) (all : S.prog.Executes H.runs H.X)
    (hj : j < 16) (hk : k < 4) :
    ∃ w : H.E, ∃ i, H.X.ev w = .own t (t,i) 0 (.acc
      ⟨sharedWord t (scatter x t j) k,.write .weak (c.scale.pairs (4*j+k))⟩) := by
  obtain ⟨i,hr⟩ := h.spill hj
  have hw := spill_at hr hk
  rw [Nat.mod_eq_of_lt (ConvertTrace.lt h.1 (by omega : 4*j+k < 64))] at hw
  obtain ⟨w,he⟩ := all.own_event hw
  exact ⟨w,i,he⟩

theorem Computed.got_pair (h : Computed D H x t c) (all : S.prog.Executes H.runs H.X)
    (hj : j < 16) (hk : k < 4) (live : row t j < left D x t) :
    ∃ r : H.E, ∃ i, H.X.ev r = .own t (t,i) 0 (.acc
      ⟨sharedWord t (gather t j) k,.read .weak .ret ((c.answers j).own k)⟩) := by
  obtain ⟨i,hr⟩ := h.gathered hj live
  obtain ⟨r,he⟩ := all.own_event (reload_at hr hk)
  exact ⟨r,i,he⟩

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Computed.sent_pair
#print axioms Lachesis.Backward.Post.Computed.got_pair
