import Kernels.AllReduce.CountNormRecords
import Kernels.AllReduce.Norm.Plan
import Kernels.AllReduce.Push.PollAddress

/-! # A norm thread's two control accesses before the grid

Only lane zero issues the asynchronous increment. Polls come after the load on every path, whether or not this block has performed its increment. -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t} {j r n x u i : Nat} {all : Bool}

namespace Norm.Plan
variable (p : Plan P j r n x u)
include p

theorem control : P.recd (entry t.1.val+20) =
    readVec (heapVec t.1.val 8 0 4 4) .weak p.first.told := by
  apply (p.front.path.record ?_).2.2
  simp only [List.mem_append,loadActs,List.mem_cons]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl trivial))))))))))

theorem increment (h : t.2.2.val = 0) :
    entry t.1.val+52 < gridAt u p.saveAt ∧
    P.recd (entry t.1.val+52) = countAdd t.1.val p.inc := by
  suffices (entry t.1.val+52,countAdd t.1.val p.inc) ∈
      arrivals (S:=S) t (entry t.1.val) p.count p.inc by
    exact (p.front.path.record (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ this))))))).2
  simp [arrivals,h]

theorem checked (hl : Launch C t.1.val j r n S.launches[t.1]) (hr : r < 8)
    (hx : x < 2048) (hu : u < 896) (hi : i < gridAt u p.saveAt)
    (correct : all = true → entry t.1.val+20 < i →
      p.first.get 0 = (C.turn+j)%3 ∧ p.first.get 2 = C.size) :
    BeforeGrid t.1.val all (i ≠ entry t.1.val+20 ∧ (t.2.2.val = 0 → i ≠ entry t.1.val+52))
      (P.recd i) := by
  rcases (p.front.path.at_step (Nat.zero_le _) hi).2 with empty|mem
  · rw [empty]; exact ⟨by simp,fun _ => apartWords.empty⟩
  simp only [List.mem_append] at mem
  rcases mem with ((((((ad|load)|arr)|poll)|save)|row)|warp)|out
  · unfold admission at ad
    split at ad
    · contradiction
    rw [(Prod.mk.inj (List.mem_singleton.mp ad)).2]
    simp [BeforeGrid,apartWords]
  · exact BeforeGrid.head And.left load
  · exact BeforeGrid.start And.right arr
  · have quiet := p.result.quiet _ _ poll
    refine ⟨?_,fun _ => ?_⟩
    · intro stage hs he
      simpa using quiet.2 _ hs _ he
    cases all with
    | false => exact apartWords.quiet quiet
    | true =>
      have later := (p.poll.record poll).1
      obtain ⟨turn,size⟩ := correct rfl (by unfold afterArrival at later; split_ifs at later <;> omega)
      have res := p.result
      rw [ptr_eq H hl hr hx hu turn size] at res
      exact apartWords.action (res.actions (Push.norm_located H hl hr hx hu) _ _ poll)
        (fun _ _ _ _ => offWords.heapBytes (by omega) (by omega))
  · exact BeforeGrid.saved save
  · exact BeforeGrid.rows row
  · exact BeforeGrid.reduction warp
  · exact BeforeGrid.out out

end Norm.Plan

namespace History

abbrev NormPlans (path : ∀ t, H.Prefix t) :=
  ∀ t : S.Thread, 8 ≤ t.1.val % 16 →
    Norm.Plan (path t) (t.1.val/16) (t.1.val%8) (C.rows.getD (t.1.val/16) 0)
      t.2.1.val t.2.2.val

theorem NormPlans.checked {path : ∀ t, H.Prefix t} (N : NormPlans path) (ht : 8 ≤ t.1.val % 16)
    (hi : i < Norm.gridAt t.2.2.val (N t ht).saveAt)
    (correct : all = true → entry t.1.val+20 < i →
      (N t ht).first.get 0 = (C.turn+t.1.val/16)%3 ∧ (N t ht).first.get 2 = C.size) :
    Norm.BeforeGrid t.1.val all (i ≠ entry t.1.val+20 ∧ (t.2.2.val = 0 → i ≠ entry t.1.val+52))
      ((path t).recd i) := by
  obtain ⟨hx,hu⟩ := H.norm_dims t ht
  exact (N t ht).checked (H.contract.call t.1) (by omega) (hx.trans_le (H.contract.bounds t.1).2) hu hi correct

end History
end Lachesis.AllReduce
