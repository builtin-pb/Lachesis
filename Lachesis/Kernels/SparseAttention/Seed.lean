import Kernels.SparseAttention.Catalogue

/-! # The scheduler's two initialization stores -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {i j m : Nat} {r : Rec} {b : Bool} {w : Nat × MbCount}

theorem barrier_quiet (m : Nat) (v : Told) :
    (barrier t m v).NoCancel ∧ Untouched (barrier t m v) := by
  simp [StepOut.NoCancel,Untouched,barrier,Tree.met,launchTail,barEvs,sm]

theorem announce {c : Nat} {m : Nat} {v : Told} :
    (barrier t m v).own ≠ (fresh c w).own := by
  simp [barrier,Tree.met,fresh]

theorem init_bank (t : Thread k) (hw : w ∈ bank t) :
    (fresh t.1 w).NoCancel ∧
    (Untouched (fresh t.1 w) ∨ ∃ b, fresh t.1 w = initRec t.1 b) := by
  refine ⟨by simp [StepOut.NoCancel,fresh],?_⟩
  have h : w = (offset false,CLC.count false) ∨ w = (offset true,CLC.count true) ∨
      w.1 + 8 ≤ 229624 := by
    let P := fun w : Nat × MbCount => w = (offset false,CLC.count false) ∨
      w = (offset true,CLC.count true) ∨ w.1 + 8 ≤ 229624
    have c : controlWords.all (fun w => decide (P w)) := by unfold P; decide +kernel
    have p : pipelineWords.all (fun w => decide (P w)) := by unfold P; decide +kernel
    unfold bank at hw
    split_ifs at hw <;> first
      | exact of_decide_eq_true (List.all_eq_true.mp c _ hw)
      | exact of_decide_eq_true (List.all_eq_true.mp p _ hw)
      | cases hw
  rcases h with rfl|rfl|end_
  · exact .inr ⟨false,rfl⟩
  · exact .inr ⟨true,rfl⟩
  left
  refine ⟨?_,by simp [fresh]⟩
  simp only [fresh,List.mem_singleton,forall_eq,Ev.acc.injEq]
  intro c p ha
  obtain ⟨j,hj,hp⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hj
  simp [sm] at hp
  unfold Shield.Protected
  omega

theorem pre (past : H.Past t i) (early : i < H.start t)
    (hr : (H.runs t)[i]? = some r) :
    r.NoCancel ∧ (Untouched r ∨ ∃ b, r = initRec t.1 b) := by
  rcases in_place hr past early with h|⟨a,w,z,e,_,rfl⟩|⟨m,v,_,_,rfl⟩
  · exact ⟨h.before.1,.inl h.before.2⟩
  · exact init_bank t (w := w) (by rw [e]; simp)
  · exact ⟨(barrier_quiet ..).1,.inl (barrier_quiet ..).2⟩

theorem visible_init (c : Nat) (b : Bool) : ¬Quiet (initRec c b) := by
  intro h
  have q := h.before.2.1
  have mem : sm c (offset b) ∈ mb c (offset b) :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
  exact q _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) _ _ mem
    (by cases b <;> unfold Shield.Protected <;> decide)

theorem fresh_inj {c : Nat} : Function.Injective (fresh c) := by
  intro x y e
  have eq := congrArg StepOut.own e
  simp only [fresh,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.fresh.injEq] at eq
  have he := congrArg List.head? eq.1.1.1
  change some (sm c x.1) = some (sm c y.1) at he
  simp [sm] at he
  exact Prod.ext he eq.1.1.2

end Lachesis.SparseAttention.History
