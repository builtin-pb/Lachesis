import Kernels.FA4SplitContext.MapProtectLocal

/-! # A rendezvous contributes no global write or fresh mbarrier -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec
open Dispatch (Location Record)
open CScan (localLoc)
variable {S : Launches} {t : S.Thread}
  {s z : State} {r : Record} {i : Instr Reg} {p : Pick} {u : Told} {x : Nat}

theorem warp {so ord rest ok}
    (h : meetStep (S.prog.env t) s i x ord u p rest so ok = some (r,z))
    (hs : Own S i rest) : OK S i r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals refine ⟨?_,by simp [StepOut.fail]⟩
  all_goals
    intro b mem
    simp [StepOut.fail,syncEvs,meetEv] at mem
  all_goals
    rcases mem with rfl|rfl|mem
    · simp [Op.writes,meet]
    · simp [Op.writes]
    exact hs b (List.mem_flatten.mpr mem)

theorem tensor {rs after}
    (h : tcStep (S.prog.env t) s i x u p rs after = some (r,z))
    (hs : ∀ st, rs () = some st → Own S i st) (ha : Own S i after) : OK S i r := by
  unfold tcStep at h
  by_cases lead : (S.prog.env t).leads = true
  · simp only [lead,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨st,hst,h⟩ := h
    apply warp h
    intro b mem
    rw [List.flatten_append,List.mem_append] at mem
    exact mem.elim (hs st hst b) (ha b)
  simp only [lead,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.nil_append] at h
  exact warp h ha

theorem issue {c us s₀}
    (h : tcIssue (S.prog.env t) s i x u p c us s₀ = some (r,z))
    (hu : ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, localLoc S l) : OK S i r := by
  simp only [tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨r₀,s₁⟩,hm,h⟩ := h
  cases h
  obtain ⟨own,_⟩ := warp hm (by simp [Own])
  refine ⟨?_,by simpa using hu⟩
  intro b mem
  exact own b (by simpa using mem)

def rendezvous : Instr Reg → Bool
  | .bar .. | .barWarp .. | .shfl .. | .vote .. | .elect .. | .setmaxnreg | .tcWait .. => true
  | _ => false

theorem barSites {b : BarId} {k x n w wait u v} :
    Own S i (barEvs ((S.prog.env t).bar b) k x n w wait u v) := by
  intro d hd
  cases wait <;> simp [barEvs] at hd
  · subst d
    simp [bar]
  rcases hd with rfl|rfl <;> simp [bar,Op.writes]

set_option maxHeartbeats 1300000 in
theorem meets (yes : rendezvous i)
    (h : Instr.step (S.prog.env t) s u p i = some (r,z)) : OK S i r := by
  cases i <;> simp only [rendezvous,Bool.false_eq_true] at yes
  case' bar f => cases f
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    try cases_type* Exists And
    subst_vars
    refine warp ‹_› ?_
  case setmaxnreg =>
    rename_i l hl _
    intro d mem
    simp at mem
    subst d
    exact ⟨by simp,fun _ l' h' => .inl (by rw [List.mem_singleton.mp h']; exact wg hl)⟩
  all_goals first | exact barSites | simp [Own]

end Lachesis.FA4SplitContext.Tile.Effect
