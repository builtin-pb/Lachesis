import Kernels.GatedDelta.TruthInputs
import Kernels.GatedDelta.StateTask

/-! # A load of one of the host's words -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {i : Nat} {r : Rec}

/-- **A load of a host's word that is performed** gives the word. -/
theorem word_at (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) {p x : Nat} {a : Src Nat} (hp : (H.st t i).pc = p) (hc : line p = (none, .ld .weak (.sp .global) 4 [x] a))
    {y : Arr} (hy : y ∉ [Arr.out, .pool, .work]) {s : Nat} (hs : 4 * s + 4 ≤ y.size k) (ha4 : y.addr k % 4 = 0) (ha : (H.st t i).val (env k d t) a = some (y.addr k + 4 * s)) :
    (H.st t (i + 1)).regs x = some (k.word (y.addr k + 4 * s)) := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  rw [← hp] at hc
  rw [hc] at hcd
  have hl : (env k d t).elems (.sp .global) 4 1 (y.addr k + 4 * s) = some [gl k (y.addr k + 4 * s) 4] := by
    rw [Env.elems_one, H.setup.glBytes t (H.setup.buffer y) (w := 4) (al := 4) (by omega) (by omega) (by decide) (by decide) (by omega)]; rfl
  rcases T.next hr with hv | hn
  · obtain ⟨u, z, hst⟩ := Flow.took hcd rfl hv
    simp only [Instr.step, loadStep, ha, List.length_singleton, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨h4, h5⟩ := hst
    have hev : ownAt H.runs t i 0 0 = some (.acc ⟨gl k (y.addr k + 4 * s) 4, .read .weak .ret (u.own 0)⟩) := by
      rw [own_at hr, ← h4]; rfl
    obtain ⟨e, he⟩ := hh i le_rfl hev
    rw [← h5]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    simp only [TState.set, TState.adv, ite_true]
    rw [H.given he hy (by omega) (by omega)]
  · exfalso
    have can : Can (env k d t) (H.st t i) (.ld .weak (.sp .global) 4 [x] a) := by
      refine ⟨.all, .all, ?_⟩
      simp only [Instr.step, loadStep, ha, List.length_singleton, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact ⟨_, _, rfl⟩
    obtain ⟨_, _, hz⟩ := can.valid hcd rfl
    exact hn.noStep.2 _ _ hz

end History
end Lachesis.GatedDelta
