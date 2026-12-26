import Kernels.TopkMask.Text
import Kernels.TopkMask.Contract
import Proofs.Exist.Ended

/-! # From safety to an execution of the stream

All the barriers are uncounted. No parameter is large enough to
place a tensor map, and no instruction copies through one. -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {g : Launched}

set_option maxRecDepth 100000 in
theorem text.checks : Front.checks text.program = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem noCopies : text.program.body.all (fun p => match p.2 with
    | .cpBulk .. => false | _ => true) = true := by decide +kernel

theorem small_params : ∀ q ∈ text.program.params, q.size < 128 := by
  have h : text.program.params.all (fun p => p.size < 128) := by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

/-- The kernel's parameters are all scalar. -/
theorem no_maps {ℓ : KLaunch} (h : ℓ.Admits text.program) : ℓ.maps = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  obtain ⟨q, n, hq, h₁, h₂, -⟩ := (h.maps p hp).2.1
  have := small_params q (List.of_mem_zip hq).1
  omega

theorem Contract.call {ds} (hc : Contract S ds) (hg : g ∈ S.launches) :
    ∃ state j, Call state j g := by
  obtain ⟨state, hc⟩ := hc.2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨state, j, hc j _ (List.getElem?_eq_getElem hj)⟩

theorem admitted (ha : S.Admits [text.program]) (hg : g ∈ S.launches) :
    g.d = text.program ∧ g.ℓ.Admits text.program := by
  obtain ⟨hd, hl, -⟩ := ha.2.1 _ hg
  have h := List.mem_singleton.mp hd
  exact ⟨h, h ▸ hl⟩

theorem runs_of_safe (ha : S.Admits [text.program]) (hc : Contract S [text.program])
    (hs : S.prog.Safe) : Realizable S.prog := by
  refine Launches.realizable ha ?_ ?_ ?_ ?_ ?_ ?_ hs
  · exact fun _ hd => ⟨text, (List.mem_singleton.mp hd).symm ▸ text.decoded⟩
  · exact fun _ hd => (List.mem_singleton.mp hd).symm ▸ text.checks
  · intro g hg p hp
    rw [no_maps (admitted ha hg).2] at hp
    cases hp
  · intro g hg i k _ _ hik
    obtain ⟨_, _, h⟩ := hc.call hg
    rw [h.ordinary.2] at hik
    unfold memory at hik
    split_ifs at hik <;> omega
  · intro g hg
    obtain ⟨_, _, h⟩ := hc.call hg
    exact h.ordinary.1
  · intro _ _ _ _ _ _ t s _ _ _ _ guard dw sw dst src sz mb cm two n line
    have eq : S.launches[t.1].d = text.program := (admitted ha (List.getElem_mem t.1.isLt)).1
    rw [eq] at line
    exact False.elim (Bool.false_ne_true (List.all_eq_true.mp noCopies _ (List.mem_of_getElem? line)))

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.runs_of_safe
