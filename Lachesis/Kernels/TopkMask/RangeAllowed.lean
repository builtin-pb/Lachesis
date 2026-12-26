import Kernels.TopkMask.Decision
import Kernels.TopkMask.RangeOutputs
import Kernels.TopkMask.RangeInput
import Kernels.TopkMask.RangeStageEvents

/-! # Global write locations, independently of the data read

A word in a CTA's shared region cannot witness a global write. In the
vector loops the only global writes are to the output words. The
remaining global writes are whole words inside a group's record. -/

namespace Lachesis.TopkMask.History
open Front Exec VectorPass

variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
  {n k o i m r pc j : Nat} {x : Ev (Option Nat × Loc)} {z : Record}
  {l : Option Nat × Loc} {op : Op Empty .thread} {q : S.Thread × Nat}

/-- Each byte of a named CTA variable stays in this launch and block. -/
theorem shared_space (H : History S) (κ : Fin S.launches.length) (name : String) (c b : Nat) :
    H.X.space (some κ.val, .byte name (some (c,none)) b) = .shared := by
  rw [H.graph.space]
  exact Launches.space_byte κ (.byte name (some (c,none)) b)

private theorem not_global {name : String} {f : Nat → Nat} (hl : H.X.In E l)
    (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t q k (.acc ⟨(List.range 4).map (fun b =>
      (some t.1.val, .byte name (some (t.2.1.val,none)) (f b))), op⟩)) : False := by
  rw [In, fp_own he] at hl
  simp only [Ev.fp, List.map_map] at hl
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
  have h : Space.shared = .global := (H.shared_space t.1 name t.2.1.val (f b)).symm.trans hg
  cases h

theorem not_shared (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t q k (.acc ⟨Lane.sharedWord t o, op⟩)) : False :=
  not_global (name := smem) (f := (o + ·)) hl hg he

namespace Allowed

theorem state (he : H.X.ev E = .own t q k (.acc ⟨stateWord t o, op⟩))
    (ho : o + 4 ≤ 3104) (hal : o % 4 = 0) : H.StateAccess E t := by
  have ht := H.cta t
  obtain ⟨_, hc⟩ := H.call t.1
  have := hc.state_bounds (a := t.2.1.val / 3) (u := o+3) (by omega) (by omega)
  refine ⟨3104 * (t.2.1.val / 3) + o, by omega, by omega, by omega, by simp [thOf,he], ?_⟩
  rw [fp_own he]
  simp only [Ev.fp, stateWord, List.map_map]
  exact List.map_congr_left fun b _ => hc.byte 0 _

theorem of_shared (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t q k (.acc ⟨Lane.sharedWord t o, op⟩)) : H.StateAccess E t :=
  (not_shared hl hg he).elim

theorem of_flag (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t q k (.acc ⟨Reset.flag t, op⟩)) : H.StateAccess E t :=
  (not_global (name := flagName) (f := id) hl hg he).elim

theorem of_vector {xs : Actions} {f ld st : Nat → Nat} {a : Replies}
    (he : H.X.ev E = .own t (t,n) k x)
    (hr : r < rows S.launches[t.1].ℓ) (out : Outputs t r f ld st a xs)
    (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[j]?) = some x) : H.Global E t := by
  obtain ⟨v, hv, _, hj, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := out.classify hit own
  · exact .input (Input.logits hr hv hj he)
  · exact .output r (col t v j) hr (col_bound H hv hj)
      (H.word_of_write he).1 (by simp [Reads,acc?,he,Op.reads])

theorem of_stage {a : Replies} (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (hr : r < rows S.launches[t.1].ℓ)
    (hit : (Stage.script t r Script.finish m a)[i]? = some (pc,z))
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.Input E := by
  obtain ⟨v, hv, _, ⟨hj, _, _, rfl⟩ | ⟨e, _, _, _, _, rfl⟩⟩ := Stage.classify hit own
  · exact Input.logits hr hv hj he
  · exact (not_shared hl hg he).elim

end Allowed
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Allowed.state
#print axioms Lachesis.TopkMask.History.Allowed.of_vector
#print axioms Lachesis.TopkMask.History.Allowed.of_stage
