import Kernels.MegaMhc.Placed
import Kernels.MegaMhc.Real
import Proofs.Exist.Ended
import Proofs.Exist.Decoded

/-! # The stream can be run, if it is safe

Each launch is fit by itself (`alone`), and the copies name the host's maps (`placed_maps`), so safety gives a complete run (`runs_of_safe`). The host has a stream that the contract admits, and the text has no line that a compiler may read otherwise (`decodes`). -/

namespace Lachesis.MegaMhc
open Front

set_option maxRecDepth 100000

private theorem immediate : (text.program.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by decide +kernel
private theorem stops_ok : stops text.program.body = true ∧ text.program.body ≠ [] := ⟨by decide +kernel, by intro h; cases h⟩

/-- **Each launch is fit by itself.** -/
theorem alone {S : Launches} (h : Hosted S) (κ : Fin S.launches.length) : Launches.Alone S.launches[κ] := by
  have h := h.setup κ
  have hd : S.launches[κ].d = text.program := h.dec
  have hm : S.launches[κ].multi = [] := h.multi
  have ho := Launches.own_plain hm
  have hf := h.call.choose_spec
  refine ⟨?_, fun t => ?_, fun i j hi hj e => ?_⟩
  · rw [ho]
    refine Exist.basis_of_tiled (by rw [hd]; exact .of_text text.decoded) h.admits.tiles h.admits.even (Exist.counts_of_immediate (by rw [hd]; exact immediate)) (Exist.syncs_of_immediate (by rw [hd]; exact immediate)) fun p hp a ha => ?_
    have h1 := hf.tensors.mem_iff.1 hp
    rw [maps_eq] at h1
    obtain ⟨⟨b, i⟩, h2, rfl⟩ := List.mem_map.1 h1
    have hb := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h2)
    simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cases ha; decide)
  · have hs := stops_ok
    rw [← hd] at hs
    exact Env.ends (e := (Launches.own S.launches[κ]).env t) hs.1 (List.length_pos_iff.2 hs.2)
  · have e1 : S.launches[κ].memory = memory κ.val := h.mem
    rw [e1] at e
    have hl : S.launches[κ].ℓ.allocs.length = 16 := by
      have := congrArg List.length hf.layout
      simpa [buffers, inputs] using this
    rw [hl] at hi hj
    unfold memory at e; split_ifs at e <;> omega

/-- **A safe stream has a complete run.** -/
theorem runs_of_safe {S : Launches} (h : Hosted S) (hs : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨ds, -, -, h3⟩ := id h
  exact Launches.realizable_of_safe h3 (alone h) (placed_maps h) hs

/-- **What the claim asks beside the runs**: the text decodes, with nothing to warn of, and the contract holds of a stream that a host can make. -/
theorem decodes : ∃ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ (∀ d ∈ ds, d.warned.unfused = 0 ∧ d.warned.guardedUni = 0) ∧ ∃ S, S.Admits ds ∧ Contract S ds := by
  obtain ⟨ds, h1, h2, h3⟩ := real_is
  refine ⟨ds, h1, fun d hd => ?_, _, h2, h3⟩
  rw [Hosted.texts h1] at hd
  rw [List.mem_singleton.1 hd]
  exact ⟨rfl, rfl⟩

/-- **The claim, from safety.** -/
theorem claim_of_safe (safe : ∀ S, Hosted S → S.prog.Safe) : LaunchesClaim [text] Contract := by
  obtain ⟨ds, h1, h2, h3⟩ := decodes
  exact ⟨ds, h1, h2, h3, fun S ha hc => have h : Hosted S := ⟨ds, h1, hc, ha⟩; ⟨safe S h, runs_of_safe h (safe S h)⟩⟩
end Lachesis.MegaMhc
