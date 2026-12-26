import Kernels.TopkMask.Spec
import Kernels.TopkMask.RangeBase

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {κ : Fin S.launches.length} {state : Nat}

/-! # The static flag and the dynamic shared memory -/

def flagName : String :=
  "_ZZN10flashinfer8sampling27RadixGroupResetStateLastCTAILj1024EEEvPNS0_13RadixRowStateEPNS0_32RadixDeterministicCollectScratchEijjE13s_is_last_cta"
def smem : String := "_ZN10flashinfer8sampling4smemE"

theorem shared_layout (n : Nat) :
    (text.program.vars n).vars.filter (·.space == .shared) =
    [⟨flagName, .shared, 1024, 4, 4, []⟩, ⟨smem, .shared, 1040, n, 16, []⟩] := by
  have sh : text.program.V.vars.filter (·.space == .shared) =
      [⟨flagName, .shared, 1024, 4, 4, []⟩, ⟨smem, .shared, 1040, 0, 16, []⟩] := by
    decide +kernel
  have ex : text.program.ext = some smem := by decide +kernel
  rw [KDecoded.vars_shared, sh, ex]
  rfl

theorem flag_ne_smem : flagName ≠ smem := by decide +kernel

namespace Call
section
variable (h : Call state κ.val S.launches[κ]) (hd : S.launches[κ].d = text.program) (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads)
include h hd

private theorem shared_at {a al : Nat} (ha : a < PTX.ctaSharedWindow) :
    (S.prog.env ⟨κ, t⟩).locate (.sp .shared) al a =
      ((text.program.vars S.launches[κ].ℓ.dyn).locate t.1 t.2 .shared al a).map fun l => (some κ.val, l) := by
  have hr : S.launches[κ].ℓ.clusters.rank t.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[κ].ℓ.cluster⟩ t.1.val = 0
    rw [h.block.2]
    exact Clusters.rank_one _ _
  simp only [launch_locate, hd, KLaunch.locate, Vars.locateIn, hr,
    Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, ↓reduceIte]

theorem flag_byte {al b : Nat} (hb : b < 4) (ha : b % al = 0) (hal : 4 % al = 0) :
    (S.prog.env ⟨κ, t⟩).locate (.sp .shared) al (1024 + b) =
      some (some κ.val, .byte flagName (some (t.1.val, none)) b) := by
  rw [h.shared_at hd t (a := 1024 + b) (by unfold PTX.ctaSharedWindow; omega), Vars.locate, shared_layout]
  have hb' : 1024 + b < 1028 := by omega
  simp [hb', ha, hal]

theorem shared_byte {al o : Nat} (ho : o < S.launches[κ].ℓ.dyn) (ha : o % al = 0) (hal : 16 % al = 0) :
    (S.prog.env ⟨κ, t⟩).locate (.sp .shared) al (1040 + o) =
      some (some κ.val, .byte smem (some (t.1.val, none)) o) := by
  have hw : 1040 + o < PTX.ctaSharedWindow := by
    have := h.chunk_bounds
    rw [h.shared] at ho
    unfold PTX.ctaSharedWindow
    omega
  rw [h.shared_at hd t hw, Vars.locate, shared_layout]
  have ne : ¬1040 + o < 1028 := by omega
  simp [ha, hal, ne]
  exact ho

theorem shared_elems {m o : Nat} (hm : 0 < 4 * m) (hb : o + 4 * m ≤ S.launches[κ].ℓ.dyn)
    (ha : o % (4 * m) = 0) (hal : 16 % (4 * m) = 0) :
    (S.prog.env ⟨κ, t⟩).elems (.sp .shared) 4 m (1040 + o) =
      some ((List.range m).map fun e =>
        (List.range 4).map fun b => (some κ.val, .byte smem (some (t.1.val, none)) (o + e * 4 + b))) := by
  simp only [Nat.add_assoc]
  refine elements (f := fun b => (some κ.val, Loc.byte smem (some (t.1.val, none)) (o + b))) ?_ ?_
  · exact h.shared_byte hd t (o := o) (by omega) ha hal
  · intro j hj
    rw [Nat.add_assoc]
    exact h.shared_byte hd t (o := o + j) (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem shared_word {o : Nat} (hb : o + 4 ≤ S.launches[κ].ℓ.dyn) (ha : o % 4 = 0) :
    (S.prog.env ⟨κ, t⟩).bytes (.sp .shared) 4 4 (1040 + o) =
      some ((List.range 4).map fun b => (some κ.val, .byte smem (some (t.1.val, none)) (o + b))) := by
  have := h.shared_elems hd t (m := 1) (by decide) hb ha (by decide)
  rw [Env.elems_one] at this
  obtain ⟨ls, hls, e⟩ := Option.map_eq_some_iff.mp this
  rw [hls]; congr 1
  simpa using e

/-- A staged key reached by the histogram or count loop. -/
theorem key_word {c u n : Nat} (hc : c < 3) (hu : u < 1024)
    (hn : n < visits 1 (span S.launches[κ].ℓ c) u) :
    let o := 2080 + 4 * cursor 1 u n
    (S.prog.env ⟨κ, t⟩).bytes (.sp .shared) 4 4 (1040 + o) =
      some ((List.range 4).map fun b => (some κ.val, .byte smem (some (t.1.val, none)) (o + b))) := by
  have hl := (h.visit_fits (.inl rfl) hc hu hn).1
  have hc' := span_le S.launches[κ].ℓ c
  have hdyn := h.shared
  intro o
  exact h.shared_word hd t (by omega) (by omega)

theorem flag_word :
    (S.prog.env ⟨κ, t⟩).bytes (.sp .shared) 4 4 1024 =
      some ((List.range 4).map fun b => (some κ.val, .byte flagName (some (t.1.val, none)) b)) := by
  have head := h.flag_byte hd t (b := 0) (al := 4) (by decide) rfl rfl
  simp only [Nat.add_zero] at head
  simp only [Env.bytes, head, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_some]
  exact mapM_some fun _ hb => h.flag_byte hd t (List.mem_range.mp hb) (Nat.mod_one _) (Nat.mod_one _)

end
end Call

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Call.shared_elems
