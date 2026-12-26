import Front.Prog

/-!
# Several launches in one program

One launch is a program with `HostProgram` at its default, by type (`Prog Th Cta Clu L R`), as every `KLaunch.prog` is.
Then the model says of it what it says of a launch alone (`one_launch`): no launch waits for or holds back another, a
byte has one address, and `.gpu` and `.sys` hold every thread. The programs of several launches are decided by the
checker, on each side of each rule (`litmus/launches/`).

A claim speaks of launches that a host can make, of the texts it names (`claim_*`): no contract makes one of a launch of
no CTA, of no launch, or of another kernel. -/

namespace Lachesis.Tests.Launches

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **One launch, alone**: no event waits for a launch, nothing is kept back by one, each byte is named at one address,
and a strong operation at `.gpu` or `.sys` includes every event. -/
theorem one_launch (one : I.host = {}) :
    (∀ u w, ¬G.AfterGrid u w ∧ ¬G.Starts u w) ∧ G.GridsEnded ∧ (∀ D R e, ¬G.KeptBack D R e) ∧ (∀ a b, G.address a = G.address b) ∧
      ∀ a b, G.scope? a = some .gpu ∨ G.scope? a = some .sys → G.ScopeIncludes a b := by
  have addr : ∀ a, G.address a = none := fun a => by unfold Exec.address; split <;> simp [one, HostProgram.address]
  have wait : ∀ w t, ¬G.WaitsFor w t := by simp [Exec.WaitsFor, Exec.Prereq, Exec.InFlight, one]
  have grid : ∀ u w, ¬G.AfterGrid u w := fun _ _ ⟨_, _, h⟩ => wait _ _ h
  have flight : ∀ t t', ¬G.InFlight t t' := by simp [Exec.InFlight, one]
  refine ⟨fun _ _ => ⟨grid _ _, fun h => h.elim (grid _ _ ·.1) fun ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ => flight _ _ h⟩,
    ⟨fun _ _ h => (wait _ _ h).elim, fun _ _ _ _ _ h => (flight _ _ h).elim⟩, ?_, fun a b => by rw [addr, addr], ?_⟩
  · rintro D R e ⟨_, -, ⟨-, _, _, h, -⟩ | ⟨-, ⟨_, h, -⟩ | ⟨_, -, -, h, -⟩⟩⟩
    · exact wait _ _ h
    · simp [Exec.Prereq, Exec.InFlight, one] at h
    · exact h (by simp [Exec.launchOf, one])
  · rintro a b (h | h) <;> simp [Exec.ScopeIncludes, h, Exec.deviceOf, Exec.launchAt, one]

/-- No launch of no CTA meets a claim, whose program is safe having no thread. -/
theorem claim_grid (text : String) : ¬Front.KernelClaim text fun ℓ _ => ℓ.grid = (0, 0, 0) := by
  rintro ⟨d, -, -, ⟨ℓ, ha, hg⟩, -⟩
  have := ha.launchable.1
  simp [hg, PTX.vol] at this

/-- Which devices run which target (S:47975–47992, Table 70), each word as `.target` spells it: the A100, the H200, the
B200, the B300 and an `sm_110` device. Wrong readings separated: an "a" target read as an onion layer (`sm_100a` on a
B300), an "f" one as an "a" one (`sm_100f` on a B300) or as an onion layer (on `sm_110`), and `sm_101`, the old name of
`sm_110`, in the family of `sm_100`. -/
theorem targets :
    ["sm_90a", "sm_100a", "sm_100f", "sm_100", "compute_103a", "sm_101f", "debug"].map (fun w =>
      (Front.archOf w).elim [] fun t => [80, 90, 100, 103, 110].filter fun a => decide (t.Runs a)) =
      [[90], [100], [100, 103], [100, 103, 110], [103], [110], []] := by native_decide

/-- No claim speaks of a launch on a device that cannot run the text, here a B300 and a text for a B200. -/
theorem claim_target {text : String} (h : (Front.decodeKernelText text).toOption.map (·.target) = some (.a 100)) :
    ¬Front.KernelClaim text fun ℓ _ => ℓ.arch = Env.b300 := by
  rintro ⟨d, hd, -, ⟨ℓ, ha, hg⟩, -⟩
  rw [hd] at h
  have := ha.target
  rw [show d.target = .a 100 from Option.some.inj h, hg] at this
  exact absurd this (by decide)

/-- A module with a `.extern .shared` array, which it names. -/
def dynamic : String := ".version 8.6\n.target sm_103a\n.address_size 64\n.extern .shared .align 16 .b8 dyn[];\n" ++
  ".entry k() {\n  .reg .b32 %r; mov.b32 %r, dyn; st.shared.b32 [%r], 1; ret; }"

/-- **The kernel's launches by their dynamic shared memory and an allocation's place**: at the bytes a layout may give a
CTA, 2^18 less the KiB before the first, and not past them; and with an allocation below the windows, at a driver's
address, and where an A100's driver put a workspace, 77.6 MB past 2^40 (T1123), but not inside the CTA's shared window,
nor in the parameters', nor up to 2^64. -/
theorem admitted :
    (Front.decodeKernelText dynamic).toOption.any (fun d =>
      let shared := fun n => decide (∀ v ∈ (d.vars n).vars, v.space = .shared → v.base + v.size ≤ Front.slotSize)
      shared (2 ^ 18 - 2 ^ 10) && !shared (2 ^ 18 - 2 ^ 10 + 1)) = true ∧
    [2 ^ 32, 0x7fe93d200000, 0x10004a00000, 2 ^ 40 + 2 ^ 23, 2 ^ 42 + 2 ^ 20].map (fun b =>
      [Space.shared, .param, .local].all fun s => (Front.genericWindow 1 s).all fun (w, n) => b + 1024 ≤ w || w + n ≤ b) =
      [true, true, true, false, false] := by native_decide

/-- Nor does a program of no launch. -/
theorem claim_none (texts : List String) : ¬Front.LaunchesClaim texts fun S _ => S.launches = [] := by
  rintro ⟨_, -, -, ⟨S, ha, hS⟩, -⟩
  exact ha.1 hS

/-- Nor do launches of a kernel that is none of the claim's texts. -/
theorem claim_other (texts : List String) : ¬Front.LaunchesClaim texts fun S ds => ∃ g ∈ S.launches, g.d ∉ ds := by
  rintro ⟨_, -, -, ⟨S, ha, g, hg, hd⟩, -⟩
  exact hd (ha.2.1 g hg).1

#print axioms one_launch
#print axioms claim_grid
#print axioms targets
#print axioms claim_target
#print axioms admitted
#print axioms claim_none
#print axioms claim_other

end Lachesis.Tests.Launches
