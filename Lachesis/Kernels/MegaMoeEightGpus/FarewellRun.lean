import Kernels.MegaMoeEightGpus.FarewellCloses
import Kernels.MegaMoeEightGpus.Told13

/-!
# What each launch shows of itself for the ranks' words: for a run

`Run.Lone`, `Run.Fenced` and `Run.Called` for every run whose kernels use memory as `Uses` says and find what `Begins` says. No clause for a call asks for the calls below it: what a kernel finds comes by an induction of its own (`Run.begins`), which takes `Closes` and no more. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {S : Launches} {C : Calls} {X : Run S C}

namespace Run
/-- An access of a rank's kernel in a call is one of that launch's world. -/
theorem at_call {j : Nat} {r : Fin 8} {x : X.E} (h : X.Act j r x) : ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at (k := ⟨S, κ⟩) h) ∧ j = (⟨S, κ⟩ : Job).j ∧ r = (X.at (k := ⟨S, κ⟩) h).me := by
  obtain ⟨κ, hκ⟩ := h.of.fin
  have hs := X.ksetup hκ r.isLt
  obtain ⟨h1, h2⟩ := job_kernel hκ r.isLt
  exact ⟨κ, hs, ⟨x, (mine_iff (h := hs)).2 (hκ ▸ h.of)⟩, h1.symm, Fin.ext h2.symm⟩

/-- A call's launch of a rank that has ended. -/
theorem over_call {j : Nat} {r : Fin 8} (hl : kernel j r < S.launches.length) (h : ∀ t : Threads S, t.1.val = kernel j r → ∃ e n k, X.H.ev e = .own t (t, n) k .exit) :
    ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Begun (X.at (k := ⟨S, κ⟩) h) ∧ Over (X.at (k := ⟨S, κ⟩) h) ∧ j = (⟨S, κ⟩ : Job).j ∧ r = (X.at (k := ⟨S, κ⟩) h).me := by
  have hs := X.ksetup (κ := ⟨_, hl⟩) rfl r.isLt
  obtain ⟨h1, h2⟩ := job_kernel (κ := ⟨_, hl⟩) rfl r.isLt
  have ov : Over (X.at (k := ⟨S, ⟨_, hl⟩⟩) hs) := fun t => h ⟨⟨_, hl⟩, t⟩ rfl
  obtain ⟨u, -⟩ := (X.at (k := ⟨S, ⟨_, hl⟩⟩) hs).thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨e, n, q, he⟩ := ov u
  exact ⟨_, hs, ⟨e, u, by simp [Exec.thOf, he]⟩, ov, h1.symm, Fin.ext h2.symm⟩

variable (U : X.Each Uses)
include U
/-- **What each launch shows of itself for the ranks' words**, in every run. -/
theorem lone (B : X.Each Begins) : X.Lone where
  sites {n x ω l} ho hw hl hin := by
    obtain ⟨q, o, rfl, hq, hsh⟩ : ∃ q o, l = (none, .heap q o) ∧ q < 8 ∧ ¬(At.token ≤ o ∧ o < At.sharedInner) := by
      cases ω <;> obtain ⟨b, hb, rfl⟩ := mem_word.1 hl <;> refine ⟨_, _, rfl, Fin.isLt _, ?_⟩ <;> rename_i d q <;> have := q.isLt <;> unfold At.token At.sharedInner <;> simp only [At.sum, At.back, At.signal] <;> omega
    obtain ⟨-, -, j, r, rfl | rfl⟩ := of_cases ho
    · exact absurd (writer_region r.isLt ho hw hin).2 hsh
    · obtain ⟨κ, hκ⟩ := ho.fin
      have hs := X.ksetup hκ r.isLt
      have hm := (mine_iff (h := hs)).2 (hκ ▸ ho)
      obtain ⟨h1, h2⟩ := job_kernel hκ r.isLt
      have b : Begun (X.at (k := ⟨S, κ⟩) hs) := ⟨x, hm⟩
      refine ⟨j, r, rfl, ?_⟩
      have := World.sites (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) (experts U) hm hw hl hin
      rwa [h1, show (X.at (k := ⟨S, κ⟩) hs).me = r from Fin.ext h2] at this
  announced h h' := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact announced_one (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) (experts U) h h'
  owed h h' := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.owed (W := X.at (k := ⟨S, κ⟩) hs) h h'
  did h h' := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.did (W := X.at (k := ⟨S, κ⟩) hs) h h'
  left h h' := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.left (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) h h'
  ended hl h := by
    obtain ⟨κ, hs, b, ov, rfl, rfl⟩ := over_call hl h
    exact World.ended (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) ov
  cleared h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.cleared (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) h
  opened h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.lone_opened (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) h
  finished h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.finished (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) h
  polled h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.lone_polled (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) (experts U) h
  begun h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call (h.elim (·.1) (·.1))
    exact World.lone_begun (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) h
  surely h := by
    obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
    exact World.surely (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) (experts U) h

/-- **Each announcement is fenced from its rank's writer.** -/
theorem all_fenced (B : X.Each Begins) : X.Fenced := fun h => by
  obtain ⟨κ, hs, b, rfl, rfl⟩ := at_call h.1
  exact World.lone_fenced (W := X.at (k := ⟨S, κ⟩) hs) U (B κ hs b) (experts U) h

end Run
end Lachesis.MegaMoeEightGpus
