import Kernels.TopkMask.RadixGlobalPhase
import Kernels.TopkMask.Between

/-! # The bound needed for a possibly unfinished election

For the block containing the two candidates use its exact decomposition
of the scan. Only the first three intervals of the other blocks are
needed, through publication of their local histograms. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
  {κ : Fin S.launches.length} {c g i d a u : Nat} {A : Crew T κ c i}

theorem Ready.read_bin (ready : A.Ready d 6) (hu : u < 256) :
    ∃ e x, Nonempty ((A.body u).At d 5 466 e x) := by
  let t := A.thread u
  let data := A.cells d u
  have hit := (data.seed_get i ((T t).seq.atRow i).phase d (A.active hu)).1
  obtain ⟨R,h⟩ := ready u (by omega) 5 (by decide) hit (k := 0) (l := 0)
    (x := .acc ⟨stateWord t (Scan.offset t ((4*i+d)%3)),
      .read .weak .ret (data.exchange.source.1.own 0)⟩) rfl
  exact ⟨R,_,h⟩

private theorem join (A : Crew T κ (3*g+a%3) i) (ready : A.Ready d 3)
    (others : ∀ b < 3, ∃ B : Crew T κ (3*g+b%3) i, B.Ready d 3) :
    ∃ team : Team T κ g i, team a = A ∧ ∀ b < 3, (team b).Ready d 3 := by
  have all (b : Nat) : ∃ B : Crew T κ (3*g+b%3) i, B.Ready d 3 := by
    have h := others (b%3) (by omega)
    rwa [show b%3%3 = b%3 by omega] at h
  choose crew ok using all
  let team : Team T κ g i := fun b =>
    if h : a = b then h ▸ A else crew b
  have eq : team a = A := by simp [team]
  refine ⟨team,eq,?_⟩
  intro b _
  by_cases h : a = b
  · subst b
    rw [eq]
    exact ready
  · rw [show team b = crew b from dite_eq_right h]
    exact ok b

theorem bounds (A : Crew T κ c i) (exec : S.prog.Executes H.runs H.X) (clean : ¬H.X.Failed)
    (prior : ∀ j < κ.val, TopkMask.Ready H.X j) (ready : A.Ready d 22)
    (others : ∀ b < 3, ∃ B : Crew T κ (3*(c/3)+b%3) i, B.Ready d 3)
    (plans : ∀ u < 256, ∃ N D, Timeline T F κ (c/3) u ((4*i+d)%3) N D) :
    ∀ u < 256, A.sums d 0 u ≤ maxGlobal := by
  generalize hg : c/3 = k at others plans
  have pos : ∃ a < 3, c = 3*k+a%3 := ⟨c%3,by omega,by omega⟩
  obtain ⟨b,hb,rfl⟩ := pos
  obtain ⟨team,same,all⟩ := join A (ready.mono (by decide)) others
  intro v hv
  obtain ⟨_,_,plan⟩ := plans v hv
  rw [←same]
  exact Team.seed_le clean (fun a _ => (team a).between clean) all
    (by rw [same]; exact ready.mono (by decide)) hv (plan.ordered exec prior team hb)

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.bounds
