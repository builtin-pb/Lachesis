import Kernels.SpeculativeTree.FinePhaseNeed

/-! # Input locations of the prologue and the copy into shared planes -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front
open Fine (Input Needed)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {m y i j s : Nat} {r : Record} {a : Access Location Empty .thread}
  {x : Batch} {early : Prop}

theorem copyInput (ok : Reads (S:=S) x t (allow (S:=S) x t))
    (h : (i,r) ∈ copyPair x t s j) (hu : t.2.2.val < x.chunks)
    (hs : s < 3) (lt : i = j → early)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) :
    Input x t y m (allow (S:=S) x t) r a early := by
  simp only [copyPair,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨_,rfl⟩
  · have ok := (ok.copy hu s hs _).mpr rfl
    have src := Fine.Answer.plane (S:=S) (t:=t) (y:=y) (m:=m) hu hs
    interval_cases s <;> exact Input.single ha (lt rfl) ok src
  exact (need.write ha).elim

theorem setupInput (H : History S programs n calls) (ht : t.1.val%3 = 2)
    (h : (i,r) ∈ setup (calls (t.1.val/3)) t)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) :
    let x := calls (t.1.val/3)
    Input x t y m (allow (S:=S) x t) r a (i < first x t) := by
  intro x
  have ok := coarseOK H ht
  have low : 30 ≤ first x t := by unfold first; split <;> decide
  change (i,r) ∈ setup x t at h
  rcases List.mem_append.mp h with opened|h
  · rcases List.mem_append.mp opened with entry|datum
    · rcases List.mem_append.mp entry with s|args
      · split at s
        · cases s
        cases List.mem_singleton.mp s
        simp [startWait] at ha
      exact Input.args args ha H ht (by decide) (by
        intro w hw eq; unfold History.entryStep at eq; split at eq <;> omega) ok.params
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at datum
    rcases datum with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp at ha
    · exact Input.single ha (by omega) ((ok.head _).mpr rfl) (by
        simpa [source,Nat.add_mod,Nat.mul_mod,Tensor.width] using
          (Fine.Answer.metadata (S:=S) (t:=t) (x:=x) (y:=y) (m:=m) (i:=0) (by decide)))
    · exact Input.single ha (by omega) ((ok.count _).mpr rfl) (by
        simpa [source,Nat.add_mod,Nat.mul_mod,Tensor.width] using
          (Fine.Answer.metadata (S:=S) (t:=t) (x:=x) (y:=y) (m:=m) (i:=1) (by decide)))
    · exact Input.single ha (by omega) ((ok.tail _).mpr rfl) (by
        simpa [source,Nat.add_mod,Nat.mul_mod,Tensor.width] using
          (Fine.Answer.metadata (S:=S) (t:=t) (x:=x) (y:=y) (m:=m) (i:=2) (by decide)))
  split at h
  next hu =>
    have bound : first x t = 76 := ite_eq_left hu
    rcases List.mem_append.mp h with l|k
    · rcases List.mem_append.mp l with v|v <;> exact copyInput ok v hu (by decide) (by omega) ha need
    exact copyInput ok k hu (by decide) (by omega) ha need
  cases h

end Lachesis.SpeculativeTree.CoarseStage
