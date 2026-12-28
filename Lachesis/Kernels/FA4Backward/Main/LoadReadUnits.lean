import Kernels.FA4Backward.Main.LoadReadTag

/-! # Product groups and non-loader notifications -/

namespace Lachesis.Backward.Main.Off
open Front Setup Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread} {ps : List Nat}
    {pc p q a b d o i loop : Nat}

theorem waitAt (sep : p ∉ ps) : Off ps t (Issuer.waitAt t p q) :=
  .poll sep

theorem reports (sep : p ∉ ps) : ∀ y ∈ Issuer.report D t pc p, Off ps t y :=
  chosen (one (.report sep))

theorem eight (xs : Nat → Product t) :
    ∀ x ∈ Chunks.eight D t pc xs, Off ps t x := by
  unfold Chunks.eight
  refine chosen ?_
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact .mma

theorem score : ∀ y ∈ Chunks.score D t pc a b d, Off ps t y := by
  unfold Chunks.score
  exact eight _

theorem kv : ∀ y ∈ Chunks.kv D t pc a o i, Off ps t y := by
  unfold Chunks.kv
  exact eight _

theorem dq : ∀ y ∈ Chunks.dq D t loop q, Off ps t y := by
  intro x hx
  unfold Chunks.dq at hx
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
  suffices ∀ y ∈ dqIssue D t loop q j, Off ps t y from this x hit
  unfold dqIssue
  exact chosen (one .mma)

private theorem triple {g : List Act} {u v w x y z : Nat}
    (rest : ∀ a ∈ g, Off ps t a) :
    ∀ a ∈ Act.broadcast u x :: .broadcast v y :: .broadcast w z :: g, Off ps t a :=
  cons .broadcast (cons .broadcast (cons .broadcast rest))

theorem score0 : ∀ x ∈ a887 D t, Off ps t x := triple score
theorem score1 : ∀ x ∈ a960 D t, Off ps t x := triple score
theorem value : ∀ x ∈ a1026 D t, Off ps t x := triple kv
theorem key : ∀ x ∈ aK D t p i, Off ps t x := triple kv

end Lachesis.Backward.Main.Off
#print axioms Lachesis.Backward.Main.Off.key
