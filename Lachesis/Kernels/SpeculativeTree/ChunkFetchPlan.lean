import Kernels.SpeculativeTree.ChunkSlotUse

/-! # Which phase supplies each ordinary shared load

Two fallback branches leave an intervening barrier between publication
and readback. No intervening store writes the fallback word. -/
namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing limit)
variable {S : Launches} {t : S.Thread} {x : Batch} {i s v y b : Nat} {fp : List Location}
  {d : Cell}

structure Fresh (x : Batch) (b y s p : Nat) (d : Cell) (v : Nat) : Prop where
  put : Put x b y s d v
  earlier : s < p
  plain : d ≠ .word 2048
  delay : p = s+1 ∨ d = .word 2052 ∧ (p = 3 ∨ p = 12)
  last : ∀ {q z}, Put x b y q d z → q < p → q ≤ s

theorem Fresh.next (h : Put x b y s d v) (plain : d ≠ .word 2048 := by intro e; cases e) :
    Fresh x b y s (s+1) d v :=
  ⟨h,Nat.lt_succ_self _,plain,.inl rfl,by intro q z p lt; exact Nat.le_of_lt_succ lt⟩

private theorem no_later {q z} (phase : q = 2 ∨ q = 11) (h : Put x b y q d z)
    (eq : d = .word 2052) : False := by
  cases h <;> simp_all [Cell.word.injEq]; omega

theorem Fetch.plan (h : Fetch x t y i fp v) (ht : t.2.2.val < 1024) :
    ∃ s d, fp = Cell.fp t d ∧ Fresh x t.2.1.val y s i d v := by
  cases h with
  | copy _ hs hc => exact ⟨_,_,rfl,.next (.copy hs hc)⟩
  | selected => exact ⟨_,_,rfl,.next .selected⟩
  | scaled => exact ⟨_,_,rfl,.next .scaled⟩
  | @aggregate c hc =>
    have eq : limit x t.2.1.val = c := by rw [limit,hc]; rfl
    exact ⟨1,.scalar 1,rfl,by rw [←eq]; exact .next .aggregate⟩
  | @previous c hc =>
    have eq : limit x t.2.1.val = c := by rw [limit,hc]; rfl
    exact ⟨1,.word 2052,rfl,by rw [←eq]; exact .next .previous⟩
  | sum hc _ _ hi =>
    exact ⟨_,_,rfl,.next (.sum hc hi) (by intro e; have := Cell.word.inj e; omega)⟩
  | total hc => exact ⟨_,_,rfl,.next (.total hc)⟩
  | warp hc hu =>
    exact ⟨_,_,rfl,.next (.warp hc hu) (by intro e; have := Cell.word.inj e; omega)⟩
  | carry hc =>
    have hw : t.2.2.val/32 < 32 := by omega
    exact ⟨_,_,rfl,.next (.carry hc hw) (by intro e; have := Cell.word.inj e; omega)⟩
  | flag hc _ =>
    exact ⟨_,_,rfl,.next (.flag hc (show t.2.2.val-1 < 1024 by omega))⟩
  | latest hc miss _ _ hi =>
    exact ⟨_,_,rfl,.next (.latest hc miss hi) (by intro e; have := Cell.word.inj e; omega)⟩
  | noCross hc =>
    refine ⟨1,.word 2052,rfl,?_,by decide,(by intro he; cases he),.inr ⟨rfl,by decide⟩,?_⟩
    · have eq : fallback x t.2.1.val = CoarseStage.best x t.2.1.val (limit x t.2.1.val) := by
        simp [fallback,through,limit,hc]
      rw [eq]
      exact .previous
    intro q z put lt
    by_contra! hi
    exact no_later (by omega) put rfl
  | maximum hc miss =>
    refine ⟨10,.word 2052,rfl,?_,by decide,(by intro he; cases he),.inr ⟨rfl,by decide⟩,?_⟩
    · simp only [fallback,through,hc]
      exact .maximum hc miss
    intro q z put lt
    by_contra! hi
    exact no_later (by omega) put rfl

end Lachesis.SpeculativeTree.Fine
