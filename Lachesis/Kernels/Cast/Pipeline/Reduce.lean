import Kernels.Cast.Pipeline.Defined

/-! # What a shuffle returns

A thread that has exited ran every line of its script. A shuffle by a constant distance returns what the lane it reads
offers at the same line. -/

namespace Lachesis.Pipeline
open Front Flow Exec Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}

namespace Story
variable (S : Story ℓ d runs) {t t' : Thread ℓ} {i i' p n n' : Nat} {a a' : Term} {r r' : StepOut Loc}

/-- **A thread that has exited ran its whole script.** -/
theorem complete (clean : ∀ r ∈ runs t, r.fails = false) (gone : Exited ((ℓ.prog d).env t) ((S.tape t).st (runs t).length)) {b : Act Term} (mem : (p,b) ∈ S.w t)
    (lt : p < d.body.length) : ∃ i r, S.Row t i p b r := by
  obtain ⟨j,-,r,row⟩ := S.ran mem ((S.tape t).live_of_quiet clean le_rfl) (lt.trans_le (List.getElem?_eq_none_iff.mp gone))
  exact ⟨j,r,row⟩

variable {S}

/-- **A shuffle returns the operand of the lane `n` above**, which has come to the same line. -/
theorem Row.shuffled (met : (ℓ.prog d).Met runs) (crew : meetings (S.w t) = meetings (S.w t')) (one : t.1 = t'.1)
    (above : t'.2.val = t.2.val + n) (fit : t.2.val % 32 + n < 32) (h : S.Row t i p (.shuffle n a) r) (h' : S.Row t' i' p (.shuffle n' a') r') :
    S.ρ t p = a'.eval (S.ρ t') % 2^32 := by
  obtain ⟨mt,rfl,o,ho,eq⟩ := h.record
  obtain ⟨mt',rfl,-⟩ := h'.record
  obtain ⟨-,-,word⟩ := S.meets (h.live.earlier (Nat.le_succ i)) h.row ⟨0,0,rfl⟩
  obtain ⟨-,-,word'⟩ := S.meets (h'.live.earlier (Nat.le_succ i')) h'.row ⟨0,0,rfl⟩
  rw [h.line] at word
  rw [h'.line,← crew,← one,show t'.2.val/32 = t.2.val/32 by omega,← word] at word'
  have at_ : ownAt runs t' i' 0 0 = some (.meet (((ℓ.prog d).env t).meet full ((S.tape t).st i).meets)
      ⟨((S.tape t').st i').pc,a'.eval (S.ρ t') % 2^32⟩ mt'.ins) := by rw [← word',ownAt,h'.row]; rfl
  have src : (shflSrc .down (t.2.val % 32) n 31).1 % 32 = t'.2.val % 32 := by simp [shflSrc]; split <;> omega
  have := (met t i 0 0 _ _ _ (by rw [ownAt,h.row]; rfl) ⟨_,Nat.mod_lt _ (by decide)⟩ _).mpr ⟨t',i',0,0,_,at_,Fin.ext src.symm⟩
  rw [eq,Option.some.inj (ho.symm.trans this)]

end Story
end Lachesis.Pipeline
