import Proofs.FA4.Coverage

/-!
# Reading the final O and LSE tensors

An element is the exact floating-point value of its coherence-last word,
including its sign, infinities and NaNs. `Proof.read_iff` connects these values
to the model's final bytes in both directions. The proof works even outside
the row budget, where finiteness need not hold.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (Ex Fmt f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- Decode a final word. Missing locations or missing words give a nonfinite
result. `Proof.final_words` rules out both on the logical tensors. -/
private noncomputable def observe {I : Ids} [I.One] (X : Exec I E) (f : Fmt) (p : Option (List I.Loc)) : Ex := by
  classical
  exact match p with
    | none => .nan false
    | some ls => if hw : ∃ w, Ends X ls w then f.ex false hw.choose else .nan false

/-- The final half in O at query row i, column e, head h and batch b. -/
noncomputable def O (ℓ : KLaunch) (d : KDecoded) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (i e h b : Nat) : Ex :=
  observe X f16 (oBytes ℓ d i e h b)

/-- The final single in LSE at query row i, head h and batch b. -/
noncomputable def LSE (ℓ : KLaunch) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (i h b : Nat) : Ex :=
  observe X f32 (bytesAt ℓ (lseAt ℓ i h b) 4)

private theorem observe_eq {I : Ids} [I.One] {G : Exec I E} (f : Fmt) {ls : List I.Loc} {w : Nat}
    (hw : ∀ v, Ends G ls v ↔ v = w) : observe G f (some ls) = f.ex false w := by
  classical
  have he : ∃ v, Ends G ls v := ⟨w,(hw w).mpr rfl⟩
  simp only [observe,dite_eq_left he,(hw _).mp he.choose_spec]

/-- A statement about the two indexed values is precisely a statement about
the two decoded final words. Their locations and words always exist. -/
theorem Proof.read_iff (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : Shape ℓ d) (hv : Values f16 ℓ d) (hx : CompleteExecution ℓ d X) (had : X.Admitted)
    {i e h b : Nat} (hi : i < seqQ ℓ) (he : e < 128) (hh : h < heads ℓ) (hb : b < batches ℓ)
    (P : Ex → Ex → Prop) :
    P (O ℓ d X i e h b) (LSE ℓ X i h b) ↔
      ∃ os ls, oBytes ℓ d i e h b = some os ∧ bytesAt ℓ (lseAt ℓ i h b) 4 = some ls ∧
        ∃ o < 2^16, ∃ l < 2^32, Ends X os o ∧ Ends X ls l ∧ P (f16.ex false o) (f32.ex false l) := by
  obtain ⟨os,ls,ho,hl,o,ow,l,lw,eo,el,_⟩ := Proof.final_words hd hc hs hv hx had hi he hh hb
  rw [O,LSE,ho,hl,observe_eq _ eo,observe_eq _ el]
  constructor
  · intro h
    exact ⟨os,ls,rfl,rfl,o,ow,l,lw,(eo o).mpr rfl,(el l).mpr rfl,h⟩
  · rintro ⟨_,_,hos,hls,o',_,l',_,eo',el',h⟩
    cases hos
    cases hls
    rwa [(eo o').mp eo',(el l').mp el'] at h

#print axioms Proof.read_iff

end Lachesis.FA4.Out
