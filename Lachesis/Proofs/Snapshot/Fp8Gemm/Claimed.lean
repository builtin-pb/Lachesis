import Proofs.Snapshot.Fp8Gemm.Ends.Inside
import Proofs.Snapshot.Fp8Gemm.Valid.Valid
import Proofs.Snapshot.Fp8Gemm.Moves.Conclusion

/-! # The claim -/
namespace Lachesis.Gemm
open Front

/-- The six obligations of a launch. -/
theorem sound {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) : Sound ℓ where
  settled hr _ _ hx ad := settled h hr hx ad
  windows hr _ _ hx ad := Accum.windows h hr hx ad
  valid hr _ _ hx ad := Valid.valid h hr hx ad
  ends hr done _ _ hx ad := ⟨Ends.inside h hr done hx ad,no_leak h hr hx ad done (Valid.owed_at h hr hx ad)⟩
  defined := Defined.defined h
  moves := Moves.moves h

/-- **The kernel decodes, and every launch its host code makes is safe and realizable.** -/
theorem claimed : KernelClaim text Contract := claim sound

end Lachesis.Gemm
