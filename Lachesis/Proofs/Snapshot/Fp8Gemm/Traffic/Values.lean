import Proofs.Snapshot.Fp8Gemm.Traffic.Observed

namespace Lachesis.Gemm.Traffic

open Flow

theorem value {L : Type} {e : Env Nat L} {s : State} {ρ : Valuation} {d : Slice.Table}
    {as : List (Src Nat)}
    (vs : as.mapM (s.val e) = some ((as.map d.src).map (Term.eval ρ))) :
    ∀ x ∈ as, s.val e x = some ((d.src x).eval ρ) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.mapM_cons,List.map_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.cons.injEq] at vs
    obtain ⟨_,ha,_,hm,rfl,rfl⟩ := vs
    intro x m
    rcases List.mem_cons.mp m with rfl | mt
    · exact ha
    exact ih hm _ mt

end Lachesis.Gemm.Traffic
