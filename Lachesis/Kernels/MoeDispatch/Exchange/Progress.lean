import Kernels.MoeDispatch.Exchange.Stall
import Kernels.MoeDispatch.Launch.Stall

/-! # Applying fairness to a specific blocked spin -/

namespace Lachesis.Dispatch.Stall.Round
open Front Exec Exchange

variable {S : Launches} {C : Calls} {σ : Stall S C} {n : Nat} (ρ : σ.Round n)
    (F : Flags σ.H) {t : S.Thread} {b : σ.E} {w : σ.H.E} {s r i : Nat}

include ρ in
theorem spin (here : t.1.val / 8 = n) (idx : t.1.val = grid i r)
    (hs : s < 8) (hr : r < 8) (wait : σ.X.WaitsAt σ.D b) {q k v}
    (ev : σ.X.ev b = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity i s) 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (tag C.before i) true)) v⟩))
    (sent : F.sent i s r w) : False := by
  have waiting : σ.Waiting t b := ⟨wait,by simp [thOf,ev]⟩
  have absent : ∀ q k e, σ.H.X.ev e ≠ .own t q k .exit :=
    fun q k e h => σ.waiting waiting ⟨q,k,e,h⟩
  have bytes : σ.X.fp b = globalBytes r (offset C.capacity i s) 4 := by
    rw [fp_own ev]
    exact heapBytes.mapped (σ.H.buffers_at t.1 hr).memory
  exact unblocked ev (tag_lt _ _) bytes (F.pending hs hr idx absent sent) (ρ.blocked t here b waiting)

end Lachesis.Dispatch.Stall.Round
#print axioms Lachesis.Dispatch.Stall.Round.spin
