import Kernels.MegaMoeEightGpus.OwnLastT

/-! # What the last copies' lines record -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- What a wait for the round's row records. -/
theorem last_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6060) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb k t.1 (lastMb (wp t) (trnL W t i % 2)), .read (.strong .relaxed .cta) (.test (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 (lastMb (wp t) (trnL W t i % 2)), .read (.strong .acquire .cta) (.wait (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨x, a, q, body, p0, pos, hint, hl, h⟩ := last_waitL
  have hw := W.tail_warp hi.le hp (by omega)
  obtain ⟨s1, s2⟩ := slot_out hi.le hp (by omega)
  have ok := lastMb_ok (W.wp_lt t) hw (s := trnL W t i % 2) (Nat.mod_lt _ (by decide))
  have v1 := val hi hp hpc (by omega) _ _ h.1 (fun h => by simp only [h _ (.head _)])
  have v2 := val hi hp hpc (by omega) _ _ h.2 (fun h => h _ (.head _))
  obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_wait (by rw [show (W.st t i).pc = 6060 from hpc]; exact hl) hv
  rw [v1, s1] at h1; cases h1
  rw [mb_own W.set t ok.1 ok.2.1] at h2; cases h2
  rw [v2, s2] at h3
  have h3 := Option.some.inj h3
  have e : Phase.parity.odd vq = ((trnL W t i / 2 + 1) % 2 == 0) := by
    rw [← h3]; change (trnL W t i / 2 % 2 % 2 == 1) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  exact ⟨u0, u1, by rw [h4, e]⟩

/-- What an arrival at the barrier records. -/
theorem last_arr {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5893 ∨ W.pc t i = 6048) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨mb k t.1 (lastMb (wp t) (bringL W t i % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 7168) (some .ret) u⟩]], []⟩ := by
  have hw := W.tail_warp hi.le hp (by omega)
  have ok := lastMb_ok (W.wp_lt t) hw (s := bringL W t i % 2) (Nat.mod_lt _ (by decide))
  obtain ⟨x, a, n', tx, hl, v1, v2, v3⟩ : ∃ x a n tx, line (W.pc t i) = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x a n tx) ∧ (W.st t i).val (env k t) a = some (sa (rk t) (lastMb (wp t) (bringL W t i % 2))) ∧ (W.st t i).val (env k t) n = some 1 ∧ (W.st t i).val (env k t) tx = some 7168 := by
    rcases hpc with h | h
    · obtain ⟨x, a, n', tx, hl, h1, h2, h3⟩ := last_arrL.1
      refine ⟨x, a, n', tx, (congrArg line h).trans hl, ?_, val hi hp h (by omega) _ _ h2 (fun _ => rfl), val hi hp h (by omega) _ _ h3 (fun _ => rfl)⟩
      rw [← slot_in hi.le hp (by omega)]
      exact val hi hp h (by omega) _ _ h1 (fun h => by simp only [h _ (.head _)])
    · obtain ⟨x, a, n', tx, hl, h1, h2, h3⟩ := last_arrL.2
      refine ⟨x, a, n', tx, (congrArg line h).trans hl, ?_, val hi hp h (by omega) _ _ h2 (fun _ => rfl), val hi hp h (by omega) _ _ h3 (fun _ => rfl)⟩
      rw [← show flip1 (W.ρ t i 165392) = _ from slot_next hi.le hp (by omega)]
      exact val hi hp h (by omega) _ _ h1 (fun h => by simp only [h _ (.head _)])
  obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_arrive hl hv
  rw [v1] at h1; cases h1
  rw [mb_own W.set t ok.1 ok.2.1] at h2; cases h2
  rw [v2] at h3; cases h3
  rw [v3] at h5; cases h5
  have hc : c.1 = 1 := by
    have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
    rw [this] at h4; cases h4; rfl
  refine ⟨u, ?_⟩
  rw [h6, hc, show (7168 % 2 ^ 32 : Nat) = 7168 from rfl]; rfl

end World
end Lachesis.MegaMoeEightGpus
