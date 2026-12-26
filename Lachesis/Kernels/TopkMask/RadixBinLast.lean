import Kernels.TopkMask.RadixBinConflict
import Kernels.TopkMask.RangeGlobal

/-! # The final reset wins for every bin byte -/

namespace Lachesis.TopkMask.Radix.Timeline
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u s N : Nat}
  {D : Schedule H.X} {e : H.E} {t : S.Thread}
  (P : Timeline T F κ g u s N D)
include P

theorem writer (ht : t.1 = κ) (h : H.Word e t 0 (3104*g+(4*u+1024*s))) :
    ∃ n, BinRole T F κ g u s N e n := by
  have hu := P.lane
  have hs := P.slot
  obtain ⟨group,_,j,k,op,he⟩ :=
    History.state_event (p := 3104*g+(4*u+1024*s)) h.thread (.inr h.writes) h.footprint
  rw [show (3104*g+(4*u+1024*s))%3104 = 4*u+1024*s by omega] at he
  exact P.classify ht (by omega) he

theorem last (reset : H.Cleared κ g T F s u t e) :
    H.Word e t 0 (3104*g+(4*u+1024*s)) ∧ H.X.wv e = .num 0 ∧
    ∀ v : S.Thread, ∀ f, v.1 = κ → H.Word f v 0 (3104*g+(4*u+1024*s)) → f = e ∨ H.X.co f e := by
  obtain ⟨w,z⟩ := reset.word
  refine ⟨w,z,?_⟩
  intro v f hv hf
  obtain ⟨n,a⟩ := P.writer hv hf
  have rank := a.rank P
  by_cases ne : f = e
  · exact .inl ne
  have lt : n < 12*N+1 := by
    obtain ⟨_,_,period,_⟩ := rank
    rcases period.limit.eq_or_lt with eq|lt
    · cases a with
      | reset q => exact (ne (P.unique q reset)).elim
      | _ => omega
    · exact lt
  have common : H.X.Overlap f e := by
    refine ⟨(none,.heap 0 (3104*g+(4*u+1024*s))),?_,?_⟩
    · rw [In,hf.footprint]; exact List.mem_cons_self
    · rw [In,w.footprint]; exact List.mem_cons_self
  exact .inr (H.ok.co_of_cause hf.writes w.writes common ne
    (rank.before (P.reset_rank reset) H.ok lt))

end Lachesis.TopkMask.Radix.Timeline
#print axioms Lachesis.TopkMask.Radix.Timeline.last
