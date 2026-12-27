import Kernels.AllReduce.Slot.Classify

/-! # Every slot instruction in the history completed without a fault -/

namespace Lachesis.AllReduce.History.Buffers
open Front

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {i k : Nat} {e : H.E}

private theorem Only.no_fail {B : Buffers A} {rc : Record}
    (h : B.Only t i rc) (fail : rc.Has k .fail) : False := by
  obtain ⟨d,hit⟩ := fail
  cases h.2 hit <;> contradiction

include B in
theorem no_push_failure (hp : t.1.val%16 < 8) {q}
    (ev : H.X.ev e = .own t q k .fail) : False := by
  obtain ⟨i,_,rfl,_⟩ := H.own ev
  obtain ⟨mem,fail⟩ := (A.path t).observed (A.aligned t) ev (B.plan t hp).walk
  by_cases active : (i,(A.path t).recd i) ∈ (B.plan t hp).payload
  · exact (B.only_push hp ⟨e,k,_,ev⟩ active).no_fail fail
  obtain ⟨s,hs,hx⟩ := fail.mem
  exact (((B.plan t hp).outside mem active).2 _ hs _ hx).1 rfl

theorem no_norm_poll_failure (hn : 8 ≤ t.1.val%16)
    (ev : H.X.ev e = .own t (t,i) k .fail)
    (mem : (i,(A.path t).recd i) ∈ (B.norm t hn).out) : False :=
  (B.only_norm hn ⟨e,k,_,ev⟩ mem).no_fail ((A.path t).own (A.aligned t) ev)

end Lachesis.AllReduce.History.Buffers
