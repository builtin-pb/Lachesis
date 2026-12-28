import Kernels.FA4Backward.Main.ComputeValueReuse
import Kernels.FA4Backward.Main.LoadReadReturns

/-! # The dS handoff in the issuing lane

The +352 wait precedes the tensor fence. Both dQ passes are
reported to W14 through the +336 multicast before reuse. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Script Issuer Pulse Chunks Main.Bundle

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i m q n : Nat}

theorem after96 (ht : Selected D t) (hi : i < work D t) (_hq : q < 2) (_hn : n < 8) :
    ∃ k, at96 D t (i+1) < k ∧ at352 D t (i+1) < k ∧
      k < site D t (dqAt D t i q n) ∧
      (actions D t)[k]? = some Issuer.after := by
  obtain ⟨k,hit,lt,up,_⟩ := ht.before_query hi
  have ne : k ≠ at352 D t (i+1) := by
    intro eq
    rw [eq,(seen352 (D:=D) (t:=t) ⟨ht.role,ht.even⟩ (i:=i+1) hi (by omega)).hit] at hit
    have same := congrFun (Act.localStep.inj (Option.some.inj hit))
      (show Record from ⟨[[.fence .tcAfter]],[]⟩)
    obtain ⟨_,e⟩ := Eq.mpr same rfl
    exact (show 1 ≠ (2:Nat) by decide) (congrArg (fun r : Record => r.own.length) e)
  refine ⟨k,lt,?_,up.trans_le ?_,hit⟩
  · unfold at96 at lt
    unfold at352 at ne ⊢
    omega
  unfold site dqAt
  omega


private theorem position336 (ht : Selected D t) (hi : i+1 < work D t) :
    sendAt D t 336 i 0 = site D t (53+98*i+84) := by
  have len := (turn_sites ht.elect i).1
  have tail : (a1398 D t i).length = 13 := by
    simp only [a1398,a1404,kv,eight,report,picked,gate,ht.elect,↓reduceIte]
    rfl
  rw [turn,List.length_append,tail] at len
  change (Load.mmaBook D t).baseAt (i+1) + Pulse.send D t 336 i 0 = _
  rw [page_site ht.elect (by omega),Pulse.send,ite_eq_left hi]
  unfold site
  omega

theorem before336 (ht : Selected D t) (hi : i+1 < work D t) (hmi : m ≤ i)
    (hq : q < 2) (hn : n < 8) :
    site D t (dqAt D t m q n) < sendAt D t 336 i 0 := by
  rw [position336 ht hi]
  unfold site dqAt
  split <;> omega


theorem commit336 (ht : Selected D t) (hi : i+1 < work D t) :
    (actions D t)[sendAt D t 336 i 0]? = some (.commitBoth t 336) := by
  change (actions D t)[(Load.mmaBook D t).baseAt (i+1) + Pulse.send D t 336 i 0]? = _
  apply (Load.mma_exact D ht.role ht.even).get (i:=i+1)
    (by change i+1 < work D t-1+2; omega)
  simp only [Load.mmaBook,Load.Book.sandwich,ite_eq_left (show i < work D t-1 by omega),turn]
  apply Load.Feed.prior_get
  rw [a1208,← List.append_assoc]
  have last {l : List Act} {j : Nat} (eq : j = l.length+1) :
      (l ++ report D t 1280 336)[j]? = some (.commitBoth t 336) := by
    rw [eq]
    apply Load.Feed.follow_get
    simp only [report,picked,gate,ht.elect,↓reduceIte]
    rfl
  apply last
  have tail : (report D t 1280 336).length = 2 := by simp [report,picked,gate,ht.elect]
  simp only [Pulse.send,ite_eq_left hi,a1208,List.length_append,tail]
  omega


end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.after96
#print axioms Lachesis.Backward.Main.Exchange.commit336
#print axioms Lachesis.Backward.Main.Exchange.before336
