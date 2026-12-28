import Kernels.FA4Backward.Main.SitesQ
import Kernels.FA4Backward.Main.SitesKV
import Kernels.FA4Backward.Bounded
import Kernels.FA4Backward.Embedding

/-! # All possible senders in main, including stalled instructions -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {i m : Nat} {r : Record} {a : Act}

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem issuer_other (h : Active D t) : ∀ a ∈ Issuer.program D t, Other D t a := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_append.mp ha with ha|ha
      · simp only [Issuer.start,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact .take
        · exact .gate
        exact .load
      exact .basic (Issuer.leg_basic h a ha)
    simp only [Issuer.close,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .stop
    · exact .gate
    · exact .basic .fence
    · exact .basic .fence
    · exact .basic .broadcast
    · exact .basic (.signal (by decide))
    · exact .basic (.poll (by decide))
    · exact .basic .fence
    exact .give
  obtain rfl := List.mem_singleton.mp ha
  exact .basic .exit

theorem index (h : Active D t) : Index D t (actions D t) (fun _ => True) := by
  rw [actions,← List.singleton_append,← List.append_assoc]
  refine Index.left ?_ (header_basic h)
  unfold role
  split
  · exact Reduce.index D t
  split
  · simp only [Compute.program,Compute.before,List.cons_append,List.nil_append]
    exact Index.cons (Index.cons (Index.cons
      (Index.left (Final.index D (t:=t) (by omega)) (Compute.iterations_basic (t:=t) (i:=0) (k:=work D t)))
      (.basic .broadcast)) (.basic .broadcast)) .gate
  split
  · exact Index.plain (issuer_other h)
  split
  · exact Index.basic (append_basic (Load.basic h) (one_basic .exit))
  split
  · exact Index.basic (append_basic (Relay.basic h) (one_basic .exit))
  exact Index.basic (one_basic .exit)

/-- One map for every observed instruction of the thread, even if
an unfinished meeting or a parameter load is its last instruction. -/
theorem classify (h : Active D t) (ok : H.Sound) :
    ∃ pos : Site → Nat, ∀ ⦃i : Nat⦄ ⦃r⦄, (H.runs t)[i]? = some r → H.Present t i →
      Quiet t r ∨ (∃ a m, Other D t a ∧ shape t a m r) ∨
        ∃ z a m, i = pos z ∧ Sends D t z a ∧ shape t a m r := by
  obtain ⟨n,sim⟩ := (paths D).run h
  obtain ⟨p,emb⟩ := (uniform D ok).embedding D h.launch sim
  obtain ⟨ord,atSite⟩ := index h
  refine ⟨fun z => p (ord z),?_⟩
  intro i r hr pe
  rcases emb.observed hr pe with q|⟨j,a,m,ha,rfl,sh⟩
  · exact .inl q
  rcases atSite _ _ ha with other|⟨z,_,e,s⟩
  · exact .inr (.inl ⟨a,m,other,sh.1⟩)
  exact .inr (.inr ⟨z,a,m,congrArg p e,s,sh.1⟩)

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.classify
