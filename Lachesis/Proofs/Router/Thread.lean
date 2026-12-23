import Proofs.Router.Histogram
import Proofs.Router.Pair
import Proofs.Router.Experts
import Proofs.Router.Saved
import Proofs.Router.Normalization

/-!
# A complete router lane

Follow the decoded entry from PC zero. A lane reaches the end of
the tape, having cleared its portion of the optional histogram, offered
its score twice and published its two words.
Warp zero additionally makes the shortlist, selects and saves eight
expert indices, normalizes their weights and writes the output columns.
All values and offers below refer to the same tape.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {flag : Nat}

structure Scored (y : Challenge ℓ d) (v s : Nat) : Prop where
  input : ∃ x b, HostRead y .logits (4*(256*y.t.1.val + y.t.2.val)) 4 x ∧
    Correction ℓ (HostRead y .bias) y.t.2 b ∧ Score x b v s
  sigmoid : Stored y.rs y.rs.length (sharedWord y.t.1 y.t.2) v
  biased : Stored y.rs y.rs.length (sharedWord y.t.1 (256+y.t.2.val)) s
  fits : v < 2^32 ∧ s < 2^32
  pair : PairSent y s
  sum : GroupWritten y

def ExpertsSent (y : Challenge ℓ d) (g₀ g₁ g₂ g₃ : Nat) : Prop :=
  ∃ a b c e, CandidateScore y g₀ a ∧ CandidateScore y g₁ b ∧
    CandidateScore y g₂ c ∧ CandidateScore y g₃ e ∧
    LaneRounds y.env.lane (Key.reset (Key.index (expertId y g₃)))
      (Key.order4 (Key.encode a (expertId y g₀)) (Key.encode b (expertId y g₁))
        (Key.encode c (expertId y g₂)) (Key.encode e (expertId y g₃))) (expertSteps y.u)

structure Routed (y : Challenge ℓ d) : Prop where
  groups : ∃ s, GroupRead y s ∧ GroupsSent y s
  experts : ExpertsSent y (selected y.u 7) (selected y.u 9) (selected y.u 11) (selected y.u 13)
  saved : SavedIds y 0 (Key.indices (expertSteps y.u))
  output : ∃ id v w, id ≤ 287 ∧ w < 2^16 ∧
    (if y.t.2.val%32 < 8 then
      Stored y.rs y.rs.length (localWord y.t (y.t.2.val%32)) id ∧ SharedRead y id v
     else id = 0 ∧ v = 0) ∧
    Normalization ℓ y.u y.env.lane v w ∧ OutputsWritten y id w

private theorem route (h : Point y 176 7 6 12 (routeRegs y flag)) (hw : y.t.2.val/32 = 0) :
    y.Finished ∧ Routed y := by
  obtain ⟨hg,h₀,h₁,h₂,h₃,h⟩ := shortlist h hw
  obtain ⟨x₀,x₁,x₂,x₃,a,b,c,e,hx₀,hx₁,hx₂,hx₃,hs,ha,hb,hc,he,hz,h⟩ :=
    network h h₀ h₁ h₂ h₃
  obtain ⟨ho,hsaved,h⟩ := experts h hw ha hb hc he hz
  obtain ⟨id,v,hi,hr,h⟩ := saved_reads h
  obtain ⟨w,hn,hfit,h⟩ := normalize h hw
  obtain ⟨done,hout⟩ := outputs_written h hw
  exact ⟨done,hg,⟨x₀,x₁,x₂,x₃,hx₀,hx₁,hx₂,hx₃,by rwa [hs]⟩,hsaved,id,v,w,hi,hfit,hr,hn,hout⟩

theorem thread (hc : Contract ℓ d) (y : Challenge ℓ d) :
    y.Finished ∧ Count.Cleared y ∧ (∃ v s, Scored y v s) ∧ (y.t.2.val/32 = 0 → Routed y) := by
  obtain ⟨b,hb,h⟩ := correction_exact y
  obtain ⟨hz,h⟩ := histogram hc h
  obtain ⟨x,v,s,hx,hs,hv,hs',hsv,hss,h⟩ := scores_exact h
  obtain ⟨hp,hg,h⟩ := pair_results h
  have hsc : Scored y v s := ⟨⟨x,b,hx,hb,hs⟩,hsv,hss,⟨hv,hs'⟩,hp,hg⟩
  split at h
  next hw =>
    obtain ⟨done,out⟩ := route h hw
    exact ⟨done,hz,⟨v,s,hsc⟩,fun _ => out⟩
  next hw => exact ⟨h,hz,⟨v,s,hsc⟩,fun he => (hw he).elim⟩

#print axioms thread

end Lachesis.Router
