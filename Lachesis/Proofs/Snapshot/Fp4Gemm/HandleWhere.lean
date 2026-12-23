import Proofs.Snapshot.Fp4Gemm.HandlePast
import Proofs.Snapshot.Fp4Gemm.HandleSeats
import Proofs.Snapshot.Fp4Gemm.HandleCalls
import Proofs.Snapshot.Fp4Gemm.HandleByte

/-! # The word and the hand-over byte are the allocation's

A record of the view that writes the word of a CTA, or touches a pair's hand-over byte, is the one allocation of a thread of
warp 0: before its gate a thread makes its tape's calls, past it its worlds' instructions, and past the record it stops at
nothing but stores of the staging area. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

theorem site643 : program.body[643]? = some (none,.alloc (.disp 343 32 0) (.reg 592)) := by by_computation

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {t s : Thread ℓ} {k m g : Nat} {c : Slot} {r : StepOut Loc}

theorem gate_early (s : Thread ℓ) (ne : kind s ≠ 5) : gate s < loads s := by
  unfold gate loads Role.gate
  rw [ite_eq_right (show (role s true).w ≠ 5 from ne)]
  refine .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩⟩⟩
  change (if kind s = 4 then 378 else 644) < (if kind s = 4 then 379 else 645)
  split <;> decide

/-- Up to its gate, and for a loader to its end, a thread's records are known as far as they are live. -/
theorem told_early (R : Reach v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
    (hg : (tape s (wins s))[g]? = some c) (spot : c.spot = gate s) (le : k ≤ live s) (near : kind s = 5 ∨ k ≤ g) : Told v wins s k := by
  intro m lt a ha
  refine R.early n h won steps fetch s m a (by omega) ?_ ha
  by_cases five : kind s = 5
  · exact .inr five
  refine .inl (Spot.trans ?_ (gate_early s five))
  rw [← spot]
  exact (sorted_index (tape_sorted s (wins s)) ha hg).1.mpr (by have := near.resolve_left five; omega)

/-- Record `k` of `s` is its allocation, as its tape says. -/
structure Allots (v : View ℓ runs G) (wins : Thread ℓ → Bool) (s : Thread ℓ) (k : Nat) (r : StepOut Loc) : Prop where
  slot : ∃ c, (tape s (wins s))[k]? = some c ∧ c.spot = ⟨0,0,0,0,643⟩
  warp : kind s = 0
  told : Told v wins s k
  clean : ((v.run s).st k).fault = false
  took : Took ((ℓ.prog program).env s) ((v.run s).st k) (.alloc (.imm (place (rank s) hand)) (.imm 512)) r ((v.run s).st (k+1))

/-- **What writes a word or touches a hand-over byte is an allocation.** -/
theorem allots (R : Reach v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
    (le : k ≤ live s) (row : (runs s)[k]? = some r) {l : Loc} {w : Bool} (hit : Touch r l w)
    (what : (∃ u j, j < 4 ∧ l = word' u j ∧ w = true) ∨ ∃ u, l = .hand u) : Allots v wins s k r := by
  obtain ⟨g,c,hg,spot,_⟩ := gate_at h s (wins s)
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> contradiction
  obtain ⟨q,i,site,_,run⟩ := hit.issued ((v.run s).step row)
  by_cases near : kind s = 5 ∨ k ≤ g
  · have T := told_early R n h won steps fetch hg spot le near
    obtain ⟨c',hc',some',pc,clean,took⟩ := T.slot n h row ne
    have low := slot_low (List.mem_of_getElem? hc') some' (near.imp_right fun le up => by
      rw [← spot] at up
      have := (sorted_index (tape_sorted s (wins s)) hg hc').1.mp up
      omega)
    by_cases al : c'.spot = ⟨0,0,0,0,643⟩ ∧ kind s = 0
    · rw [al.1] at took
      exact ⟨⟨c',hc',al.1⟩,al.2,T,clean,took⟩
    exfalso
    have low : c'.spot.pc < 378 ∨ c'.spot.pc = 883 ∨ c'.spot.pc = 378 ∨ c'.spot.pc = 644 := by
      rcases low with a | a | a | a
      · exact .inl a
      · exact .inr (.inl a)
      · rw [a]; unfold gate Role.gate; dsimp only; split_ifs <;> simp
      · exact (al a).elim
    rcases what with ⟨u,j,hj,rfl,rfl⟩ | ⟨u,rfl⟩
    · unfold callAt at took
      by_cases last : c'.spot.pc = 883
      · rw [last] at took
        exact h.mutes rfl took hit
      · exact h.call_aside ⟨c',List.mem_of_getElem? hc',some',rfl⟩ (by omega) hj took hit
    · have := byte_line site hit run
      omega
  · push Not at near
    exfalso
    obtain ⟨q',i',site',act⟩ := h.beyond (v.run s) (v.start s) hg spot
      (told_early R n h won steps fetch hg spot (by omega) (.inr le_rfl)) near.2.le (List.getElem?_eq_some_iff.mp row).1
    cases site.symm.trans site'
    rw [ite_eq_right near.1] at act
    rcases what with ⟨u,j,hj,rfl,rfl⟩ | ⟨u,rfl⟩
    · rcases act with quiet | ⟨w,a,len,q,o,x,aim,val,names,cl,_⟩
      · exact h.mutes quiet run hit
      · exact h.aside aim val names cl hj run hit
    · rw [byte_line site hit run] at site
      cases site.symm.trans site643
      rcases act with quiet | ⟨_,_,_,_,_,_,aim,_⟩
      · cases quiet
      · cases aim

end Lachesis.Fp4
