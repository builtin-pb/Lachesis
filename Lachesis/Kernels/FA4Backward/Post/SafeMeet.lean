import Kernels.FA4Backward.Post.SafeEvents
import Proofs.Kit.Warp.Valid

/-! # Counting the warp part of converter barriers

As in Slots.counted the site's offer determines which record an
arrival is in. Here the same record also names a CTA barrier. -/

namespace Lachesis.Backward.Post
open Front Setup Script Exec Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad}
    {t u : S.Thread} {e : H.E} {m pc k : Nat} {bid : BarId} {v : Told}

private theorem bar_access {b : Lachesis.Access Place Empty .thread}
    (hy : Ev.acc b ∈ (barRecord u m pc bid k v).own.flatten)
    (hit : (S.prog.env u).meet full m ∈ b.fp) :
    b = ⟨[(S.prog.env u).meet full m],.rmw .weak .rendezvousArrive none (v.own 0)⟩ ∨
    b = ⟨[(S.prog.env u).meet full m],.read .weak
      (.wait (.reached ((S.prog.env u).peers full))) (v.own 1)⟩ := by
  unfold barRecord at hy
  dsimp only at hy
  split at hy
  · simp [syncEvs,meetEv,barEvs] at hy
    rcases hy with h | h | rfl | rfl
    · exact .inl h
    · exact .inr h
    · simp [shuffle_slot,bar_slot] at hit
    · simp [shuffle_slot,bar_slot] at hit
  simp [meetEv] at hy

theorem Active.counted (h : Active D x t) (ok : H.Sound) (m : Nat) :
    H.X.Counted (some t.1.val,.meet (block t) (warp t) full m) := by
  have U := control D x ok
  have form := U.all D h.launch m
  by_cases zero : m = 0
  · subst m
    exact Slots.counted D (align form)
  have U' : Slots.Uniform (plan D x) (meeting x) H t.1.val := by rw [h.launch]; exact U
  unfold Post.plan at U'
  refine ⟨?_,?_⟩
  · rintro w ⟨l,v,he⟩ hl
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word t.1 (l:=.meet (block t) (warp t) full m) nofun
  intro e hl ni
  obtain ⟨u,i,k,y,q,ev,_,hr,mem,hit,_⟩ := Barrier.origin U' hl ni
  cases y <;> try contradiction
  case meet =>
    cases List.mem_singleton.mp hit
    exact .inr (.inl ⟨_,_,_,_,_,ev⟩)
  case acc b =>
    obtain ⟨st,hs,hb⟩ := List.mem_flatten.mp mem
    obtain ⟨o,ins,met⟩ := (Slots.named D H u q (List.mem_of_getElem? hr)).1 st hs b hb hit
    rw [← shuffle_slot] at met
    have site := form hr ⟨_,_,_,ev⟩ met
    rw [meeting,ite_eq_right zero] at site
    obtain ⟨_,v,rfl⟩ := site
    have eq := (bar_offer met).1
    rw [shuffle_slot] at eq
    rw [eq] at hit
    rcases bar_access mem hit with rfl|rfl
    · rw [← eq] at ev
      exact .inl ⟨_,_,_,_,_,ev⟩
    rw [← eq] at ev
    exact .inr (.inr ⟨_,_,_,_,_,_,ev⟩)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Active.counted
