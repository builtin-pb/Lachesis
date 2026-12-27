import Kernels.SparseAttention.Gate
import Kernels.SparseAttention.Identity

/-! # Before the CTA is launched into its four roles -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} (H : History k d) (t : Thread k)

def work : Tree :=
  let xs := tasks k H.runs t.1
  Tree.dispatch t xs (Tree.soft t xs)

def launch : Tree := Tree.bar t 125 .start (H.work t)

theorem opening : H.Gate t 2 (Tree.prepare t (H.launch t)) := by
  have h : H.Gate t 0 (Tree.program t (tasks k H.runs t.1)) := H.initial_gate t
  change H.Gate t 0 (Tree.prologue t (H.work t)) at h
  rw [Tree.prologue,Nat.mod_eq_of_lt ((H.setup.warp t).trans (by decide)),
    Nat.mod_eq_of_lt (show t.2.val/128 < 2^32 by have := H.setup.thread t; omega)] at h
  have one : H.Gate t 1 (Tree.shfl t 7 (t.2.val/128) (t.2.val/128)
      (Tree.prepare t (H.launch t))) := by
    refine h.advance ?_ ?_
    · intro i x hr hx here
      exact ⟨clean_shuffle (H.firstOffers t) hr hx here,rfl⟩
    · intro x hx bad; cases bad
  refine one.advance ?_ ?_
  · intro i x hr hx here
    exact ⟨clean_shuffle (H.secondOffers t) hr hx here,rfl⟩
  · intro x hx bad; cases bad

theorem direct (hw : 3 ≤ wp t) : H.Gate t 2 (H.launch t) := by
  have h : H.Gate t 2 (Tree.prepare t (H.launch t)) := H.opening t
  rw [Tree.prepare,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at h
  exact h

theorem control (hw : wp t = 0) :
    H.Gate t 2 (Tree.publish t 17 controlWords (H.launch t)) := by
  have h : H.Gate t 2 (Tree.prepare t (H.launch t)) := H.opening t
  rw [Tree.prepare,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hw] at h
  exact h

theorem pipeline (hw : wp t = 1) :
    H.Gate t 2 (Tree.publish t 54 pipelineWords (H.launch t)) := by
  have h : H.Gate t 2 (Tree.prepare t (H.launch t)) := H.opening t
  rw [Tree.prepare,ite_eq_right (by omega),ite_eq_left hw] at h
  exact h

theorem reserve (hw : wp t = 2) :
    H.Gate t 2 (Tree.reserve t (H.launch t)) := by
  have h : H.Gate t 2 (Tree.prepare t (H.launch t)) := H.opening t
  rw [Tree.prepare,ite_eq_left hw] at h
  exact h

variable {H t} {m pc : Nat} {q : Tree}

theorem Gate.election {w : List (Nat × MbCount)}
    (all : ∀ u : Thread k, wp u = wp t → H.Gate u 2 (Tree.publish u pc w (H.launch u))) :
    H.PastOffers t 2 (fun _ o => o = ⟨pc,0⟩) := by
  refine Gate.offers ?_
  intro u hw
  refine ⟨_,_,all u hw,?_⟩
  intro x node
  have he : x.recd = Tree.meetRecord u 2 pc 0 false true [] true x.told := node.2.2.2
  rw [he]; exact ⟨0,0,Tree.meetRecord_offer ..⟩

theorem Gate.initialize (w : List (Nat × MbCount))
    (h : H.Gate t m (Tree.initialize t.1 w q)) : H.Gate t m q := by
  induction w with
  | nil =>
    refine h.advance ?_ ?_
    · intro i x hr hx here
      have e : x.recd = ⟨[[.fence (.restricted .mbarInit)]], []⟩ := hx.2.2.2
      exact ⟨⟨by rw [e]; rfl,by rw [hx.2.1]; trivial⟩,rfl⟩
    · intro x hx _ l o ins hm
      have e : x.recd = ⟨[[.fence (.restricted .mbarInit)]], []⟩ := hx.2.2.2
      rw [e] at hm
      obtain ⟨st,he,hm⟩ := hm.mem; simp at he; subst st; simp at hm
  | cons a w ih =>
    refine ih (h.advance ?_ ?_)
    · intro i x hr hx here
      have e : x.recd = ⟨[[.acc ⟨mb t.1 a.1, .fresh a.2⟩]], []⟩ := hx.2.2.2
      exact ⟨⟨by rw [e]; rfl,by rw [hx.2.1]; trivial⟩,rfl⟩
    · intro x hx _ l o ins hm
      have e : x.recd = ⟨[[.acc ⟨mb t.1 a.1, .fresh a.2⟩]], []⟩ := hx.2.2.2
      rw [e] at hm
      obtain ⟨st,he,hm⟩ := hm.mem; simp at he; subst st; simp at hm

theorem Gate.publish {w : List (Nat × MbCount)}
    (all : ∀ u : Thread k, wp u = wp t → H.Gate u 2 (Tree.publish u pc w (H.launch u))) :
    H.Gate t 3 (H.launch t) := by
  have off : H.PastOffers t 2 (fun _ o => o = ⟨pc,0⟩) := Gate.election all
  have hh : H.Gate t 2 (Tree.publish t pc w (H.launch t)) := all t rfl
  have pass : H.Gate t 3 (if elected t then Tree.initialize t.1 w (H.launch t) else H.launch t) := by
    refine hh.advance ?_ ?_
    · intro i x hr hx here
      exact ⟨clean_call off hr hx here (fun _ _ => rfl) (fun _ _ => rfl),rfl⟩
    · intro x hx bad; cases bad
  split at pass
  · exact Gate.initialize _ pass
  · exact pass

end Lachesis.SparseAttention.History
