import Kernels.GatedDelta.ProtocolTrace

/-! # Waits local to an issue

Every delivery has waited for the stage's preceding return and every
return for its delivery. The four channels with no return use a
different path. Each S contributor has received the state and each B
update has been preceded by queries for all four S inputs. -/

namespace Lachesis.GatedDelta.Protocol

set_option Elab.async false

def BeforeTick (xs : List Tick) (t : Tick) (x : Channel) (b : Bool) (u : Nat) : Prop :=
  ∃ s ∈ xs, s.rank < t.rank ∧ s.j = t.j ∧ s.channel = x ∧ s.back = b ∧
    s.u = u ∧ s.seat = none

def Tick.Needs (w lane : Nat) (xs : List Tick) (t : Tick) : Prop :=
    (t.channel.paired → BeforeTick xs t t.channel (!t.back) t.u) ∧
    (t.channel = .state → t.back = false → t.u = 0 → w = 4 ∧ lane = 0 ∧ t.j = 0) ∧
    (t.channel = .state → t.back = false → t.u = 1 →
      BeforeTick xs t .rounded false 0 ∧ BeforeTick xs t .residual false 0 ∧
      BeforeTick xs t .correction false 0 ∧ BeforeTick xs t .decayed false 0) ∧
    (t.channel.paired = false → 4 ≤ w ∧ w < 8 ∧
      t.seat = some (32*w+lane-128) ∧ BeforeTick xs t .state false 0)

def Linked (w lane : Nat) (xs : List Tick) : Prop :=
  ∀ t ∈ xs, t.seat ≠ none → t.Needs w lane xs

variable {w lane : Nat} {xs ys : List Tick}

theorem BeforeTick.mono {t x b u} (h : BeforeTick xs t x b u) (sub : xs ⊆ ys) :
    BeforeTick ys t x b u := by
  obtain ⟨s,hs,p⟩ := h
  exact ⟨s,sub hs,p⟩

theorem Linked.extend (h : Linked w lane xs) (sub : xs ⊆ ys) (t : Tick)
    (ht : t ∈ xs) (ha : t.seat ≠ none) :
    t.Needs w lane ys := by
  obtain ⟨p,i,a,o⟩ := h t ht ha
  refine ⟨fun hd => (p hd).mono sub,i,?_,?_⟩
  · intro x b u
    obtain ⟨p,q,r,s⟩ := a x b u
    exact ⟨p.mono sub, q.mono sub, r.mono sub, s.mono sub⟩
  · intro e
    obtain ⟨lo,hi,seat,seen⟩ := o e
    exact ⟨lo,hi,seat,seen.mono sub⟩

theorem Linked.append (h : Linked w lane xs) (g : Linked w lane ys) :
    Linked w lane (xs ++ ys) := by
  intro t ht ha
  rcases List.mem_append.mp ht with h' | h'
  · exact h.extend (fun _ hz => List.mem_append_left _ hz) t h' ha
  · exact g.extend (fun _ hz => List.mem_append_right _ hz) t h' ha

theorem Linked.loop {n : Nat} {f : Nat → List Tick}
    (h : ∀ i < n, Linked w lane (f i)) : Linked w lane ((List.range n).flatMap f) := by
  intro t ht ha
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  exact (h i (List.mem_range.mp hi)).extend
    (fun _ hz => List.mem_flatMap.mpr ⟨i,hi,hz⟩) t ht ha

local macro "link" : tactic => `(tactic|
  (simp [Linked, wait, post, or_imp, forall_and]
   <;> simp [Tick.Needs, Channel.paired]
   <;> simp [BeforeTick, or_and_right, exists_or]
   <;> omega))

set_option maxHeartbeats 1000000 in
theorem link_inverse (p j : Nat) : Linked w lane (inverse p j) := by
  unfold inverse
  link

set_option maxHeartbeats 1000000 in
theorem link_state (a : 4 ≤ w) (b : w < 8) (j : Nat) :
    Linked w lane (state (32*w+lane-128) j) := by
  unfold state
  split <;> link

set_option maxHeartbeats 500000 in
theorem link_first (elect : Bool) (j : Nat) : Linked w lane (first elect j) := by
  cases elect <;> unfold first <;> link

set_option maxHeartbeats 500000 in
theorem link_load (elect : Bool) (j : Nat) : Linked w lane (load elect j) := by
  cases elect <;> unfold load fill <;> link

set_option maxHeartbeats 1000000 in
theorem link_second (elect : Bool) (j : Nat) : Linked w lane (second elect j) := by
  cases elect <;> unfold second <;> link

theorem link_fetch (j : Nat) : Linked w lane (fetch lane j) := by
  unfold fetch
  link

theorem body_linked (w lane : Nat) (elect : Bool) (n : Nat) :
    Linked w lane (body w lane elect n) := by
  unfold body
  simp only
  split
  · exact Linked.loop fun _ _ => link_inverse _ _
  split
  · refine Linked.append (Linked.append ?_ (Linked.loop fun _ _ =>
      link_state (by omega) (by omega) _)) ?_
    · unfold init
      split <;> link
    · unfold finish
      link
  split
  · exact Linked.loop fun _ _ => link_first _ _
  split
  · exact Linked.loop fun _ _ => link_load _ _
  split
  · exact Linked.loop fun _ _ => link_second _ _
  refine Linked.append (Linked.loop fun _ _ => link_fetch _) (Linked.loop ?_)
  intro j _
  unfold store
  apply Linked.append
  · split
    · exact link_fetch _
    · simp [Linked]
  · link

end Lachesis.GatedDelta.Protocol
