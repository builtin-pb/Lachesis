import Kernels.GatedDelta.ProtocolOrder

/-! # Ranks of the projection

For every local body, ranks increase strictly in issue order and give
a cut for each of its waits. A pair or single chunk occupies an interval
independent of the number of times the body runs. -/

namespace Lachesis.GatedDelta.Protocol

set_option Elab.async false

def Tick.Typed (t : Tick) : Prop :=
  (t.back → t.channel.paired) ∧ ∀ p, t.seat = some p →
    p < (t.channel.word t.back 0).mode.slots

def Increasing : List Tick → Prop := List.Pairwise fun s t => s.rank < t.rank

structure Span (count a b : Nat) (xs : List Tick) : Prop where
  le : a ≤ b
  ordered : Increasing xs
  every : ∀ t ∈ xs, a ≤ t.rank ∧ t.rank < b ∧ t.Timed count ∧ t.Typed

namespace Span

variable {count a b c : Nat} {xs ys : List Tick}

theorem append (h : Span count a b xs) (g : Span count b c ys) :
    Span count a c (xs ++ ys) := by
  refine ⟨h.le.trans g.le, List.pairwise_append.mpr ⟨h.ordered, g.ordered, ?_⟩, ?_⟩
  · exact fun s hs t ht => (h.every s hs).2.1.trans_le (g.every t ht).1
  · intro t ht
    rcases List.mem_append.mp ht with hx | hy
    · obtain ⟨l,u,r⟩ := h.every t hx
      exact ⟨l,u.trans_le g.le,r⟩
    · obtain ⟨l,u,r⟩ := g.every t hy
      exact ⟨h.le.trans l,u,r⟩

theorem weaken {a' b' : Nat} (h : Span count a b xs) (ha : a' ≤ a) (hb : b ≤ b') :
    Span count a' b' xs := by
  refine ⟨ha.trans (h.le.trans hb), h.ordered, ?_⟩
  intro t ht
  obtain ⟨l,u,r⟩ := h.every t ht
  exact ⟨ha.trans l,u.trans_le hb,r⟩

theorem nil (h : a ≤ b) : Span count a b [] := ⟨h,.nil, by simp⟩

theorem cons {t : Tick} (hle : a ≤ t.rank) (h : t.Timed count) (g : t.Typed)
    (tail : Span count (t.rank+1) b xs) : Span count a b (t :: xs) := by
  refine ⟨hle.trans ((Nat.le_succ _).trans tail.le),
    List.pairwise_cons.mpr ⟨fun y hy => (tail.every y hy).1,tail.ordered⟩, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨hle,tail.le,h,g⟩
  obtain ⟨l,u,r⟩ := tail.every y hy
  exact ⟨hle.trans ((Nat.le_succ _).trans l),u,r⟩

theorem loop {f : Nat → List Tick} {n : Nat} (rank : Nat → Nat)
    (step : ∀ j < n, Span count (rank j) (rank (j+1)) (f j)) :
    Span count (rank 0) (rank n) ((List.range n).flatMap f) := by
  induction n with
  | zero => exact nil (le_refl _)
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih (fun j hj => step j (by omega))).append (step n (by omega))

end Span

variable {n j p : Nat}

local macro "ranks" : tactic => `(tactic|
  (repeat' first | apply Span.cons | apply Span.nil) <;>
  (try simp [wait, post, Tick.Timed, Tick.Typed, Channel.word, MbWord.mode,
    Exec.Ring.Mode.slots, Channel.fullCount, Channel.backCount, Channel.parts,
    Channel.paired, fullCut, nextCut, backCut, prefetch, single, pair, Channel.depth]) <;>
  (try split_ifs) <;>
  (try omega) <;> simp_all <;> omega)

set_option maxHeartbeats 1000000 in
theorem inverse_span (hp : p < 128) (hj : j < n/2) :
    Span n (pair (2*j)) (pair (2*(j+1))) (inverse p (2*j)) := by
  unfold inverse
  ranks

def stateBegin (j : Nat) := if j % 2 = 0 then pair j else single j

theorem init_span (p n : Nat) :
    Span n 0 (stateBegin 0) (init p) := by
  unfold init
  split <;> unfold stateBegin <;> ranks

set_option maxHeartbeats 1000000 in
theorem state_span (hp : p < 128) (hj : j < n) :
    Span n (stateBegin j) (stateBegin (j+1)) (state p j) := by
  unfold state
  split <;> unfold stateBegin <;> ranks

theorem finish_span (hp : p < 128) (hn : n % 2 = 0) :
    Span n (pair n) (pair n+2) (finish p n) := by
  unfold finish
  ranks

theorem first_span (elect : Bool) (hj : j < n/2) :
    Span n (pair (2*j)) (pair (2*(j+1))) (first elect (2*j)) := by
  cases elect <;> unfold first <;> ranks

theorem load_span (elect : Bool) (hj : j < n) :
    Span n (pair j + 12*(j%2)) (pair (j+1) + 12*((j+1)%2)) (load elect j) := by
  cases elect <;> unfold load fill <;> ranks

theorem second_span (elect : Bool) (hj : j < n) :
    Span n (stateBegin j) (stateBegin (j+1)) (second elect j) := by
  cases elect <;> unfold second stateBegin <;> ranks

theorem fetch_span (hp : p < 32) (hj : j < min n 4) :
    Span n (16+4*j) (16+4*(j+1)) (fetch p j) := by
  unfold fetch
  ranks

theorem store_span (hp : p < 32) (hj : j < n) :
    Span n (stateBegin j) (stateBegin (j+1)) (store p n j) := by
  unfold store
  split <;> (try unfold fetch) <;> unfold stateBegin <;> ranks

theorem body_span {lane w : Nat} (hl : lane < 32) (elect : Bool) (hn : n % 2 = 0) :
    Span n 0 (pair n + 2) (body w lane elect n) := by
  unfold body
  simp only
  split
  · have h := Span.loop (n := n/2) (fun j => pair (2*j))
      (f := fun j => inverse (32*w+lane) (2*j))
      (fun _ hj => inverse_span (by omega) hj)
    rw [show 2 * (n/2) = n by omega] at h
    exact h.weaken (Nat.zero_le _) (by omega)
  split
  · have h := Span.loop (n := n) stateBegin (f := state (32*w+lane-128))
      (fun _ hj => state_span (by omega) hj)
    rw [show stateBegin n = pair n by simp [stateBegin, hn]] at h
    exact ((init_span _ _).append h).append (finish_span (by omega) hn)
  split
  · have h := Span.loop (n := n/2) (fun j => pair (2*j))
      (f := fun j => first elect (2*j)) (fun _ hj => first_span elect hj)
    rw [show 2 * (n/2) = n by omega] at h
    exact h.weaken (Nat.zero_le _) (by omega)
  split
  · have h := Span.loop (n := n) (fun j => pair j + 12*(j%2))
      (f := load elect) (fun _ hj => load_span elect hj)
    exact h.weaken (Nat.zero_le _) (by omega)
  split
  · have h := Span.loop (n := n) stateBegin (f := second elect)
      (fun _ hj => second_span elect hj)
    rw [show stateBegin n = pair n by simp [stateBegin, hn]] at h
    exact h.weaken (Nat.zero_le _) (by omega)
  · have a := Span.loop (n := min n 4) (fun j => 16+4*j) (f := fetch lane)
      (fun _ hj => fetch_span hl hj)
    have b := Span.loop (n := n) stateBegin (f := store lane n)
      (fun _ hj => store_span hl hj)
    rw [show stateBegin n = pair n by simp [stateBegin, hn]] at b
    exact (a.weaken (Nat.zero_le _) (show 16+4*min n 4 ≤ stateBegin 0 by
      change _ ≤ 256; omega)).append (b.weaken le_rfl (by omega))

end Lachesis.GatedDelta.Protocol
