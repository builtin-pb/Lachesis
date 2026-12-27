import Kernels.GatedDelta.ProtocolOrder

/-! # The channels with a query on each use

These lists classify the waits in the projection. The state return is
absent. Its users change at task boundaries. -/

namespace Lachesis.GatedDelta.Protocol

def observers (w : Nat) : List (Channel × Bool) :=
  if w < 4 then [(.gate,false),(.beta,false),(.inverse,true),(.kk,false),(.weights,true)]
  else if w < 8 then
    [(.gate,false),(.state,false),(.value,false),(.ks,false),(.qs,false),(.output,true)]
  else if w = 8 then [(.kk,true),(.key,false),(.query,false)]
  else if w = 9 then [(.key,true),(.query,true),(.value,true)]
  else if w = 10 then
    [(.key,false),(.query,false),(.ks,true),(.rounded,false),(.qs,true),(.residual,false),
      (.inverse,false),(.weights,false),(.correction,false),(.decayed,false)]
  else [(.gate,true),(.beta,true),(.output,false)]

def turns : Channel → Nat
  | .kk | .ks | .qs => 2
  | _ => 1

def extra : Channel → Nat
  | .state => 1
  | _ => 0

def Tick.Recognized (channels : List (Channel × Bool)) (t : Tick) : Prop :=
  t.seat = none → (t.channel ≠ .state ∨ t.back = false) →
    (t.channel,t.back) ∈ channels ∧ t.u < turns t.channel

private def checks (channels : List (Channel × Bool)) (xs : List Tick) : Prop :=
  ∀ t ∈ xs, t.Recognized channels

private theorem cons {C t xs} :
    checks C (t::xs) ↔ t.Recognized C ∧ checks C xs := by simp [checks]

private theorem nil {C} : checks C [] := by simp [checks]

private theorem append {C xs ys} :
    checks C (xs ++ ys) ↔ checks C xs ∧ checks C ys := by simp [checks, or_imp, forall_and]

private theorem alt {C xs ys} {b : Prop} [Decidable b] :
    checks C (if b then xs else ys) ↔ (b → checks C xs) ∧ (¬b → checks C ys) := by
  split <;> simp_all

private theorem loop {C f} {n : Nat} :
    checks C ((List.range n).flatMap f) ↔ ∀ i < n, checks C (f i) := by
  constructor
  · exact fun h i hi t ht => h t (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩)
  · intro h t ht
    obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp ht
    exact h _ (List.mem_range.mp hi) _ hf

set_option maxHeartbeats 1000000 in
theorem body_recognized (w lane : Nat) (elect : Bool) (n : Nat) :
    ∀ t ∈ body w lane elect n, t.Recognized (observers w) := by
  change checks (observers w) _
  unfold observers body
  split_ifs <;>
    simp [loop, cons, nil, append, alt, Tick.Recognized, turns,
      inverse, init, state, finish, first, load, fill, second, fetch, store, wait, post]

theorem drain_recognized (w : Nat) : ∀ t ∈ drain w, t.Recognized (observers w) := by
  change checks (observers w) _
  unfold observers drain
  split_ifs <;>
    simp [cons, nil, Tick.Recognized, turns, sweep, wait, Channel.depth,
      List.range_succ]

/-- The next cut on the same word, at any warp that uses it. -/
def following (x : Channel) (b : Bool) (j u : Nat) : Nat :=
  if b then nextCut j u x
  else if u+1 < turns x then fullCut j (u+1) x else fullCut (j+x.depth) 0 x

def Wanted (x : Channel) (b : Bool) (j u : Nat) (ls : List Tick) : Prop :=
  ∃ t ∈ ls, t.j = j ∧ t.channel = x ∧ t.back = b ∧ t.u = u ∧
    t.seat = none ∧ t.rank < following x b j u

namespace Wanted

variable {x : Channel} {b : Bool} {j u : Nat} {ls rs : List Tick}

theorem left (h : Wanted x b j u ls) : Wanted x b j u (ls ++ rs) := by
  obtain ⟨t,ht,p⟩ := h
  exact ⟨_,List.mem_append_left _ ht,p⟩

theorem right (h : Wanted x b j u rs) : Wanted x b j u (ls ++ rs) := by
  obtain ⟨t,ht,p⟩ := h
  exact ⟨_,List.mem_append_right _ ht,p⟩

theorem step {f : Nat → List Tick} {n i : Nat} (hi : i < n) (h : Wanted x b j u (f i)) :
    Wanted x b j u ((List.range n).flatMap f) := by
  obtain ⟨t,ht,p⟩ := h
  exact ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩,p⟩

end Wanted

end Lachesis.GatedDelta.Protocol
