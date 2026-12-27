import Kernels.GatedDelta.ProtocolTrace

/-! # The owner of a phase seat

Ordinary arrivals are indexed by the contributing thread or warp.
A single issuer uses an election. Only the product warp B shares
delivery of a state with the initializing thread of group S. -/

namespace Lachesis.GatedDelta.Protocol

def Owner (w lane : Nat) (elect : Bool) (p u : Nat) : Channel → Bool → Prop
  | .key, false | .query, false | .value, false => w = 9 ∧ elect
  | .key, true | .query, true => w = (if p = 0 then 8 else 10) ∧ elect
  | .value, true => w = 4 + p ∧ lane = 0
  | .gate, false | .beta, false | .output, true => w = 11 ∧ lane = p
  | .gate, true | .beta, true | .kk, true | .inverse, false | .weights, false =>
      32*w + lane = p
  | .kk, false => w = 8 ∧ elect
  | .state, false => if u = 0 then w = 4 ∧ lane = 0 else w = 10 ∧ elect
  | .qs, false | .ks, false | .inverse, true | .weights, true => w = 10 ∧ elect
  | _, _ => 32*w + lane = p + 128

def Tick.Assigned (w lane : Nat) (elect : Bool) (t : Tick) : Prop :=
  ∀ p, t.seat = some p →
    (t.u = 0 ∨ t.channel = .state ∧ t.back = false ∨
       t.channel = .kk ∨ t.channel = .ks ∨ t.channel = .qs) ∧
    Owner w lane elect p t.u t.channel t.back

private theorem append {P : Tick → Prop} {xs ys : List Tick} :
    (∀ t ∈ xs ++ ys, P t) ↔ (∀ t ∈ xs, P t) ∧ ∀ t ∈ ys, P t := by
  simp [or_imp,forall_and]

private theorem loop {P : Tick → Prop} {f : Nat → List Tick} {n : Nat} :
    (∀ t ∈ (List.range n).flatMap f, P t) ↔ ∀ i < n, ∀ t ∈ f i, P t := by
  constructor
  · exact fun h i hi t ht => h t (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩)
  · intro h t ht
    obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp ht
    exact h _ (List.mem_range.mp hi) _ hf

set_option maxHeartbeats 1000000 in
theorem body_assigned {w lane : Nat} (hw : w < 12) (hl : lane < 32)
    (elect : Bool) (n : Nat) :
    ∀ t ∈ body w lane elect n, t.Assigned w lane elect := by
  unfold body
  simp only
  split_ifs
  · simp only [loop]
    intro i _
    simp [inverse,wait,post,Tick.Assigned,Owner]
  · simp only [append,loop]
    refine ⟨⟨?_,?_⟩, ?_⟩
    · unfold init
      split <;> simp [wait,post,Tick.Assigned,Owner]; omega
    · intro i _
      unfold state
      split <;> simp [wait,post,Tick.Assigned,Owner] <;> omega
    · simp [finish,wait,post,Tick.Assigned,Owner]; omega
  · simp only [loop]
    intro i _
    cases elect <;> simp [first,wait,post,Tick.Assigned,Owner]; omega
  · simp only [loop]
    intro i _
    cases elect <;> simp [load,fill,wait,post,Tick.Assigned,Owner]; omega
  · simp only [loop]
    intro i _
    cases elect <;> simp [second,wait,post,Tick.Assigned,Owner]; omega
  · simp only [append,loop]
    constructor
    · intro j _
      simp [fetch,wait,post,Tick.Assigned,Owner]
      omega
    · intro j _
      unfold store
      split <;> simp [fetch,wait,post,Tick.Assigned,Owner] <;> omega

theorem owner_unique {w w' l l' p u : Nat} {x : Channel} {b e e' : Bool}
    {lead : Nat → Nat}
    (a : Owner w l e p u x b) (a' : Owner w' l' e' p u x b)
    (hl : l < 32) (hl' : l' < 32)
    (h : e = decide (l = lead w)) (h' : e' = decide (l' = lead w')) :
    w = w' ∧ l = l' ∧ e = e' := by
  have lane : w = w' ∧ l = l' := by
    subst e; subst e'
    cases x <;> cases b <;> simp [Owner] at a a'
    all_goals try split_ifs at a a'
    all_goals first | omega | (obtain ⟨rfl,rfl⟩ := a; obtain ⟨rfl,rfl⟩ := a'; simp)
  obtain ⟨rfl,rfl⟩ := lane
  exact ⟨rfl,rfl,h.trans h'.symm⟩

end Lachesis.GatedDelta.Protocol
