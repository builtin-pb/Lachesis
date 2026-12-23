import Proofs.Snapshot.Shared.Project.Window

/-!
# Numbering real visits through nested and split loops

A segment is inclusive at both ends. Its last row can be the next
unissued instruction, or even beyond the trace. Order is required up
to the actual frontier only. Ordinals are absolute, so a join can use
a different number of inner iterations in every outer turn.
-/
namespace Lachesis.Project

structure Segment where
  first : Nat
  last : Nat

def Segment.contains (s : Segment) (k : Nat) := s.first ≤ k ∧ k ≤ s.last

structure Segments (len i j a b : Nat) (hit : Nat → Prop)
    (spec : Nat → Segment → Prop) (f : Nat → Segment) : Prop where
  row : ∀ m, a ≤ m → m < b →
    i ≤ (f m).first ∧ (f m).first ≤ (f m).last ∧
    (j ≤ len+1 → (f m).last < j) ∧ spec m (f m)
  order : ∀ m n, a ≤ m → m < n → n < b → (f n).first ≤ len → (f m).last < (f n).first
  find : ∀ k, i ≤ k → k < j → k ≤ len → hit k →
    ∃ m, a ≤ m ∧ m < b ∧ (f m).contains k

namespace Segments
variable {len i j k a b c : Nat} {hit left right : Nat → Prop}
    {spec : Nat → Segment → Prop} {f g : Nat → Segment}

theorem unique (s : Segments len i j a b hit spec f)
    {m n : Nat} (mb : a ≤ m ∧ m < b) (nb : a ≤ n ∧ n < b)
    (live : k ≤ len) (u : (f m).contains k) (v : (f n).contains k) : m = n := by
  rcases lt_trichotomy m n with lt|eq|gt
  · exact ((s.order m n mb.1 lt nb.2 (v.1.trans live)).not_ge (v.1.trans u.2)).elim
  · exact eq
  exact ((s.order n m nb.1 gt mb.2 (u.1.trans live)).not_ge (u.1.trans v.2)).elim

theorem merge (l : Segments len i j a b left spec f) (r : Segments len i j b c right spec g)
    (mid : a ≤ b) (end' : b ≤ c)
    (before : ∀ m n, a ≤ m → m < b → b ≤ n → n < c → (g n).first ≤ len →
      (f m).last < (g n).first)
    (cover : ∀ t, i ≤ t → t < j → t ≤ len → hit t → left t ∨ right t) :
    ∃ w, Segments len i j a c hit spec w := by
  refine ⟨fun n => if n < b then f n else g n,?_,?_,?_⟩
  · intro m u v
    split
    · exact l.row m u ‹_›
    exact r.row m (by omega) v
  · intro m n u mn v live
    split at live <;> split_ifs <;> first
      | exact l.order m n u mn (by omega) live
      | exact r.order m n (by omega) mn v live
      | exact before m n u (by omega) (by omega) v live
      | omega
  intro t u v live on
  rcases cover t u v live on with one | two
  · obtain ⟨m,p,q,h⟩ := l.find t u v live one
    exact ⟨m,p,q.trans_le end',by rwa [ite_eq_left q]⟩
  obtain ⟨m,p,q,h⟩ := r.find t u v live two
  exact ⟨m,mid.trans p,q,by rwa [ite_eq_right (not_lt.mpr p)]⟩

theorem expand (s : Segments len i j a b hit spec f)
    {v w : Nat} (lo : v ≤ i) (hi : j ≤ w) :
    Segments len v w a b (fun t => i ≤ t ∧ t < j ∧ hit t) spec f := by
  refine ⟨?_,s.order,fun t _ _ live h => s.find t h.1 h.2.1 live h.2.2⟩
  intro m x y
  obtain ⟨u,v,w',post⟩ := s.row m x y
  exact ⟨lo.trans u,v,fun yes => (w' (hi.trans yes)).trans_le hi,post⟩

theorem append (l : Segments len i j a b hit spec f) (r : Segments len j k b c hit spec g)
    (mid : a ≤ b) (end' : b ≤ c) (lo : i ≤ j) (hi : j ≤ k) :
    ∃ w, Segments len i k a c hit spec w := by
  refine (l.expand le_rfl hi).merge (r.expand lo le_rfl) mid end' ?_ ?_
  · intro m n u v x y live
    have below := (r.row n x y).1
    exact ((l.row m u v).2.2.1 (by omega)).trans_le below
  intro t u v _ h
  rcases lt_or_ge t j with lt|ge
  · exact .inl ⟨u,lt,h⟩
  exact .inr ⟨ge,v,h⟩

theorem concat {start off : Nat → Nat} (times : Monotone start) (bounds : Monotone off)
    (n : Nat) (body : ∀ m < n, ∃ w, Segments len (start m) (start (m+1))
      (off m) (off (m+1)) hit spec w) :
    ∃ w, Segments len (start 0) (start n) (off 0) (off n) hit spec w := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨0,0⟩,fun _ _ _ => by omega,fun _ _ _ _ _ _ => by omega,
      fun _ _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨f,l⟩ := ih fun m h => body m (by omega)
    obtain ⟨g,r⟩ := body n (by omega)
    exact l.append r (bounds (by omega)) (bounds (by omega)) (times (by omega)) (times (by omega))

end Segments
end Lachesis.Project
