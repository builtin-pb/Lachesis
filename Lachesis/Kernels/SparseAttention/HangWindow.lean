import Kernels.SparseAttention.HangItinerary

/-! # Order within a tile and across successive tiles -/

namespace Lachesis.SparseAttention.Progress
open Front

def Window (a b : Nat) (ps : List Point) : Prop :=
  ps.Pairwise (fun x y => x.rank < y.rank) ∧ ∀ x ∈ ps, a ≤ x.rank ∧ x.rank < b

namespace Window

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {a b c e i j m n I r u v h p : Nat} {ps qs : List Point}

theorem join (x : Window a b ps) (y : Window b e qs)
    (left : a ≤ b) (right : b ≤ e) : Window a e (ps ++ qs) := by
  refine ⟨List.pairwise_append.mpr ⟨x.1,y.1,?_⟩,?_⟩
  · intro w hw f hf
    exact lt_of_lt_of_le (x.2 w hw).2 (y.2 f hf).1
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact ⟨(x.2 w h).1,lt_of_lt_of_le (x.2 w h).2 right⟩
    · exact ⟨left.trans (y.2 w h).1,(y.2 w h).2⟩

theorem widen (x : Window a b ps) (left : c ≤ a) (right : b ≤ e) : Window c e ps := by
  refine ⟨x.1,?_⟩
  intro w hw
  exact ⟨left.trans (x.2 _ hw).1,lt_of_lt_of_le (x.2 _ hw).2 right⟩

theorem blocks {f : Nat → List Point} {g : Nat → Nat}
    (asc : ∀ i, g i ≤ g (i+1)) (one : ∀ i, Window (g i) (g (i+1)) (f i)) :
    Window (g 0) (g n) ((List.range n).flatMap f) := by
  induction n with
  | zero => simp [Window]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ih.join (one n) (monotone_nat_of_le_succ asc (Nat.zero_le n)) (asc n)

theorem series {f : Nat → Point}
    (eq : ∀ j, (f j).rank = a+j) : Window a (a+n) ((List.range n).map f) := by
  induction n with
  | zero => simp [Window]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    exact ih.join (by simp [Window,eq]) (by omega) (by omega)

theorem tiled {f : Nat → List Point}
    (step : ∀ j, Window (time (I+j)+100) (time (I+j)+250) (f j)) :
    Window (time I+100) (time (I+n)) ((List.range n).flatMap f) := by
  induction n with
  | zero => simp [Window]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    cases n with
    | zero =>
      simp only [List.range_zero,List.flatMap_nil,List.nil_append]
      exact (step 0).widen (by simp) (by unfold time; omega)
    | succ n =>
      apply ih.join
      · exact (step (n+1)).widen (by omega) (by unfold time; omega)
      · unfold time; omega
      · unfold time; omega

theorem credits :
    Window (time i+102+16*h) (time i+102+16*(h+1)) (credit k u r j i h) := by
  unfold credit
  apply (series (f := half u i h) (a := time i+102+16*h)
    (n := if skipped k r j u then 1 else 16) (fun _ => rfl)).widen le_rfl
  split <;> omega

theorem gathering :
    Window (time i+100) (time i+250) (gather k u r p i j) := by
  have pre : Window (time i+100) (time i+102)
      ((if j = 2 then [wait (time i+100) 229560 (p+1)] else
        if j = 1 then [wait (time i+100) 229416 (p+1)] else []) ++
        [wait (time i+101) (229464+8*(i%3)) (i/3)]) := by
    split_ifs <;> simp [Window,wait] <;> omega
  have h0 := credits (k := k) (u := u) (r := r) (i := i) (j := j) (h := 0)
  have h1 := credits (k := k) (u := u) (r := r) (i := i) (j := j) (h := 1)
  have sorted := pre.join (h0.join h1 (by omega) (by omega)) (by omega) (by omega)
  simpa only [gather,List.append_assoc,List.nil_append,List.cons_append] using
    sorted.widen le_rfl (by omega : time i+102+16*(1+1) ≤ time i+250)

end Window
end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Window.gathering
