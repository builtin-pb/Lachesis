import Kernels.FA4Backward.Main.ForwardPages

/-! # A warp point just beyond a test

The two lanes can have unequal prefix lengths due to the
individual actions of an elected lane. Splitting at the test
avoids expanding the long, unrelated prefix and suffix into
single instructions. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

variable {x y f g : List Act} {i j d : Nat}

def Gap (x y : List Act) (i j : Nat) : Prop :=
  i ≤ x.length ∧ j ≤ y.length ∧ meter x i < meter y j

theorem Gap.lt (h : Gap x y i j) : meter x i < meter y j := h.2.2

theorem Gap.late (h : Gap x y i j) :
    Gap (x ++ f) (y ++ g) i j := by
  refine ⟨h.1.trans (by simp), h.2.1.trans (by simp),?_⟩
  unfold meter
  rw [List.take_append_of_le_length h.1,List.take_append_of_le_length h.2.1]
  exact h.2.2

theorem Gap.head (left : i = x.length) (right : j = y.length)
    (same : x.filterMap point = y.filterMap point)
    (le : d ≤ g.length) (pos : 0 < meter g d) :
    Gap (x ++ f) (y ++ g) i (j+d) := by
  subst i j
  refine ⟨by simp,by simpa using le,?_⟩
  rw [split_meter]
  unfold meter
  rw [List.take_left,same]
  exact Nat.lt_add_of_pos_right pos

variable {S : Launches} {D : Setup S} {t u : S.Thread} {a : Act}
  {pc p n q m k : Nat} {z : Tile.Plane}

theorem Gap.stat (left : i = x.length) (right : j = y.length)
    (same : x.filterMap point = y.filterMap point) :
    Gap (x ++ f) (y ++ (a :: Load.expect D u pc p n)) i (j+2) := by
  refine Gap.head left right same ?_ ?_
  · simp only [Load.expect,picked,List.length_cons]; omega
  unfold meter Load.expect picked
  simp only [List.take_succ_cons,List.take_zero,List.filterMap_cons]
  cases point a <;> exact Nat.zero_lt_succ _

private theorem third (a b : Act) :
    3 ≤ (a :: b :: Load.expect D u pc p n).length ∧
    0 < meter (a :: b :: Load.expect D u pc p n) 3 := by
  constructor
  · simp only [Load.expect,picked,List.length_cons]; omega
  unfold meter Load.expect picked
  simp only [List.take_succ_cons,List.take_zero,List.filterMap_cons]
  cases point a <;> cases point b <;> exact Nat.zero_lt_succ _

theorem Gap.refill {b c : Act} (left : i = x.length) (right : j = y.length)
    (same : x.filterMap point = y.filterMap point) (quiet : point c = none) :
    Gap (x ++ (c :: f)) (y ++ (a :: b :: Load.expect D u pc p n)) (i+1) (j+3) := by
  subst i j
  obtain ⟨le,pos⟩ := third (D:=D) (u:=u) (pc:=pc) (p:=p) (n:=n) a b
  refine ⟨by simp,by simpa using le,?_⟩
  rw [split_meter,split_meter,same]
  apply Nat.add_lt_add_left
  simpa only [meter,List.take_succ_cons,List.take_zero,List.filterMap_cons,
    quiet,List.filterMap_nil,List.length_nil] using pos

theorem Gap.front {b c : Act} (quiet : point c = none) :
    Gap (c :: f) (a :: b :: Load.expect D u pc p n) 1 3 :=
  Gap.refill (x:=[]) (y:=[]) (i:=0) (j:=0) (f:=f) (b:=b) (a:=a) (D:=D)
    (u:=u) (pc:=pc) (p:=p) (n:=n) rfl rfl rfl quiet

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Gap.refill
