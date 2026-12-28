import Kernels.FA4Backward.Main.PulseLabel

/-! # Tests in the even CTA's issuing warp

Each positive wait on +72 is at the end of the interval that
produces the matching score. Every positive wait on +88 is in the
next interval. The last such interval has no more scores. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle Load.Feed

def initial88 (D : Setup S) (t : S.Thread) :=
  Feed.g.usingTile D t 0 + 1

def first72 (D : Setup S) (t : S.Thread) :=
  initial88 D t + 2 + (a960 D t).length + (report D t 906 80).length

def joined (D : Setup S) (t : S.Thread) (i : Nat) :=
  (a1114 D t i ++ a1208 D t i).length

def steady96 (D : Setup S) (t : S.Thread) :=
  2 + (a1210 D t).length + (report D t 1155 80).length

def tail96 (D : Setup S) (t : S.Thread) (i : Nat) :=
  (report D t 1333 112).length + 3 + (aK D t 1341 (acc i)).length +
  (report D t 1376 312).length + (report D t 1381 120).length

def wait72 (D : Setup S) (t : S.Thread) : Nat → Nat
  | 0 => 1
  | 1 => first72 D t
  | i+2 => joined D t i

def wait88 (D : Setup S) (t : S.Thread) : Nat → Nat
  | 0 => initial88 D t
  | i+1 => Feed.qt.usingTile D t i + 1

def wait96 (D : Setup S) (t : S.Thread) (i : Nat) :=
  if i < work D t-1 then (a1114 D t i).length + steady96 D t else tail96 D t i

def wait152 (D : Setup S) (t : S.Thread) (i : Nat) :=
  if i < work D t-1 then 1 else tail96 D t i+2

theorem get72 (hi : i ≤ work D t) :
    ((mmaBook D t).turn (i-1))[wait72 D t i]? = some (poll t 72 i) := by
  rcases i with _|_|i
  · rfl
  · change (warm D t ++ _)[first72 D t]? = _
    apply prior_get
    unfold warm
    iterate 2 apply prior_get
    let g := [waitAt t 0 0,waitAt t 72 1,after] ++ a887 D t ++ report D t 833 64 ++
      report D t 838 8 ++ [waitAt t 16 0] ++
      [waitAt t 88 1,after] ++ a960 D t ++ report D t 906 80
    have eq : first72 D t = g.length := by
      simp only [first72,initial88,g,List.length_append]
      rfl
    rw [eq]
    exact first_get
  change ((mmaBook D t).turn (i+1))[joined D t i]? = _
  simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
    turn,joined,a1398,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    waitAt,consume_parity]
  rfl

theorem get88 (hi : i ≤ work D t) :
    ((mmaBook D t).turn i)[wait88 D t i]? = some (poll t 88 i) := by
  cases i with
  | zero =>
    change (warm D t ++ _)[initial88 D t]? = _
    apply prior_get
    unfold warm
    iterate 5 apply prior_get
    let g := [waitAt t 0 0,waitAt t 72 1,after] ++ a887 D t ++ report D t 833 64 ++
      report D t 838 8 ++ [waitAt t 16 0]
    have eq : initial88 D t = g.length := by
      simp only [initial88,g,List.length_append]
      rfl
    rw [eq]
    exact first_get
  | succ i =>
    by_cases mid : i < work D t - 1
    · simp only [mmaBook,Book.sandwich,wait88,usingTile,ite_eq_left mid,turn]
      iterate 2 apply prior_get
      unfold a1114
      iterate 3 apply prior_get
      rw [show 3 + (a1117 D t).length + (report D t 1052 64).length + (report D t 1057 8).length + 1 =
        ([waitAt t 0 ((i+1)%2)] ++ [waitAt t 152 ((i+1)%2)] ++ [after] ++
          a1117 D t ++ report D t 1052 64 ++ report D t 1057 8 ++ [waitAt t 304 (i%2)]).length by
            simp only [List.length_append]; rfl]
      rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
      simp only [waitAt,consume_parity]
      rfl
    have last : work D t - 1 = i := by omega
    simp only [mmaBook,Book.sandwich,wait88,usingTile,ite_eq_right mid,last,lt_self_iff_false,
      ↓reduceIte]
    unfold a1446
    iterate 13 apply prior_get
    rw [← show (report D t 1333 112 ++ [waitAt t 304 (i%2)]).length =
        (report D t 1333 112).length+1 by rw [List.length_append]; rfl]
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    simp only [waitAt,consume_parity]
    rfl

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.get72
#print axioms Lachesis.Backward.Main.Pulse.get88
