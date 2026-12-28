import Kernels.FA4SplitContext.MatrixLoop

/-! # Positions in the elected lane's matrix script

Each step through the body issues the value for one tile and the score
for the next. The last value pair has a different release protocol. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x u n j k d i : Nat}

def pair (e : Env Reg Location) (x n j : Nat) :=
  if j=n then lastPair e e.lane x j j
  else lower e e.lane x j j ++ upper e e.lane x j j

def start (n u j : Nat) := if j=n then 10+13*u else 5+29*u

def q (u j d : Nat) := if j=0 then 6+18*u+d else 40+62*(j-1)+17+29*u+d

def v (n u j d : Nat) := 40+62*j+(start n u j + (if d<2 then 2+d else 4+d))

def post (u j : Nat) := q u j 0 + 13

def wait (n u j : Nat) (hi : Bool) :=
  40+62*j+(if hi then start n u j + 4 else start n u j - (4-u))

def after (n u j : Nat) (hi : Bool) := 40+62*j+(start n u j + if hi then 5 else 1)

theorem q_mono (hu : u<2) (hd : d<12) (hi : i<12) (lt : 12*j+d < 12*k+i) :
    q u j d < q u k i := by unfold q; split_ifs <;> omega

theorem v_mono (hu : u<2) (hj : j≤n) (hk : k≤n) (hd : d<4) (hi : i<4)
    (lt : 4*j+d < 4*k+i) : v n u j d < v n u k i := by
  unfold v start; split_ifs <;> omega

theorem v_q (hu : u<2) (hk : k≤n) (hd : d<4) (lt : j<k) :
    v n u j d < q u k i := by unfold v start q; split_ifs <;> omega

theorem q_post (hd : d<12) : q u j d < post u j := by unfold post q; split <;> omega

theorem post_mono (hu : u<2) : StrictMono (post u) := by
  intro j k lt
  unfold post q; split_ifs <;> omega

theorem wait_mono (hu : u<2) (hk : k≤n) (lt : j<k) (h : Bool) :
    wait n u j h < wait n u k h := by unfold wait start; split_ifs <;> omega

theorem wait_after (hu : u<2) (h : Bool) : wait n u j h < after n u j h := by
  unfold wait after start; split_ifs <;> omega

theorem after_v {h : Bool} (ok : h=true → 2 ≤ d) : after n u j h < v n u j d := by
  cases h <;> simp [after,v] at * <;> split <;> omega

private theorem round_at {y : Entry Location} (le : k≤j) (lt : j≤k+n)
    (get : (pair e x (k+n) j)[i]?=some y) :
    (rounds e e.lane x k k n)[62*(j-k)+i]?=some y := by
  induction n generalizing k with
  | zero =>
    obtain rfl : j=k := by omega
    simpa only [pair,Nat.add_zero,if_true,Nat.sub_self,Nat.mul_zero,Nat.zero_add,rounds] using get
  | succ n ih =>
    rw [rounds]
    have len : (lower e e.lane x k k ++ upper e e.lane x k k).length=62 := by
      simp only [lower,upper,give,sums,scores,products,only,if_pos rfl]
      rfl
    rcases le.eq_or_lt with rfl|less
    · rw [pair,if_neg (by omega)] at get
      rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
      exact get
    rw [List.getElem?_append_right (by omega),len,
      show 62*(j-k)+i-62=62*(j-(k+1))+i by omega]
    apply ih (k:=k+1) less (by omega)
    rwa [show k+1+n=k+(n+1) by omega]

theorem in_pair {y : Entry Location} (le : j≤n) (get : (pair e x n j)[i]?=some y) :
    (visit e e.lane x 0 0 n)[40+62*j+i]?=some y := by
  have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
    simp only [initialScores,nextScores,give,scores,products,only,if_pos rfl]
    rfl
  rw [visit,List.getElem?_append_right (by omega),len,show 40+62*j+i-40=62*(j-0)+i by omega]
  apply round_at (Nat.zero_le _) (by omega)
  simpa using get

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.in_pair
