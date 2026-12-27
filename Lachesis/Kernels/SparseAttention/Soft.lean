import Kernels.SparseAttention.SoftLoop
import Kernels.SparseAttention.Dispatch

/-! # One bounded tree for any lane of the launch -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {xs : List Nat}

namespace Tree

def softRows (t : Thread k) : Nat → Nat → Nat → List Nat → Tree
  | _,_,_,[] => softExit t
  | r,p,I,raw::xs =>
    softRow t r p I <| response t.1 p t.2 raw <|
      softRows t ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) xs

def soft (t : Thread k) (xs : List Nat) : Tree := param k 72 8 (softRows t t.1 0 0 xs)

def program (t : Thread k) (xs : List Nat) : Tree :=
  prologue t (dispatch t xs (soft t xs))

end Tree

namespace Walk

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option pp.maxSteps 165

variable {m r p I : Nat}

theorem softRows (h : Setup k d) (hw : wp t < 4) (jobs : Jobs k r xs)
    (hr : r < rows k) (hi : I+32*xs.length < 2^28) :
    Walk (env k d t) (31006*xs.length+9) 151 m
      (row t r p I) (Tree.softRows t r p I xs) := by
  induction jobs generalizing I m p with
  | @stop r raw _ ans =>
    have room : I+tiles k r < 2^28 := by
      have := h.tiles_le hr
      simp only [List.length_cons,List.length_nil] at hi; omega
    rw [Tree.softRows,ans]
    refine softRow h hw hr room fun m' => ?_
    refine responseSoftmax h ans (low rfl) ?_
    exact softExit h (n := 0) rfl
  | @next r raw j rest _ ans valid _ ih =>
    rw [List.length_cons] at hi
    have := h.tiles_le hr
    rw [Tree.softRows,ans,List.length_cons,
      show 31006*(rest.length+1)+9 = 31006*rest.length+9+18+30988 by omega]
    refine softRow h hw hr (by omega) fun m' => ?_
    refine responseSoftmax h ans (low rfl) ?_
    refine Go.sel ?_ (ih (p := p+1) (I := I+tiles k r) valid (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem soft (h : Setup k d) (hw : wp t < 4) (jobs : Jobs k t.1 xs) (hi : 32*xs.length < 2^28) :
    Walk (env k d t) (31006*xs.length+30) 130 m (common t) (Tree.soft t xs) :=
  softStart h hw (softRows h hw jobs (h.cta t) (by omega))

theorem kernel (h : Setup k d) (jobs : Jobs k t.1 xs) (hi : 32*xs.length < 2^28) :
    Tree.Follows (env k d t) (37975*xs.length+230) (env k d t).start (Tree.program t xs) := by
  rw [show 37975*xs.length+230 = 31006*xs.length+30+6969*xs.length+200 by omega]
  exact program h jobs hi (fun hw => soft h hw jobs hi)

#print axioms kernel
end Walk
end Lachesis.SparseAttention
