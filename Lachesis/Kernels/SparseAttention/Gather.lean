import Kernels.SparseAttention.GatherIssue
import Kernels.SparseAttention.GatherStart
import Kernels.SparseAttention.CancelReaders

/-! # The four gather warps, PCs 2152–2422

Only the elected lane issues copies. Its election is stable for this
warp and member mask, so its stage counter survives every row change.
All lanes meet at PC 2405 and read the next scheduler response.
-/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I : Nat} {q : Tree}

namespace Tree

def gElect (t : Thread k) (u r p I : Nat) (q : Tree) : Tree :=
  let done := barWarp t 2405 q
  elect t 2174 (if elected t then gIssue k t.1 r p I u done else done)

def gRows (t : Thread k) (u : Nat) : Nat → Nat → Nat → List Nat → Tree
  | _, _, _, [] => exit
  | r, p, I, raw::xs =>
    length k r <| gElect t u r p I <| response t.1 p t.2 raw <|
      gRows t u ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) xs

def g (t : Thread k) (xs : List Nat) : Tree :=
  gStart t (gRows t (wp t-4) t.1 0 0 xs)

end Tree

namespace Walk

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option pp.maxSteps 300

theorem gElect (h : Setup k d) (hu : u < 4) (hr : r < rows k) (hi : I+tiles k r < 2^28)
    (cont : Walk (env k d t) n 2406 (m+2)
      (Gather.after k u p (if elected t then I+tiles k r else 0)) q) :
    Walk (env k d t) (n+6108) 2171 m
      ((2509,count k r)::Gather.row k u r p (if elected t then I else 0))
      (Tree.gElect t u r p I q) := by
  have ht := h.ofText t
  dsimp only [Tree.gElect]
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine elect h rfl rfl rfl rfl ?_
  by_cases win : elected t
  · rw [ite_eq_left win] at cont
    simp only [ite_eq_left win]
    refine Go.aluYes ht rfl rfl rfl rfl rfl rfl rfl
      (show (if elected t then 1 else 0) ≠ 0 by rw [ite_eq_left win]; decide) ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.past ht rfl rfl rfl rfl ?_
    refine Go.sel ?_ (gIssue h hu hr hi (barWarp h rfl rfl cont))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · rw [ite_eq_right win] at cont
    simp only [ite_eq_right win]
    refine Go.aluNo ht rfl rfl rfl (show (if elected t then 1 else 0) = 0 from ite_eq_right win) ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken ht rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    refine Go.mono (Go.sel ?_ (barWarp h (pc := 2405) (m := m+1) rfl rfl cont)) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gRows (h : Setup k d) (hu : u < 4) {xs : List Nat} (jobs : Jobs k r xs)
    (hr : r < rows k) (hi : I+32*xs.length < 2^28) :
    Walk (env k d t) (6132*xs.length+2) 2165 m
      (Gather.row k u r p (if elected t then I else 0)) (Tree.gRows t u r p I xs) := by
  induction jobs generalizing I m p with
  | @stop r raw _ ans =>
    have room : I+tiles k r < 2^28 := by
      have := h.tiles_le hr
      simp only [List.length_cons,List.length_nil] at hi; omega
    rw [Tree.gRows,ans]
    refine gCount h hr (gElect h hu hr room ?_)
    refine responseGather h ans (low rfl) ?_
    exact exit h (n := 0) rfl rfl
  | @next r raw j rest _ ans valid _ ih =>
    rw [List.length_cons] at hi
    have := h.tiles_le hr
    have room : I+tiles k r < 2^28 := by omega
    rw [Tree.gRows,ans,List.length_cons,
      show 6132*(rest.length+1)+2 = 6132*rest.length+2+18+6108+6 by omega]
    refine gCount h hr (gElect h hu hr room ?_)
    refine responseGather h ans (low rfl) ?_
    exact ih (p := p+1) (I := I+tiles k r) valid (by omega)

theorem g (h : Setup k d) (hu : 4 ≤ wp t ∧ wp t < 8) {xs : List Nat}
    (jobs : Jobs k t.1 xs) (budget : 32*xs.length < 2^28) :
    Walk (env k d t) (6800*xs.length+15) 2152 m (common t) (Tree.g t xs) := by
  have bound : wp t-4 < 4 := by omega
  have walk := gRows (t := t) (p := 0) (I := 0) (m := m+1) h bound jobs (h.cta t) (by omega)
  rw [ite_self] at walk
  exact Go.mono (gStart h bound (by omega) walk) (by omega)

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.g
