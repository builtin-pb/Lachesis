import Kernels.SparseAttention.MmaLoop
import Kernels.SparseAttention.Input

/-! # One election, many rows -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

namespace Tree

def issueRow (k : KLaunch) (c r p I : Nat) (q : Tree) : Tree :=
  length k r <| queryStage k c r ((I+1)%3) p <| turns c p q I 0 (tiles k r)

def issueRows (k : KLaunch) (c : Nat) : Nat → Nat → Nat → List Nat → Tree
  | _,_,_,[] => exit
  | r,p,I,raw::xs =>
    issueRow k c r p I <| response c p 256 raw <|
      issueRows k c ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) xs
end Tree

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m p I r : Nat} {q : Tree}

theorem issueRow (h : Setup k d) (hr : r < rows k) (hi : I+tiles k r < 2^28)
    (cont : Walk (env k d t) n 2809 m ((2736,p%2)::(2821,I+tiles k r)::base k) q) :
    Walk (env k d t) (n+6951) 2468 m (row k r p I) (Tree.issueRow k t.1 r p I q) := by
  have T := h.ofText t
  have ha := h.area .len
  simp only [Arr.size] at ha
  have hl : Arr.len.addr k + 4*r < 2^64 := by omega
  have nz : AluOp.apply (.setp .eq 64 false) [Arr.len.addr k,0] = 0 := by
    rw [a_eq, Nat.mod_eq_of_lt (by omega : Arr.len.addr k < 2^64)]
    exact ind_zero h.host.lengths
  have hb : I+1 < 2^32 := by omega
  refine Go.alu T rfl rfl rfl rfl rfl nz ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.past T rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt hl)) ?_
  refine length h hr rfl rfl ?_ ?_
  · change some (ofInt 64 (((Arr.len.addr k + 4*r : Nat) : ℤ) + 0)) = _
    rw [add_zero, ofInt_nat hl]
  refine Go.alu T rfl rfl rfl rfl rfl (h.add63 hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_sign hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_add hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_shr hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_max hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt hb)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (div3 hb) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mod3 hb) ?_
  have lim := h.tiles_le hr
  have tail := turns (j := 0) h hi (Nat.zero_add _) lim (Nat.zero_le _) cont
  refine Go.sel ?_ ((queryStage h hr (Nat.mod_lt (I+1) (by decide)) tail).mono (by omega))
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem issueRows (h : Setup k d) {xs : List Nat} (jobs : Jobs k r xs)
    (hr : r < rows k) (hi : I+32*xs.length < 2^28) :
    Walk (env k d t) (6969*xs.length+2) 2468 m (row k r p I)
      (Tree.issueRows k t.1 r p I xs) := by
  induction jobs generalizing p I with
  | @stop r raw _ ans =>
    have room : I+tiles k r < 2^28 := by
      have := h.tiles_le hr
      simp only [List.length_cons,List.length_nil] at hi; omega
    rw [Tree.issueRows,ans]
    refine issueRow h hr room (responseMma h ans (low rfl) ?_)
    exact exit h (n := 0) rfl rfl
  | @next r raw j rest _ ans valid _ ih =>
    rw [List.length_cons] at hi
    have := h.tiles_le hr
    rw [Tree.issueRows,ans,List.length_cons,
      show 6969*(rest.length+1)+2 = 6969*rest.length+2+18+6951 by omega]
    refine issueRow h hr (by omega) (responseMma h ans (low rfl) ?_)
    refine Go.sel ?_ (ih (p := p+1) (I := I+tiles k r) valid (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
