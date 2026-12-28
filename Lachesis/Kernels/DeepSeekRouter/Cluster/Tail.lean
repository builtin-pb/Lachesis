import Kernels.DeepSeekRouter.Cluster.PadWords
import Kernels.DeepSeekRouter.Cluster.PadFacts
import Kernels.DeepSeekRouter.Cluster.Frame

/-! # The one, two, or three final scalar stores

The residual count at 1470 is below four. This bypasses all stores
in the 16-word, 8-word and 4-word paths. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

theorem padEq {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    AluOp.apply (.setp .eq 32 true) [a,b] = ind (a = b) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small ha,toInt_small hb,ind]

def padRegs (b : Regs) (p hi : Nat) := [(974,p),(973,hi)] ++ b

set_option maxRecDepth 4200 in
set_option maxHeartbeats 215000 in
private theorem lastWords (H : History g S A B) (ht : t.1.val = 1)
    (start count j p hi : Nat)
    (low : Segment.Below 969 b) (base : b.lookup 18 = some (Arr.tokenAt.addr A.ℓ))
    (bound : hi ≤ capacity A.ℓ * tile A.ℓ) (lt : p < hi) (short : hi-p < 4)
    (q : Segment T i (i+20) 1538 11 3 ((1124,hi-p)::(974,p)::b) []) :
    ∃ k zs, Pads j p hi zs ∧ k ≤ i+33 ∧ Segment T i k 1551 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  have top := bound.trans (padLimit H.contract)
  let n := hi-p
  have hn : n < 4 := short
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ]) (w := Arr.tokenAt.addr A.ℓ) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,base]) rfl rfl rfl
  have q := q.alu (ns := [p,4]) (w := 4*p) h rfl rfl rfl rfl rfl (timesFour (by omega))
  have q := q.alu (ns := [Arr.tokenAt.addr A.ℓ,4*p]) (w := cursor A.ℓ p) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (cursor_lt H t (p := p) (by omega)))
  have q := q.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have q := q.padOne H ht p 0 rfl rfl rfl rfl (by omega)
  have q := q.alu (ns := [n,1]) (w := ind (n = 1)) h rfl rfl rfl rfl rfl
    (padEq (by omega) (by decide))
  by_cases one : n = 1
  · have q := q.branch h rfl rfl (congrArg some (ind_one one))
    refine ⟨i+27,[(i+24,.padding j p 1)],?_,by omega,q.frame [] 7 low rfl rfl trivial⟩
    rw [show hi = p+1 by unfold n at one; omega]
    exact .cons _ (.inl rfl) (.nil _)
  have q := q.next h rfl rfl (congrArg some (ind_zero one))
  have q := q.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have q := q.padOne H ht p 1 rfl rfl rfl rfl (by unfold n at one; omega)
  have q := q.alu (ns := [n,2]) (w := ind (n = 2)) h rfl rfl rfl rfl rfl
    (padEq (by omega) (by decide))
  by_cases two : n = 2
  · have q := q.branch h rfl rfl (congrArg some (ind_one two))
    refine ⟨i+31,[(i+24,.padding j p 1),(i+28,.padding j (p+1) 1)],?_,by omega,q.frame [] 9 low rfl rfl trivial⟩
    rw [show hi = p+2 by unfold n at two; omega]
    exact .cons _ (.inl rfl) (.cons _ (.inl rfl) (.nil _))
  have q := q.next h rfl rfl (congrArg some (ind_zero two))
  have q := q.alu (ns := [0xffffffff]) (w := 0xffffffff) h rfl rfl rfl rfl rfl rfl
  have q := q.padOne H ht p 2 rfl rfl rfl rfl (by unfold n at one two; omega)
  refine ⟨i+33,[(i+24,.padding j p 1),(i+28,.padding j (p+1) 1),(i+32,.padding j (p+2) 1)],
    ?_,by omega,q.frame [] 10 low rfl rfl trivial⟩
  rw [show hi = p+3 by unfold n at one two; omega]
  exact .cons _ (.inl rfl) (.cons _ (.inl rfl) (.cons _ (.inl rfl) (.nil _)))

private theorem tiny {n : Nat} (lo : 0 < n) (hi : n < 4) :
    AluOp.apply (.setp .eq 32 true) [n,0] = 0 ∧
    AluOp.apply (.and 32) [n,7] = n ∧ AluOp.apply (.setp .lt 32 false) [n,8] = 1 ∧
    AluOp.apply (.and 32) [n,3] = n ∧ AluOp.apply (.setp .lt 32 false) [n,4] = 1 := by
  interval_cases n <;> decide

private theorem low15 (n : Nat) (hn : n < 4) :
    AluOp.apply (.and 32) [n,15] = n := by interval_cases n <;> decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 220000 in
private theorem skipLong (H : History g S A B) (ht : t.1.val = 1) {n p : Nat}
    (low : Segment.Below 969 b) (lo : 0 < n) (hi : n < 4)
    (q : Segment T i (i+6) 1502 11 3 ((1104,n)::(974,p)::b) []) :
    Segment T i (i+20) 1538 11 3 ((1124,n)::(974,p)::b) [] := by
  have h := text H ht
  obtain ⟨ne,mask7,lt8,mask3,lt4⟩ := tiny lo hi
  have q := q.alu (ns := [n,15]) (w := n) h rfl rfl rfl rfl rfl (low15 _ hi)
  have q := q.alu (ns := [n,0]) (w := 0) h rfl rfl rfl rfl rfl ne
  have q := q.next h rfl rfl rfl
  have q := q.alu (ns := [n,7]) (w := n) h rfl rfl rfl rfl rfl mask7
  have q := q.alu (ns := [n,15]) (w := n) h rfl rfl rfl rfl rfl (low15 _ hi)
  have q := q.alu (ns := [n,8]) (w := 1) h rfl rfl rfl rfl rfl lt8
  have q := q.branch h rfl rfl rfl
  have q := q.alu (ns := [n,0]) (w := 0) h rfl rfl rfl rfl rfl ne
  have q := q.next h rfl rfl rfl
  have q := q.alu (ns := [n,3]) (w := n) h rfl rfl rfl rfl rfl mask3
  have q := q.alu (ns := [n,4]) (w := 1) h rfl rfl rfl rfl rfl lt4
  have q := q.branch h rfl rfl rfl
  have q := q.alu (ns := [n,0]) (w := 0) h rfl rfl rfl rfl rfl ne
  have q := q.next h rfl rfl rfl
  exact q.frame [(1124,n),(974,p)] 11 low rfl rfl ⟨rfl,rfl,trivial⟩

set_option maxRecDepth 2400 in
set_option maxHeartbeats 215000 in
private theorem skipSixteen (H : History g S A B) (ht : t.1.val = 1)
    (p hi : Nat) (low : Segment.Below 969 b) (lt : p < hi) (short : hi-p < 4)
    (q : Segment T i (i+3) 1473 11 3
      ((1104,hi-p)::(974,p)::(973,hi)::b) []) :
    Segment T i (i+6) 1502 11 3 ((1104,hi-p)::(974,p)::b) [] := by
  have h := text H ht
  let diff := ofInt 32 ((p : Int)-hi)
  have q := q.alu (ns := [p,hi]) (w := diff) h rfl rfl rfl rfl rfl rfl
  have q := q.alu (ns := [diff,4294967280]) (w := 1)
    h rfl rfl rfl rfl rfl (residual lt short)
  have q := q.branch h rfl rfl rfl
  exact q.frame [(1104,hi-p),(974,p)] 5 low rfl rfl ⟨rfl,rfl,trivial⟩

set_option maxRecDepth 4200 in
set_option maxHeartbeats 215000 in
theorem tail (H : History g S A B) (ht : t.1.val = 1)
    (start count j p hi : Nat)
    (low : Segment.Below 969 b) (base : b.lookup 18 = some (Arr.tokenAt.addr A.ℓ))
    (bound : hi ≤ capacity A.ℓ * tile A.ℓ) (ok : p ≤ hi) (short : hi-p < 4)
    (q : Segment T i i 1470 11 3 (padRegs b p hi) []) :
    ∃ k zs, Pads j p hi zs ∧ k ≤ i+33 ∧ Segment T i k 1551 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  have top := bound.trans (padLimit H.contract)
  have q := q.alu (ns := [p,hi]) (w := ind (hi ≤ p)) h rfl rfl rfl rfl rfl
    (padGe (by omega) (by omega))
  by_cases done : hi ≤ p
  · have q := q.branch h rfl rfl (congrArg some (ind_one done))
    refine ⟨i+2,[],?_,by omega,q.frame [] 3 low rfl rfl trivial⟩
    rw [le_antisymm ok done]
    exact .nil _
  have lt := Nat.lt_of_not_ge done
  have q := q.next h rfl rfl (congrArg some (ind_zero done))
  have q := q.alu (ns := [hi,p]) (w := hi-p) h rfl rfl rfl rfl rfl (a_sub_nat ok (by omega))
  have first := q.frame [(1104,hi-p),(974,p),(973,hi)] 4
    low rfl rfl ⟨rfl,rfl,rfl,trivial⟩
  have nxt := skipSixteen H ht p hi low lt short first
  have rest := skipLong H ht low (Nat.sub_pos_of_lt lt) short nxt
  exact lastWords H ht start count j p hi low base bound lt short rest

end Lachesis.Router.Cluster
