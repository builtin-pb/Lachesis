import Kernels.DeepSeekRouter.Cluster.Remote
import Kernels.DeepSeekRouter.Cluster.Discard

/-! # Eight conditional reads

The conditions are tests on the token count, independent of the expert
or its multiplicity. Skipped ranks contribute zero.
The first read takes 23 instructions. Each later one takes another to
read the thread index again. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

private theorem mapped_limit {r : Nat} (hr : r < 8) :
    mapped r < 134217728 := by unfold mapped; omega

private theorem address_limit {r x : Nat} (hr : r < 8) (hx : x < 256) :
    remote .hist r + 4*x < 2^64 := by
  rw [genericAddress]
  have := mapped_limit hr
  unfold sharedGeneric
  omega

private theorem cases8 {r : Nat} (hr : r < 8) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1050000 in
theorem peer (H : History g S A B) (ht : t.1.val = 1) {r : Nat} (hr : r < 8)
    (p : Segment T i i (localAt r) 4 2 b [])
    (low : Segment.Below (575+22*r-min r 1) b)
    (b0 : b.lookup 0 = some (tid t)) (b2 : b.lookup 2 = some 8) (b6 : b.lookup 6 = some (tid t))
    (b24 : b.lookup 24 = some (rows A.ℓ)) :
    ∃ w : Word, Peer A.ℓ t r (Follows (S := S) t.1 allow) w ∧
      Segment T i (movePast A.ℓ i r) (localAt (r+1)) 4 2
        ((histReg r,obtained A.ℓ r w)::b) (remoteRead t A.ℓ i r w) := by
  have h := text H ht
  have hu := (limits H ht).2
  have lx := localInRange H ht
  have test := rowsTest H hr
  let dest := r
  let base := window t + 1152
  let peerBase := mapped dest
  have ly : peerBase < 134217728 := mapped_limit hr
  have lt : remote .hist dest + 4*tid t < 2^64 := address_limit hr hu
  have mul : AluOp.apply (.mulLo 64) [8,16777216] = 134217728 := by rw [a_mul]; norm_num
  have convert := localGenericAddress ((Nat.le_add_right _ _).trans_lt lx)
  have route := mapa H ht hr
  have mem := remote_word H ht hr hu
  have cvt : AluOp.apply (.cvt 64 32 false) [base] = base := by
    rw [a_cvt]; unfold base; omega
  have sub : AluOp.apply (.sub 64) [base,window t+0] = 1152 := by
    rw [a_sub_nat (by unfold base; omega) (by unfold base; omega)]
    unfold base; omega
  have plus : AluOp.apply (.add 64) [base,0] = base :=
    Nat.mod_eq_of_lt (by unfold base; omega)
  have div : AluOp.apply (.div 64 false) [base,1] = base := by
    rw [a_div_nat (by unfold base; omega) (by decide),Nat.div_one]
  have unchanged : AluOp.apply (.sub 64) [peerBase,0] = peerBase :=
    a_sub_nat (Nat.zero_le _) (by omega)
  have size : AluOp.apply (.mulWide 32 false) [tid t,4] = 4*tid t := by
    rw [a_wide (by omega) (by decide),Nat.mul_comm]
  have again (x y v w : Nat) :
      vals (window t) ((x+1,v)::(y+1,w)::b) [.reg 0] = some [tid t] := by
    simp [vals,opd,List.lookup_cons,b0]
  rcases cases8 hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have p := p.alu (ns := [rows A.ℓ,8*dest+1]) (w := ind (rows A.ℓ ≤ 8*dest))
      h rfl rfl (by simp only [vals,opd,b24]; rfl) rfl rfl test
    have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    by_cases skip : rows A.ℓ ≤ 8*dest
    · have p := p.branch h rfl rfl (congrArg some (ind_one skip))
      refine ⟨⟨.num 0,0⟩,fun e => (Nat.not_lt_of_ge skip e).elim,?_⟩
      unfold dest at skip
      simp only [movePast,obtained,remoteRead,skip,ite_true]
      exact p.discard 1 low rfl rfl
    have p := p.next h rfl rfl (congrArg some (ind_zero skip))
    try have p := p.alu (ns := [tid t]) (w := tid t) h rfl rfl (again _ _ _ _) rfl rfl rfl
    have p := p.alu (ns := [base]) (w := base) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [base]) (w := base) h rfl rfl rfl rfl rfl
      cvt
    have p := p.alu (ns := [base,window t+0]) (w := 1152) h rfl rfl rfl rfl rfl
      sub
    have p := p.alu (ns := [1152,16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [1152,window t+1099511627776]) (w := base + sharedGeneric)
      h rfl rfl rfl rfl rfl convert
    have p := p.alu (ns := [base+sharedGeneric,2^64-1,1]) (w := base+sharedGeneric)
      h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [8,16777216]) (w := 134217728)
      h rfl rfl (by simp [vals,opd,List.lookup_cons,b2]) rfl rfl mul
    have p := p.alu (ns := [base+sharedGeneric,sharedGeneric]) (w := base)
      h rfl rfl rfl rfl rfl (convertIn lx)
    have p := p.alu (ns := [base,134217728]) (w := 1) h rfl rfl rfl rfl rfl
      (withinCluster lx)
    have p := p.alu (ns := [base,0]) (w := base) h rfl rfl rfl rfl rfl
      plus
    have p := p.alu (ns := [base,1]) (w := base) h rfl rfl rfl rfl rfl
      div
    have p := p.map (v := base) (r := dest) (out := peerBase) h rfl rfl rfl route
    have p := p.alu (ns := [8,16777216]) (w := 134217728)
      h rfl rfl (by simp [vals,opd,List.lookup_cons,b2]) rfl rfl mul
    have p := p.alu (ns := [peerBase,0]) (w := peerBase) h rfl rfl rfl rfl rfl
      unchanged
    have p := p.alu (ns := [peerBase,134217728]) (w := 1) h rfl rfl rfl rfl rfl
      (withinCluster ly)
    have p := p.alu (ns := [peerBase,sharedGeneric]) (w := remote .hist dest)
      h rfl rfl rfl rfl rfl ((asGeneric ly).trans (genericAddress _).symm)
    have p := p.alu (ns := [remote .hist dest,2^64-1,1]) (w := remote .hist dest)
      h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [tid t,4]) (w := 4*tid t) h rfl rfl
      (by simp [vals,opd,List.lookup_cons,b6]) rfl rfl
      size
    have p := p.alu (ns := [remote .hist dest,4*tid t]) (w := remote .hist dest+4*tid t)
      h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt lt)
    obtain ⟨w,good,p⟩ := p.word h rfl rfl (congrArg some (noDisplacement lt)) mem
    refine ⟨w,fun _ => good,?_⟩
    unfold dest at skip
    simp only [movePast,obtained,remoteRead,skip,ite_false]
    first | exact p.discard 21 low rfl rfl | exact p.discard 22 low rfl rfl

end Lachesis.Router.Cluster
