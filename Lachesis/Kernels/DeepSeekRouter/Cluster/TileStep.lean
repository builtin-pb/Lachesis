import Kernels.DeepSeekRouter.Cluster.Peel
import Kernels.DeepSeekRouter.Cluster.TileCover

/-! # One iteration over the tiles belonging to one expert -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat} {b : Regs}

structure TileFrame (t : S.Thread) (k : KLaunch) (start count j : Nat) (b : Regs) : Prop where
  low : Segment.Below 969 b
  base : b.lookup 18 = some (Arr.tokenAt.addr k)
  log : b.lookup 26 = some (field k 104 4)
  batch : b.lookup 39 = some (Arr.batch.addr k)
  limit : b.lookup 40 = some (Arr.limit.addr k)
  startReg : b.lookup 843 = some start
  cursor : b.lookup 851 = some j
  tidReg : b.lookup 855 = some (tid t)
  endReg : b.lookup 968 = some (start*tile k+count)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem oneTile (H : History g S A B) (ht : t.1.val = 1) (start count j : Nat)
    (known : TileFrame t A.ℓ start count j b) (hc : count ≤ 2048)
    (room : start+j < capacity A.ℓ) (active : j*tile A.ℓ < count)
    (q : Segment T i i 1261 11 3 b []) :
    ∃ k zs, Covers A.ℓ start count (· = j) zs ∧ k ≤ i+3000 ∧
      Segment T i k 1551 11 3 b (emit t A.ℓ start count zs) := by
  have h := text H ht
  let z := start+j
  let hi := tileHi A.ℓ start j
  let last := start*tile A.ℓ + count
  let stop := tileStop A.ℓ start count j
  obtain ⟨lz,lz',endBound⟩ := batchSafe H.contract room
  have eh : hi < 2^31 := by
    have := endBound.trans (padLimit H.contract)
    unfold hi tileHi
    omega
  have el : last < 2^31 := allSafe H.contract (by omega) hc
  have q := q.alu (ns := [j,start]) (w := z) h rfl rfl
    (by simp [vals,opd,known.cursor,known.startReg]) rfl rfl (by rw [a_add]; unfold z; omega)
  have q := q.alu (ns := [z,4]) (w := 4*z) h rfl rfl rfl rfl rfl (timesFour lz)
  have q := q.alu (ns := [Arr.batch.addr A.ℓ,4*z]) (w := Arr.batch.addr A.ℓ + 4*z)
    h rfl rfl (by simp [vals,opd,List.lookup_cons,known.batch]) rfl rfl
    (Nat.mod_eq_of_lt (word_addr t H .batch (idx := z) rfl room))
  have q := q.array H ht .batch z (tid t) rfl rfl (.inr rfl) rfl room rfl
    (by simp [List.lookup_cons,known.tidReg])
  have q := q.alu (ns := [z,1]) (w := z+1) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by unfold z; omega))
  have q := q.alu (ns := [z+1,field A.ℓ 104 4]) (w := hi) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,known.log]) rfl rfl
    ((shift H.contract).trans (Nat.mod_eq_of_lt (show hi < 2^32 by omega)))
  have q := q.alu (ns := [hi,last]) (w := stop) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,known.endReg,last]) rfl rfl (min32 true eh el)
  have q := q.alu (ns := [Arr.limit.addr A.ℓ,4*z]) (w := Arr.limit.addr A.ℓ + 4*z)
    h rfl rfl (by simp [vals,opd,List.lookup_cons,known.limit]) rfl rfl
    (Nat.mod_eq_of_lt (word_addr t H .limit (idx := z) rfl room))
  have q := q.array H ht .limit z stop rfl rfl (.inr rfl) rfl room rfl rfl
  have q := q.alu (ns := [last,hi]) (w := ind (hi ≤ last)) h rfl rfl
    (by simp [vals,opd,List.lookup_cons,known.endReg,last]) rfl rfl (padGe el eh)
  by_cases full : hi ≤ last
  · have eq : stop = hi := min_eq_left full
    have q := q.branch h rfl rfl (congrArg some (ind_one full))
    have v := q.frame [(974,hi),(973,hi)] 8 known.low rfl rfl ⟨congrArg some eq,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := aligned H ht start count j hi known.low known.base endBound le_rfl
      (by omega) v.resume
    have pads' : Pads j stop hi zs := by rw [eq]; exact pads
    exact ⟨k,(i+3,.batch j)::(i+8,.limit j)::zs,Covers.one pads',by omega,v.join w⟩
  · have lt : stop < hi := by change min hi last < hi; omega
    have q := q.next h rfl rfl (congrArg some (ind_zero full))
    have q := q.alu (ns := [stop]) (w := stop) h rfl rfl rfl rfl rfl rfl
    have v := q.frame [(977,stop),(973,hi)] 9 known.low rfl rfl ⟨rfl,rfl,trivial⟩
    obtain ⟨k,zs,pads,time,w⟩ := peel H ht start count j hi known.low known.base endBound lt v.resume
    have short : hi-stop ≤ 128 := by
      have := (tactic_bounds H.contract).2
      unfold hi stop tileStop tileHi
      rw [Nat.succ_mul,Nat.add_mul]
      omega
    exact ⟨k,(i+3,.batch j)::(i+8,.limit j)::zs,Covers.one pads,by omega,v.join w⟩

end Lachesis.Router.Cluster
