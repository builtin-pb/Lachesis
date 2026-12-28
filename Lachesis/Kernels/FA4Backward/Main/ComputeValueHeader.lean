import Kernels.FA4Backward.Main.ComputeValueClosing
import Kernels.FA4Backward.Main.ComputeValueLocal
import Kernels.FA4Backward.Main.PulseCompute

/-! # Acquiring the score, dP, dQ and dK/dV results

A receiving transfer covers every committed body before the advertised
point. This includes the non-final chunks and earlier tiles. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer
open Load (statBook stat_exact)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x : Nat} {a e : H.E}
  {op : AsyncOp} {r c d : Nat} {product : Product t}

structure Header (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t u : S.Thread) (n k : Nat) : Prop where
  ready : ∃ p i z g, Report D H pos t u p i z ∧
    site D t k < sendAt D t p i 0 ∧ z < g ∧ g < n ∧
    (actions D u)[g]? = some Issuer.after

theorem Header.sent (head : Header D H pos t u n k) :
    ∃ p i, H.Present t (pos t (sendAt D t p i 0)) ∧ site D t k < sendAt D t p i 0 := by
  obtain ⟨_,_,_,_,given,lt,_⟩ := head.ready
  exact ⟨_,_,given.sent,lt⟩

theorem Header.used (head : Header D H pos t u n k)
    (path : Load.Evidence D H pos)
    (source : Product.Work H t (pos t (site D t m)) product.x.issue a)
    (plain : H.X.obj a = false)
    (memory : ∃ l, H.X.In a l ∧ H.X.space l = .tmem) (le : m ≤ k)
    (dest : Data D H pos c r d e u n op) : H.X.BaseCause a e := by
  obtain ⟨_,_,_,_,given,lt,lo,hi,hit⟩ := head.ready
  obtain ⟨_,after⟩ := fence path dest.active dest.here hi hit
  have reported := given.ordered path source rfl plain
    (lt_of_le_of_lt (by unfold site; omega) lt) memory after lo
  obtain ⟨o,issued,effect⟩ := dest.work
  exact from_report reported after issued ((path.emb dest.active).mono hi)
    dest.label.after.2.2.2 ⟨dest.payload.1.1,effect⟩

theorem paired_work (D : Setup S) (even : block t%2 = 0)
    (rank : block u = block t+j) (hj : j < 2) : work D t = work D u := by
  have eq := (Load.peer_indices D even rank hj).2.2.2
  rw [work,work,firstTile,firstTile,eq]

def releaseIndex (D : Setup S) (t : S.Thread) (i x : Nat) :=
  (statBook D t).baseAt i + if x=0 then 2 else (Compute.probabilities D t i).length+2

theorem stat_header (path : Load.Evidence D H pos)
    (ht : Selected D t) (hu : Active D u)
    (rank : block u = block t+j) (hj : j < 2)
    (wu : 4 ≤ warp u ∧ warp u < 12) (hi : i < work D u)
    (past : H.Present u (pos u n))
    (late : releaseIndex D u i x < n) :
    Header D H pos t u n (if x=0 then scoreAt i 7 else gvAt i 7) := by
  have turn := hi.trans_eq (paired_work D ht.even rank hj).symm
  unfold releaseIndex at late
  split
  · next yes =>
    rw [ite_eq_left yes] at late
    refine ⟨64,i,sAt D u (i+1),_,?_,(ht.score_end turn).1,?_,late,
      (stat_exact D wu).get (i:=i) (x:=2) hi rfl⟩
    · exact report path ht hu rank hj past
        (ticket64 ht.active ⟨ht.role,ht.even⟩ ht.elect turn hj) (by decide)
        (ht.score_end turn).2 (s_test wu hi) (by simp [sAt]; omega)
    simp [sAt]
  next no =>
    rw [ite_eq_right no] at late
    refine ⟨80,i,dpAt D u (i+1),_,?_,(ht.gv_end turn).1,?_,late,?_⟩
    · exact report path ht hu rank hj past
        (ticket80 ht.active ⟨ht.role,ht.even⟩ ht.elect turn hj) (by decide)
        (ht.gv_end turn).2 (dp_test wu hi) (by simp [dpAt]; omega)
    · simp [dpAt]
    apply (stat_exact D wu).get (show i < (statBook D u).count from hi)
    change (Compute.iteration D u i)[_]? = _
    unfold Compute.iteration
    iterate 4 apply Load.Feed.prior_get
    apply Load.Feed.follow_get
    rfl

theorem read_ready (D : Setup S) (u : S.Thread) (i x g : Nat) :
    releaseIndex D u i x < readAt D u i x g := by
  unfold releaseIndex readAt Compute.Transfer.dStart
  by_cases hg : g=0
  · simp [hg] <;> split <;> omega
  simp [hg,Compute.lowActs,Compute.a2375] <;> split <;> omega

theorem write_ready (D : Setup S) (u : S.Thread) (i x : Nat) {g : Nat} (hg : g < 2) :
    releaseIndex D u i x < writeAt D u i x g :=
  lt_of_lt_of_le (read_ready D u i x g) (by
    unfold readAt writeAt
    split_ifs <;> omega)

theorem query_header (path : Load.Evidence D H pos)
    (ht : Selected D t) (hu : Active D u)
    (rank : block u = block t+j) (hj : j < 2)
    (wu : warp u < 4) (hi : i < work D u)
    (past : H.Present u (pos u n)) (late : (reduceBook D u).baseAt i+1 < n) :
    Header D H pos t u n (dqAt D t i 1 7) := by
  have turn := hi.trans_eq (paired_work D ht.even rank hj).symm
  exact ⟨144,i,_,_,reportQ path ht hu wu rank hj past turn (lt_trans (Nat.lt_succ_self _) late),
    (ht.query_end turn).1,Nat.lt_succ_self _,late,(reduce_exact D wu).get (i:=i) (x:=1) hi rfl⟩

open Final in
theorem final_header (path : Load.Evidence D H pos)
    (ht : Selected D t) (hu : Active D u)
    (rank : block u = block t+j) (hj : j < 2)
    (wu : 4 ≤ warp u ∧ warp u < 12) (z : Grad) (s : Nat)
    (past : H.Present u (pos u ((statBook D u).baseAt (work D u)+atBurst D u z s))) :
    Header D H pos t u ((statBook D u).baseAt (work D u)+atBurst D u z s)
      (if z=.v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7) := by
  obtain ⟨seen,after⟩ := Final.location D wu z
  have ready : Final.waitAt D u z+1 < (statBook D u).baseAt (work D u)+atBurst D u z s := by
    unfold Final.waitAt
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (burst_past D u z s) _
  by_cases v : z=.v
  · simp only [ite_eq_left v] at seen ⊢
    exact ⟨112,0,_,_,report path ht hu rank hj past
      (ticket112 ht.active ⟨ht.role,ht.even⟩ ht.elect hj) (by decide)
      ht.value_end.2 seen (by omega),ht.value_end.1,by omega,ready,after⟩
  simp only [ite_eq_right v] at seen ⊢
  exact ⟨120,0,_,_,report path ht hu rank hj past
    (ticket120 ht.active ⟨ht.role,ht.even⟩ ht.elect hj) (by decide)
    ht.key_end.2 seen (by omega),ht.key_end.1,by omega,ready,after⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Header.used
#print axioms Lachesis.Backward.Main.Tensor.stat_header
#print axioms Lachesis.Backward.Main.Tensor.final_header
