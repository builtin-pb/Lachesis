import Kernels.MoeDispatch.Choice.Times
import Kernels.MoeDispatch.Observed

/-! # The input of an offer

Every lane with an ID reads it strictly before any of its offers.
For the remaining lanes in the warp the program supplies the sentinel.
-/

namespace Lachesis.Dispatch
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u m i k : Nat} {e : H.E} {x : Ev Location}

def Send.idValue (C : Calls) (j r z u : Nat) : Nat :=
  ((List.range 4).map fun b => (C.data (localMem j r 2) (32*z+4*u+b)).val * 256^b).sum

private theorem word_lt (b : Nat → Fin 256) (n : Nat) :
    ((List.range n).map fun i => (b i).val * 256^i).sum < 256^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,pow_succ']
    have le := Nat.mul_le_mul_right (256^n) (show (b n).val ≤ 255 by omega)
    omega

theorem Send.idValue_lt : idValue C j r z u < 2^32 :=
  word_lt (fun i => C.data (localMem j r 2) (32*z+4*u+i)) 4

theorem Send.owner_id : owner C j r z u =
    if active (idValue C j r z u) then some (rank (idValue C j r z u)) else none := by
  change (if idValue C j r z u < 256 then some (idValue C j r z u / 32) else none) = _
  simp only [rank,active,Nat.mod_eq_of_lt idValue_lt]
  split <;> simp_all

def History.IDReads (H : History S C) : Prop :=
  ∀ (t : S.Thread), t.1.val/8%6 = 1 → C.rows (t.1.val/48) (t.1.val%8) ≠ 0 → t.2.2.val < 8 →
    ∀ {i e v}, H.X.ev e = .own t (t,i) 0
      (.acc ⟨heapBytes t.1.val 10 (32*t.2.1.val+4*t.2.2.val) 4,.read .weak .ret v⟩) →
      v = .num (idValue C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val)

theorem Send.Plan.id_step (p : Plan P j r n z u) (hn : n ≠ 0) (hu : u < 8) :
    P.recd (rowAt t.1.val n+2+11) =
      readVec (heapVec t.1.val 10 (32*z+4*u) 4 1) .weak p.a.lane.id.told := by
  refine (p.walk.path.record ?_).2.2
  apply p.row_mem hn
  rw [Lane.records,ite_eq_left (by omega : u < 32),idRead,ite_eq_left hu]
  exact List.mem_append_left _ (List.mem_append_left _ (.head _))

theorem History.Sends.expert_value (D : H.Sends) (ids : H.IDReads) (hk : t.1.val/8%6 = 1)
    (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (hu : t.2.2.val < 8)
    (ev : H.X.ev e = .own t (t,i) k x) (lt : rowAt t.1.val (C.rows (t.1.val/48) (t.1.val%8))+2+11 < i) :
    (D.plan t hk).a.lane.expert t.2.2.val =
      idValue C (t.1.val/48) (t.1.val%8) t.2.1.val t.2.2.val := by
  obtain ⟨a,ha⟩ := (D.path t).earlier (D.aligned t hk) ev
    ((D.plan t hk).id_step hn hu) (b:=0)
    (y:=.acc ⟨heapBytes t.1.val 10 (32*t.2.1.val+4*t.2.2.val) 4,
      .read .weak .ret ((D.plan t hk).a.lane.id.told.own 0)⟩) ⟨0,rfl⟩ (.inl lt)
  rw [Lane.expert,idWord,ite_eq_left hu,AllReduce.VectorRead.get,AllReduce.reply,
    ids t hk hn hu ha,Val.loaded,Nat.mod_eq_of_lt idValue_lt]

end Lachesis.Dispatch
