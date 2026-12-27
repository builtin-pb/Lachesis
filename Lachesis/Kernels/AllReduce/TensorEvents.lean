import Kernels.AllReduce.TensorShape
import Kernels.AllReduce.Code

/-! # Tensor footprints and visibility between calls -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable {j r i m b o n : ℕ} {x : Arr} {e f : H.E}

/-- Common facts for an input read or an output store. -/
structure TensorAt (H : History S C) (j r : ℕ) (x : Arr) (o n : ℕ) (e : H.E) : Prop where
  thread : ∃ t : S.Thread, H.X.thOf e = some t ∧ t.1.val/16 = j ∧ t.1.val%8 = r ∧
    (t.1.val%16 < 8 → H.PastGrid e)
  size : o+n ≤ x.size (C.rows.getD j 0)
  fp : H.X.fp e = globalBytes (C.tensor j r x) o n
  address : H.X.address e = some (C.place (C.tensor j r x))
  generic : H.X.proxy e = .generic
  plain : H.X.Plain e

namespace TensorAt

theorem rank (a : H.TensorAt j r x o n e) : r < 8 := by
  obtain ⟨t,_,_,rfl,_⟩ := a.thread
  omega

theorem rows (a : H.TensorAt j r x o n e) : C.rows[j]? = some (C.rows.getD j 0) := by
  obtain ⟨t,_,rfl,_⟩ := a.thread
  exact H.contract.row_at t.1

theorem bounded (a : H.TensorAt j r x o n e) : j < C.rows.length :=
  List.getElem?_eq_some_iff.mp a.rows |>.choose

theorem memory (a : H.TensorAt j r x o n e) : 16 ≤ C.tensor j r x ∧ C.tensor j r x % 8 = r :=
  (H.contract.tensors _ a.bounded _ a.rank).1 x

theorem contains (a : H.TensorAt j r x o n e) (h : H.X.In e (byte m b)) :
    C.tensor j r x = m ∧ o ≤ b ∧ b < o+n := by
  rw [In,a.fp] at h
  obtain ⟨d,hd,eq⟩ := globalBytes.mem.mp h
  simp only [byte,Prod.mk.injEq,true_and,Loc.heap.injEq] at eq
  exact ⟨eq.1.symm,by omega,by omega⟩

theorem mem (a : H.TensorAt j r x o n e) (hm : C.tensor j r x = m)
    (hb : o ≤ b) (hb' : b < o+n) : H.X.In e (byte m b) := by
  rw [In,a.fp,hm,globalBytes.mem]
  exact ⟨b-o,by omega,by rw [Nat.add_sub_of_le hb]; rfl⟩

variable {q p n' : ℕ} {y : Arr}

theorem same_rank (a : H.TensorAt i q y p n' f) (d : H.TensorAt j r x o n e)
    (ha : H.X.In f (byte m b)) (hd : H.X.In e (byte m b)) : q = r := by
  rw [← a.memory.2,← d.memory.2,(a.contains ha).1,(d.contains hd).1]

theorem same_arr (a : H.TensorAt j r y p n' f) (d : H.TensorAt j r x o n e)
    (ha : H.X.In f (byte m b)) (hd : H.X.In e (byte m b)) : y = x :=
  (H.contract.tensors _ a.bounded _ a.rank).2 _ _ ((a.contains ha).1.trans (d.contains hd).1.symm)

theorem ordered (released : H.Released) (a : H.TensorAt i r y p n' f) (d : H.TensorAt j r x o n e)
    (ha : H.X.In f (byte m b)) (hd : H.X.In e (byte m b)) (lt : i < j) :
    H.X.Cause f e := by
  obtain ⟨t,ht,jt,rt,past⟩ := d.thread
  obtain ⟨s,hs,is,rs,_⟩ := a.thread
  left
  by_cases h : t.1.val%16 < 8
  · exact H.grid_proxy hs ht (past h) (by omega) (by omega) d.plain a.generic d.generic
      (by rw [a.address,d.address,(a.contains ha).1,(d.contains hd).1])
  exact H.norm_proxy released hs ht (by omega) (by omega) (by omega) d.plain a.generic d.generic

theorem earlier_exit (released : H.Released) (d : H.TensorAt j r x o n e)
    {t : S.Thread} (idx : t.1.val = norm i r) (lt : i < j) :
    ∃ q k f, H.X.ev f = .own t q k .exit := by
  obtain ⟨u,hu,ju,ru,past⟩ := d.thread
  have := d.rank
  unfold norm at idx
  by_cases h : u.1.val%16 < 8
  · exact H.grid_exit hu (past h) (by omega) (by omega)
  exact H.norm_exit released hu (by omega) (by omega) (by omega)

end TensorAt

theorem TensorRead.facts (h : H.TensorRead j r x o n e) :
    x.Read ∧ H.X.Reads e ∧ H.TensorAt j r x o n e := by
  cases h with
  | @shard t q k v o e rank idx size past read =>
    unfold push at idx
    have atx := (H.contract.call t.1).tensor_at (H.admits t.1) .shard
    rw [show t.1.val/16=j by omega,show t.1.val%8=r by omega] at atx
    refine ⟨.inl rfl,by rw [Exec.Reads,acc?,read]; rfl,
      ⟨⟨t,by simp [thOf,read],by omega,by omega,fun _ => past⟩,size,
      H.heap_own read atx.memory,?_,?_,?_⟩⟩
    · rw [address_own read]; exact heapBytes.address atx (by decide)
    · rw [proxy,read]
    · simp [Plain,tcgen05,issueOf,read]
  | @copy t q k v o x i e rank idx arr size issue read =>
    unfold norm at idx
    have atx := (H.contract.call t.1).tensor_at (H.admits t.1) x
    rw [show t.1.val/16=j by omega,show t.1.val%8=r by omega] at atx
    refine ⟨.inr arr,by rw [Exec.Reads,acc?,read]; rfl,
      ⟨⟨t,by simp [thOf,read,issue],by omega,by omega,by omega⟩,size,
      H.heap_unit read atx.memory,?_,?_,?_⟩⟩
    · rw [address_unit read]; exact heapBytes.address atx (by decide)
    · simp only [proxy,read,Op.operand?]; rw [asyncOp,issue]; rfl
    · refine ⟨by rw [tcgen05,read],fun p hp => ?_⟩
      obtain rfl : i = p := by simpa [issueOf,read] using hp
      rw [tcgen05,issue,obj,acc?,read]
      exact ⟨rfl,rfl⟩

namespace Tensors
variable (B : H.Tensors)

theorem facts (h : B.store j r x i e) :
    x.Written ∧ H.TensorAt j r x (8*i) 8 e ∧ H.X.Writes e ∧ ¬H.X.IsInit e ∧
    H.X.launchAt e = norm j r ∧ ∃ v, H.X.wv e = .num v := by
  obtain ⟨hr,hx,t,q,k,v,idx,pos,ev⟩ := B.stores h
  have launch := (H.own_launch ev).trans idx
  unfold norm at idx
  have atx := (H.contract.call t.1).tensor_at (H.admits t.1) x
  have dims := H.norm_dims t (by omega)
  rw [show t.1.val/16=j by omega,show t.1.val%8=r by omega] at atx
  rw [show t.1.val/16=j by omega] at dims
  refine ⟨hx,⟨⟨t,by simp [thOf,ev],by omega,by omega,by omega⟩,?_,H.heap_own ev atx.memory,
    ?_,?_,?_⟩,by rw [Writes,acc?,ev]; rfl,not_init_own ev,launch,v,by rw [wv,acc?,ev]; rfl⟩
  · rcases hx with rfl|rfl <;> simp only [Arr.size] <;> omega
  · rw [address_own ev]; exact heapBytes.address atx (by decide)
  · rw [proxy,ev]
  · simp [Plain,tcgen05,issueOf,ev]

end Tensors
end Lachesis.AllReduce.History
