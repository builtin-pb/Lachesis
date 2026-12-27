import Kernels.AllReduce.TransferShape

/-! # The other records of a norm do not reach tensors or the three rows -/

namespace Lachesis.AllReduce
open Front
variable {S : Launches} {t : S.Thread} {a o k n : ℕ} {ls : List (List Location)} {u : Told}

theorem offTensors.heapBytes (ha : a < 9 ∨ 14 ≤ a) (hi : a < 22) :
    offTensors t (heapBytes t.1.val a o k) := by
  intro u v h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨rfl,ha,hi⟩

theorem offTensors.heapVec (ha : a < 9 ∨ 14 ≤ a) (hi : a < 22) :
    ∀ l ∈ heapVec t.1.val a o k n, offTensors t l := by
  intro l h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact offTensors.heapBytes ha hi

theorem offTensors.warpVec : ∀ l ∈ sharedVec t.1.val t.2.1.val warpName o k n, offTensors t l := by
  intro l h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  intro o v h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨rfl,rfl,rfl⟩

theorem apartTensors.empty : apartTensors t ⟨[],[]⟩ := by simp [apartTensors]

theorem apartTensors.write {sm : Strength Wr} {xs : List ℕ}
    (h : ∀ l ∈ ls, offTensors t l) : apartTensors t (writeVec ls sm k xs) := by
  refine ⟨?_,by simp [writeVec]⟩
  intro stage hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact ⟨h l (List.of_mem_zip hl).1,.inl trivial⟩

theorem apartTensors.read {sm : Strength Rd}
    (h : ∀ l ∈ ls, offTensors t l) : apartTensors t (readVec ls sm u) := by
  refine ⟨?_,by simp [readVec]⟩
  intro stage hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact ⟨h l (List.fst_mem_of_mem_zipIdx hl),.inl trivial⟩

theorem cmp_plain (c : Cmp) (n : ℕ) : (Cond.cmp c 32 false n true).obj = false := rfl

theorem apartTensors.action {rc : Record} {mem : Poll.Bytes}
    (h : Poll.Action n mem rc) (off : ∀ i < n, ∀ j < 4, offTensors t (mem i j)) :
    apartTensors t rc := by
  rcases h with ⟨i,hi,u,rfl⟩|⟨i,hi,j,hj,u,rfl⟩
  · apply apartTensors.read
    intro l hl
    simp [Poll.vec] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> apply off i hi <;> decide
  · simp [apartTensors,Poll.spinRead,off i hi j hj,elementary,ordinary,Cond.eval_cmp,cmp_plain]

variable {C : Calls} {i j r x z grid saveAt : ℕ}
  {rc : Record} {v f g : VectorRead} {first : Bool} {a b : Val} {R : ℕ → ℕ}

theorem apartTensors.param {v : Val} (lt : o+n ≤ 648) :
    apartTensors t (argumentRead (S:=S) t.1 o n v) := by
  refine ⟨?_,by simp [argumentRead]⟩
  intro stage hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := Ev.acc.inj (List.mem_singleton.mp ha)
  refine ⟨?_,.inl trivial⟩
  intro y z hz
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hz
  cases eq
  have := List.mem_range.mp hj
  exact ⟨rfl,rfl,by omega⟩

theorem apartTensors.start
    (mem : (i,rc) ∈ Norm.loadActs (S:=S) t.1 C j r x z (entry t.1.val) v first a b)
    (skip : ¬normTransfer t.1.val grid saveAt i) : apartTensors t rc := by
  simp only [Norm.loadActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first
    | (apply apartTensors.param; omega)
    | exact apartTensors.read (offTensors.heapVec (a := 8) (by decide) (by decide))
    | exact (skip (by unfold normTransfer; omega)).elim
    | simp [apartTensors]

theorem apartTensors.save (mem : (i,rc) ∈ Norm.save t.1.val x z saveAt R)
    (skip : ¬normTransfer t.1.val grid saveAt i) : apartTensors t rc := by
  simp only [Norm.save,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (skip (by unfold normTransfer; tauto)).elim
  · simp [apartTensors]

theorem apartTensors.rows
    (mem : (i,rc) ∈ Norm.rowActs (S:=S) t.1 C j r x z (saveAt+5) f g R)
    (skip : ¬normTransfer t.1.val grid saveAt i) : apartTensors t rc := by
  simp only [Norm.rowActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | (apply apartTensors.param; omega) | exact (skip (by unfold normTransfer; omega)).elim

theorem apartTensors.out
    (mem : (i,rc) ∈ Norm.outActs (S:=S) t.1 C j r x z (grid-66) v R)
    (skip : ¬normTransfer t.1.val grid saveAt i) : apartTensors t rc := by
  simp only [Norm.outActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | (apply apartTensors.param; omega) | exact (skip (by unfold normTransfer; omega)).elim

end Lachesis.AllReduce
