import Kernels.AllReduce.Norm.Plan
import Kernels.AllReduce.Slot.Apart

/-! # Norm actions away from the sum poll -/

namespace Lachesis.AllReduce
open Front

theorem offSlots.shared {κ c o k : Nat} {v : String} :
    offSlots κ (sharedBytes κ c v o k) := by simp [offSlots,sharedBytes]

theorem offSlots.sharedVec {κ c o k n : Nat} {v : String} :
    ∀ l ∈ sharedVec κ c v o k n, offSlots κ l := by
  intro l h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact offSlots.shared

namespace Norm

variable {S : Launches} {t : S.Thread} {C : Calls} {κ : Fin S.launches.length}
  {m i j r x u k : Nat} {rc : Record}

private theorem off_copy {a b : List Location} {v : Val}
    (ha : offSlots k a) (hb : offSlots k b) : apartSlots k (copied a b v) := by
  simp [apartSlots,copied,ha,hb]

private theorem off_exchange {b : Nat} {v : Told} :
    apartSlots t.1.val (exchange (S:=S) t m b x v) := by
  unfold exchange
  split <;> simp [StepOut.fail,apartSlots,rendezvous,History.meet,offSlots]

private theorem off_barrier {v : Told} : apartSlots t.1.val (barrier (S:=S) t m v) := by
  simp only [barrier,rendezvous,barEvs,History.meet,History.bar]
  split_ifs <;> simp [apartSlots,offSlots]

private theorem off_add {v : Val} : apartSlots k (countAdd k v) := by
  simp only [apartSlots,countAdd,List.forall_mem_cons,List.not_mem_nil]
  simp [show offSlots k (heapBytes k 8 32 4) from offSlots.heapBytes (by decide) (by decide)]

private theorem off_count {v : Told} : apartSlots k (countRead k m v) := by
  simp [apartSlots,countRead,show offSlots k (heapBytes k 8 32 4) from
    offSlots.heapBytes (by decide) (by decide)]

private theorem off_shuffle {a b : Nat} {R : Nat → Nat} {v : Nat → Told}
    (h : (j,rc) ∈ shuffle (S:=S) t i m a b R v) : apartSlots t.1.val rc := by
  simp only [shuffle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact off_exchange

theorem off_warp {R : Nat → Nat} {a b : Nat → Told} {u : Told} {v : VectorRead}
    (h : (j,rc) ∈ warp (S:=S) t i R a b u v) : apartSlots t.1.val rc := by
  simp only [warp,List.mem_append,List.mem_singleton,Prod.mk.injEq] at h
  rcases h with ((((⟨_,rfl⟩|h)|h)|⟨_,rfl⟩)|h)|h
  · simp [apartSlots]
  · exact off_shuffle h
  · unfold sharing at h
    split at h <;> simp at h
    obtain ⟨_,rfl⟩ := h
    exact apartSlots.write offSlots.sharedVec
  · exact off_barrier
  · unfold reading at h
    split at h <;> simp at h
    obtain ⟨_,rfl⟩ := h
    exact apartSlots.read offSlots.sharedVec
  · exact off_shuffle h

theorem off_arrivals {u : Told} {v : Val}
    (h : (j,rc) ∈ arrivals (S:=S) t i u v) : apartSlots t.1.val rc := by
  simp only [arrivals,List.mem_append,List.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|h
  · exact off_barrier
  split at h <;> simp at h
  obtain ⟨_,rfl⟩ := h
  exact off_add

theorem off_load {j' : Nat} {v : VectorRead} {f : Bool} {a b : Val}
    (h : (j,rc) ∈ loadActs (S:=S) κ C j' r x u i v f a b) : apartSlots κ.val rc := by
  simp only [loadActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    first
      | exact apartSlots.param | exact apartSlots.read (offSlots.heapVec (by decide) (by decide))
      | exact off_copy (offSlots.heapBytes (by decide) (by decide)) offSlots.shared | simp [apartSlots]

theorem off_save {v : Nat → Nat} (h : (j,rc) ∈ save k x u i v) : apartSlots k rc := by
  simp only [save,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact apartSlots.write offSlots.sharedVec
  · simp [apartSlots]

theorem off_row {j' : Nat} {f g : VectorRead} {v : Nat → Nat}
    (h : (j,rc) ∈ rowActs (S:=S) κ C j' r x u i f g v) : apartSlots κ.val rc := by
  simp only [rowActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    first
      | exact apartSlots.param | exact apartSlots.read offSlots.sharedVec
      | exact apartSlots.write (offSlots.heapVec (by decide) (by decide))

theorem off_out {j' : Nat} {f : VectorRead} {v : Nat → Nat}
    (h : (j,rc) ∈ outActs (S:=S) κ C j' r x u i f v) : apartSlots κ.val rc := by
  simp only [outActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    first
      | exact apartSlots.param | exact apartSlots.read offSlots.sharedVec
      | exact apartSlots.write (offSlots.heapVec (by decide) (by decide))

theorem off_tail {n d s q z : Nat} {v : Told}
    (h : (j,rc) ∈ tail (S:=S) κ i n x u d s q z v) : apartSlots κ.val rc := by
  rcases List.mem_cons.mp h with eq|h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    simp [apartSlots]
  split at h
  · simp only [List.mem_append,collect,write,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)|(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩))|⟨_,rfl⟩ <;>
      first
        | exact apartSlots.param | exact off_count
        | exact apartSlots.write (offSlots.heapVec (by decide) (by decide)) | simp [apartSlots]
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    simp [apartSlots]

end Norm
end Lachesis.AllReduce
