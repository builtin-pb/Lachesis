import Kernels.AllReduce.CountApart
import Kernels.AllReduce.Norm.Events

/-! # Records before the norm's grid wait

Even an unsuccessful exchange or poll cannot exit. Except at the load and the increment, none of these records can change a control word. After the load is known we also exclude all reads there. -/

namespace Lachesis.AllReduce
open Front

variable {κ x o k m i : Nat} {name : String} {all : Bool}
    {S : Launches} {t : S.Thread} {rc : Record}

theorem offWords.sharedBytes : offWords κ (sharedBytes κ x name o k) := by
  simp [offWords,AllReduce.sharedBytes]

theorem offWords.sharedVec : ∀ l ∈ sharedVec κ x name o k m, offWords κ l := by
  intro l h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact offWords.sharedBytes

namespace Norm

def BeforeGrid (κ : Nat) (all : Bool) (other : Prop) (r : Record) : Prop :=
  (∀ stage ∈ r.own, Ev.exit ∉ stage) ∧ (other → apartWords κ all r)

namespace BeforeGrid

variable {other : Prop} {u : Told} {ls : List (List Location)}

theorem param {p : Fin S.launches.length} {v : Val} :
    BeforeGrid κ all other (argumentRead (S := S) p o k v) :=
  ⟨by simp [argumentRead],fun _ => apartWords.param⟩

theorem read {sm : Strength Rd} (h : other → ∀ l ∈ ls, offWords κ l) :
    BeforeGrid κ all other (readVec ls sm u) :=
  ⟨by simp [readVec],fun ok => apartWords.read (h ok)⟩

theorem write {sm : Strength Wr} {xs : List Nat} (h : ∀ l ∈ ls, offWords κ l) :
    BeforeGrid κ all other (writeVec ls sm k xs) :=
  ⟨by simp [writeVec],fun _ => apartWords.write h⟩

theorem copy {src dst : List Location} {v : Val}
    (hs : offWords κ src) (hd : offWords κ dst) : BeforeGrid κ all other (copied src dst v) := by
  simp [BeforeGrid,copied,apartWords,hs,hd]

theorem sync {b : Nat} :
    BeforeGrid t.1.val all other (barrier (S := S) t b u) := by
  simp only [BeforeGrid,barrier,barEvs,rendezvous,History.bar,History.meet]
  split_ifs <;> simp [apartWords,offWords]

theorem exchanged {b : Nat} :
    BeforeGrid t.1.val all other (exchange (S := S) t m b x u) := by
  unfold exchange
  split <;> simp [BeforeGrid,rendezvous,History.meet,StepOut.fail,apartWords,offWords]

theorem shuffled {a b : Nat} {R : Nat → Nat} {v : Nat → Told}
    (mem : (i,rc) ∈ shuffle (S := S) t k m a b R v) :
    BeforeGrid t.1.val all other rc := by
  simp only [shuffle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact exchanged

theorem reduction {R : Nat → Nat} {a b : Nat → Told} {v : VectorRead}
    (mem : (i,rc) ∈ warp (S := S) t k R a b u v) :
    BeforeGrid t.1.val all other rc := by
  simp only [warp,List.mem_append] at mem
  rcases mem with ((((wait|first)|w)|bar)|r)|last
  · rw [(Prod.mk.inj (List.mem_singleton.mp wait)).2]
    simp [BeforeGrid,apartWords]
  · exact shuffled first
  · unfold sharing at w
    split at w
    · rw [(Prod.mk.inj (List.mem_singleton.mp w)).2]
      exact write offWords.sharedVec
    · contradiction
  · rw [(Prod.mk.inj (List.mem_singleton.mp bar)).2]
    exact sync
  · unfold reading at r
    split at r
    · rw [(Prod.mk.inj (List.mem_singleton.mp r)).2]
      exact read (fun _ => offWords.sharedVec)
    · contradiction
  · exact shuffled last

variable {p : Fin S.launches.length} {C : Calls} {j r y : Nat} {v f g : VectorRead}
    {R : Nat → Nat}

theorem head {a b : Val} {first : Bool}
    (skip : other → i ≠ entry p.val + 20)
    (mem : (i,rc) ∈ loadActs (S := S) p C j r x y (entry p.val) v first a b) :
    BeforeGrid p.val all other rc := by
  simp only [loadActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨eq,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|
    ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first
    | exact param
    | exact read (fun ok => (skip ok eq).elim)
    | exact copy (offWords.heapBytes (by decide) (by decide)) offWords.sharedBytes
    | simp [BeforeGrid,apartWords]

theorem start {v : Val}
    (skip : other → t.2.2.val = 0 → i ≠ entry t.1.val + 52)
    (mem : (i,rc) ∈ arrivals (S := S) t (entry t.1.val) u v) :
    BeforeGrid t.1.val all other rc := by
  rcases List.mem_append.mp mem with h|h
  · rw [(Prod.mk.inj (List.mem_singleton.mp h)).2]
    exact sync
  split at h
  next lane =>
    obtain ⟨eq,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨by simp [countAdd],fun ok => (skip ok lane eq).elim⟩
  contradiction

theorem saved (mem : (i,rc) ∈ save κ x y k R) : BeforeGrid κ all other rc := by
  simp only [save,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact write offWords.sharedVec
  · simp [BeforeGrid,apartWords]

theorem rows (mem : (i,rc) ∈ rowActs (S := S) p C j r x y k f g R) :
    BeforeGrid p.val all other rc := by
  simp only [rowActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact read (fun _ => offWords.sharedVec)
  · exact read (fun _ => offWords.sharedVec)
  · exact param
  · exact write (offWords.heapVec (by decide) (by decide))

theorem out (mem : (i,rc) ∈ outActs (S := S) p C j r x y k v R) :
    BeforeGrid p.val all other rc := by
  simp only [outActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact param
  · exact read (fun _ => offWords.sharedVec)
  · exact param
  · exact param
  · exact write (offWords.heapVec (by decide) (by decide))

end BeforeGrid
end Norm
end Lachesis.AllReduce
