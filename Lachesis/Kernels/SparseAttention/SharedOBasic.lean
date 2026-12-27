import Kernels.SparseAttention.SharedOFrame

/-! # Primitive actions outside a barrier turn -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {pc arg m x y i j c w p : Nat} {s : Frame} {q : Tree} {r : Rec} {tick : Option MbOp}
    {next : Told → Pick → Tree}

namespace Checks

theorem record {f : Told → Rec}
    (off : ∀ p, tick ≠ some (.arrive 229560 p t.2))
    (ok : ∀ u, Simple t (f u)) (absent : ∀ u, Accesses t s (f u))
    (win : ∀ u, Opens s s tick (f u))
    (more : Checks H t s q) : Checks H t s (Tree.record tick f q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ u _ _ rfl
  exact simple (ok u) (absent u) off (win u)

theorem fence {f : Fence} (more : Checks H t s q) :
    Checks H t s (Tree.fence f q) :=
  record (by simp) (by intro; constructor <;> simp [Chunk,Bulk,Quiet,Mark,Bell])
    (by simp [Accesses,Spot]) (fun _ => nonstore s (by simp [Door]) rfl) more

theorem wait {o : Nat} (closed : s.window = .none) (more : Checks H t s q) :
    Checks H t s (Tree.wait c o i q) :=
  record (by simp) (by intro; constructor <;> simp [Chunk,Bulk,Quiet,Mark,Bell])
    (by simp [Accesses,Spot,Weak]) (by simp [Opens,closed]) more

theorem arrive {o : Nat} (closed : s.window = .none) (clear : s.clear = true)
    (free : s.sends = .drained ∨ o ≠ 229560)
    (more : Checks H t s q) : Checks H t s (Tree.arrive c o i j x q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot,Weak],by simp [Chunk],by simp [Bulk],by simp [Bell],?_⟩,?_⟩
  · intro p h
    cases h
    exact ⟨clear,free.resolve_right (by simp)⟩
  · exact fun _ => idle (by simp [Quiet,Mark]) (by simp [Chunk]) (by simp [Bulk])
      (by simp [Opens,closed])

theorem readAt {ls : List (List Loc)} {check : Told → Pick → Prop}
    (off : ∀ l ∈ ls, ∀ c z, Soft.PeerByte z → sm c z ∈ l →
      ∀ r v, Scratch t s c z r ⟨l,.read .weak .ret v⟩)
    (more : ∀ u v, Checks H t s (next u v)) :
    Checks H t s (.ask (Tree.read ls check) next) := by
  refine .ask ?_ more
  rintro _ _ _ _ rfl
  refine simple ?_ ?_ (by simp [Tree.read]) (nonstore _ (by simp [Door]) ?_)
  · constructor
    · cases ls <;> simp [Chunk,List.zipIdx_cons]
    · cases ls <;> simp [Bulk,List.zipIdx_cons]
    · simp [Quiet,Mark]
    · simp [Bell]
  · rintro a ⟨xs,h,mem⟩ _ c z hz hl
    cases h
    obtain ⟨⟨_,_⟩,h₁,eq⟩ := List.mem_map.mp mem
    cases eq
    exact off _ (List.fst_mem_of_mem_zipIdx h₁) _ _ hz hl _ _
  · cases ls <;> rfl

theorem read {ls : List (List Loc)} {check : Told → Pick → Prop}
    (off : ∀ l ∈ ls, ∀ c z, Soft.PeerByte z → sm c z ∉ l)
    (more : ∀ u v, Checks H t s (next u v)) :
    Checks H t s (.ask (Tree.read ls check) next) :=
  readAt (fun l h c z hz hit => (off l h c z hz hit).elim) more

theorem param (more : Checks H t s q) : Checks H t s (Tree.param k i j q) := by
  refine read ?_ (fun _ _ => more)
  simp [sm,parFp]

theorem remember {R : (Nat → Nat) → Prop} {g : (Nat → Nat) → Tree}
    (more : ∀ v, Checks H t s (g v)) : Checks H t s (Tree.remember R g) := by
  refine .ask ?_ (fun _ _ => more _)
  rintro _ _ _ _ ⟨rfl,_⟩
  exact simple (by constructor <;> simp [Chunk,Bulk,Quiet,Mark,Bell]) (by simp [Accesses,Spot])
    (by simp) (nonstore _ (by simp [Door]) rfl)

theorem length (more : Checks H t s q) : Checks H t s (Tree.length k i q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  exact simple (by constructor <;> simp [Chunk,Bulk,Quiet,Mark,Bell,wordsAt,List.zipIdx_cons])
    (by simp [Accesses,Spot,Weak,wordsAt,List.zipIdx_cons]) (by simp)
    (nonstore _ (by simp [Door]) rfl)

theorem loop {len : Nat} {body : Nat → Tree → Tree} {frame : Nat → Frame}
    (one : ∀ i < len, ∀ q, Checks H t (frame (i+1)) q → Checks H t (frame i) (body i q))
    (end_ : Checks H t (frame len) q) :
    Checks H t (frame 0) ((List.range len).foldr body q) := by
  induction len generalizing q with
  | zero => exact end_
  | succ n ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun i hi => one i (by omega)) (one n (by omega) _ end_)

end Checks
end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.loop
