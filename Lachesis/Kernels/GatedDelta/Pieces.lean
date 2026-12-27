import Kernels.GatedDelta.SceneOf
import Kernels.GatedDelta.Num

/-! # The pieces of the scripts

A script is laid of closed pieces, each whole at its chunk. A cue that uses a buffer is in one of them. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue}

/-- The thread's script has the piece `B` in the task `i` at the chunk `n`. -/
inductive Piece (t : Thread k) : Nat → Nat → List Cue → Prop
  | inverse {i a : Nat} (r : role (wp t) = .inverse) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i / 2) : Piece t i (prior k t.1 i + 2*a) (Inverse.block (t.2/64))
  | opening {i : Nat} (r : role (wp t) = .state) (hi : i < tasks k t.1) : Piece t i (prior k t.1 i) (State.opening (State.seat t == 0))
  | state {i a : Nat} (r : role (wp t) = .state) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) : Piece t i (prior k t.1 i + a) (State.block (ln t == 0))
  | closing {i : Nat} (r : role (wp t) = .state) (hi : i < tasks k t.1) : Piece t i (prior k t.1 i + chunks k t.1 i) State.closing
  | first {i a : Nat} (r : role (wp t) = .first) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i / 2) : Piece t i (prior k t.1 i + 2*a) (First.block (decide (elected t)))
  | second {i a : Nat} (r : role (wp t) = .second) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) : Piece t i (prior k t.1 i + a) (Second.block (decide (elected t)))
  | loader {i a : Nat} (r : role (wp t) = .loader) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) : Piece t i (prior k t.1 i + a) (Loader.block (decide (elected t)))
  | early {i a : Nat} (r : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a < min (chunks k t.1 i) 4) : Piece t i (prior k t.1 i) (Output.fetchCues (20*a) a)
  | fetch {i a : Nat} (r : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a + 4 < chunks k t.1 i) : Piece t i (prior k t.1 i + a) (Output.fetchCues 80 4)
  | send {i a : Nat} (r : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) : Piece t i (prior k t.1 i + a) Output.sendCues

/-- All pieces of a role. -/
def texts : Role → List (List Cue)
  | .inverse => [Inverse.block 0,Inverse.block 1]
  | .state => [State.opening true,State.opening false,State.block true,State.block false,State.closing]
  | .first => [First.block true,First.block false]
  | .second => [Second.block true,Second.block false]
  | .loader => [Loader.block true,Loader.block false]
  | .output => [Output.fetchCues 0 0,Output.fetchCues 20 1,Output.fetchCues 40 2,Output.fetchCues 60 3,Output.fetchCues 80 4,Output.sendCues]

theorem Piece.mem (p : Piece t i n B) : B ∈ texts (role (wp t)) := by
  have two {b : Bool} {f : Bool → List Cue} : f b ∈ [f true,f false] := by cases b <;> simp
  cases p with
  | inverse r _ _ =>
    rw [r]
    have : t.2.val/64 = 0 ∨ t.2.val/64 = 1 := by unfold role at r; split_ifs at r with h; unfold wp at h; omega
    rcases this with h | h <;> rw [h] <;> simp [texts]
  | opening r _ => rw [r]; exact List.mem_append_left (bs := [State.block true,State.block false,State.closing]) two
  | state r _ _ => rw [r]; exact .tail _ (.tail _ (List.mem_append_left (bs := [State.closing]) two))
  | closing r _ => rw [r]; simp [texts]
  | first r _ _ => rw [r]; exact two (f := First.block)
  | second r _ _ => rw [r]; exact two (f := Second.block)
  | loader r _ _ => rw [r]; exact two (f := Loader.block)
  | @early a r _ ha =>
    rw [r]
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [texts]
  | fetch r _ _ => rw [r]; simp [texts]
  | send r _ _ => rw [r]; simp [texts]

/-- The lines of a double loop. -/
theorem mem_loop {T : Nat} {N : Nat → Nat} {s : Nat → Nat → Nat} {E : Nat → Nat → List Cue} :
    (i,n,c) ∈ (List.range T).flatMap (fun i => (List.range (N i)).flatMap fun a => (E i a).map fun c => (i,s i a,c)) ↔ i < T ∧ ∃ a < N i, n = s i a ∧ c ∈ E i a := by
  constructor
  · intro h
    obtain ⟨i',hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c',hc,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨List.mem_range.mp hi,a,List.mem_range.mp ha,rfl,hc⟩
  · rintro ⟨hi,a,ha,rfl,hc⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map_of_mem hc⟩⟩

theorem mem_line {i' n' : Nat} {E : List Cue} : (i,n,c) ∈ E.map (fun c => ((i',n',c) : Line)) ↔ i = i' ∧ n = n' ∧ c ∈ E := by
  constructor
  · intro h
    obtain ⟨c',hc,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨rfl,rfl,hc⟩
  · rintro ⟨rfl,rfl,hc⟩; exact List.mem_map_of_mem hc

theorem mem_state : (i,n,c) ∈ State.script t ↔ (i,n,c) ∈ State.front t ∨ (i < tasks k t.1 ∧ (n = prior k t.1 i ∧ c ∈ State.opening (State.seat t == 0) ∨
    (∃ a < chunks k t.1 i, n = prior k t.1 i + a ∧ c ∈ State.block (ln t == 0)) ∨ n = prior k t.1 i + chunks k t.1 i ∧ c ∈ State.closing)) ∨
    i = tasks k t.1 ∧ n = prior k t.1 (tasks k t.1) ∧ c ∈ State.ending t := by
  unfold State.script
  rw [List.mem_append,List.mem_append,mem_line]
  refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  constructor
  · intro h
    obtain ⟨i',hi,h⟩ := List.mem_flatMap.mp h
    rw [State.taskLines,List.mem_append,List.mem_append,mem_line,mem_line] at h
    rcases h with (⟨rfl,h⟩ | h) | ⟨rfl,h⟩
    · exact ⟨List.mem_range.mp hi,.inl h⟩
    · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨rfl,h⟩ := mem_line.mp h
      exact ⟨List.mem_range.mp hi,.inr (.inl ⟨a,List.mem_range.mp ha,h⟩)⟩
    · exact ⟨List.mem_range.mp hi,.inr (.inr h)⟩
  · rintro ⟨hi,h⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩
    rw [State.taskLines,List.mem_append,List.mem_append,mem_line,mem_line]
    rcases h with h | ⟨a,ha,h⟩ | h
    · exact .inl (.inl ⟨rfl,h⟩)
    · exact .inl (.inr (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,mem_line.mpr ⟨rfl,h⟩⟩))
    · exact .inr ⟨rfl,h⟩

theorem mem_output : (i,n,c) ∈ Output.script t ↔ (i < tasks k t.1 ∧ ((∃ a < min (chunks k t.1 i) 4, n = prior k t.1 i ∧ c ∈ Output.fetchCues (20*a) a) ∨
    ∃ a < chunks k t.1 i, n = prior k t.1 i + a ∧ c ∈ Output.chunkCues (chunks k t.1 i) a)) ∨ i = tasks k t.1 ∧ n = prior k t.1 (tasks k t.1) ∧ c ∈ Output.ending := by
  unfold Output.script
  rw [List.mem_append,mem_line]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨i',hi,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    all_goals
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨rfl,h⟩ := mem_line.mp h
    · exact ⟨List.mem_range.mp hi,.inl ⟨a,List.mem_range.mp ha,h⟩⟩
    · exact ⟨List.mem_range.mp hi,.inr ⟨a,List.mem_range.mp ha,h⟩⟩
  · rintro ⟨hi,h⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_append.mpr ?_⟩
    rcases h with ⟨a,ha,h⟩ | ⟨a,ha,h⟩
    · exact .inl (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,mem_line.mpr ⟨rfl,h⟩⟩)
    · exact .inr (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,mem_line.mpr ⟨rfl,h⟩⟩)

theorem Piece.lines (p : Piece t i n B) (hc : c ∈ B) : (i,n,c) ∈ scriptOf t := by
  unfold scriptOf
  cases p with
  | inverse r hi ha => rw [r]; exact .tail _ (List.mem_append_left _ (mem_loop.mpr ⟨hi,_,ha,rfl,hc⟩))
  | first r hi ha => rw [r]; exact .tail _ (List.mem_append_left _ (mem_loop.mpr ⟨hi,_,ha,rfl,hc⟩))
  | second r hi ha => rw [r]; exact .tail _ (List.mem_append_left _ (mem_loop.mpr ⟨hi,_,ha,rfl,hc⟩))
  | loader r hi ha => rw [r]; exact List.mem_append_left _ (mem_loop.mpr ⟨hi,_,ha,rfl,hc⟩)
  | opening r hi => rw [r]; exact mem_state.mpr (.inr (.inl ⟨hi,.inl ⟨rfl,hc⟩⟩))
  | state r hi ha => rw [r]; exact mem_state.mpr (.inr (.inl ⟨hi,.inr (.inl ⟨_,ha,rfl,hc⟩)⟩))
  | closing r hi => rw [r]; exact mem_state.mpr (.inr (.inl ⟨hi,.inr (.inr ⟨rfl,hc⟩)⟩))
  | early r hi ha => rw [r]; exact mem_output.mpr (.inl ⟨hi,.inl ⟨_,ha,rfl,hc⟩⟩)
  | fetch r hi ha => rw [r]; exact mem_output.mpr (.inl ⟨hi,.inr ⟨_,by omega,rfl,by unfold Output.chunkCues; rw [ite_eq_left ha]; exact List.mem_append_left _ hc⟩⟩)
  | send r hi ha => rw [r]; exact mem_output.mpr (.inl ⟨hi,.inr ⟨_,ha,rfl,List.mem_append_right _ hc⟩⟩)

/-- A cue that uses a buffer is in a piece, or the allocator's. -/
theorem piece_of {u : Use} (h : (i,n,c) ∈ scriptOf t) (hu : u ∈ c.uses) (ha : u.alloc = false) : ∃ B, Piece t i n B ∧ c ∈ B := by
  have none {E : List Cue} (e : (E.all fun c => c.uses.all fun u => u.alloc) = true) (h : c ∈ E) : False := by
    have := List.all_eq_true.mp (List.all_eq_true.mp e _ h) _ hu
    rw [ha] at this; cases this
  have bar {x : Cue} (h : ((i,n,c) : Line) = (0,0,x)) (e : x.uses = []) : False := by cases h; rw [e] at hu; cases hu
  unfold scriptOf at h
  split at h <;> rename_i r
  · rcases List.mem_cons.mp h with h | h
    · exact (bar h rfl).elim
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact ⟨_,.inverse r hi ha,hc⟩
    · exact (none (by decide) (mem_line.mp h).2.2).elim
  · rcases mem_state.mp h with h | ⟨hi,h⟩ | ⟨-,-,h⟩
    · unfold State.front at h
      split at h
      · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h
        · cases h
          unfold region at hu
          split at hu
          · obtain rfl := List.mem_singleton.mp hu; cases ha
          · cases hu
        · exact (bar h rfl).elim
      · exact (bar (List.mem_singleton.mp h) rfl).elim
    · rcases h with ⟨rfl,hc⟩ | ⟨a,ha,rfl,hc⟩ | ⟨rfl,hc⟩
      · exact ⟨_,.opening r hi,hc⟩
      · exact ⟨_,.state r hi ha,hc⟩
      · exact ⟨_,.closing r hi,hc⟩
    · refine (none ?_ h).elim
      unfold State.ending region
      split_ifs <;> rfl
  · rcases List.mem_cons.mp h with h | h
    · exact (bar h rfl).elim
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact ⟨_,.first r hi ha,hc⟩
    · obtain h := List.mem_singleton.mp h; cases h; cases hu
  · rcases List.mem_cons.mp h with h | h
    · exact (bar h rfl).elim
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact ⟨_,.second r hi ha,hc⟩
    · exact (none (by decide) (mem_line.mp h).2.2).elim
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact ⟨_,.loader r hi ha,hc⟩
    · exact (none (by decide) (mem_line.mp h).2.2).elim
  · rcases mem_output.mp h with ⟨hi,⟨a,ha,rfl,hc⟩ | ⟨a,ha,rfl,hc⟩⟩ | ⟨-,-,h⟩
    · exact ⟨_,.early r hi ha,hc⟩
    · unfold Output.chunkCues at hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · exact ⟨_,.fetch r hi ‹_›,hc⟩
        · cases hc
      · exact ⟨_,.send r hi ha,hc⟩
    · exact (none (by decide) h).elim

/-! ## Which pieces there are -/

/-- The block's chunks. -/
def total (k : KLaunch) (c : Nat) : Nat := prior k c (tasks k c)

/-- The task of a chunk. -/
theorem task_of {c n : Nat} (h : n < total k c) : ∃ i < tasks k c, prior k c i ≤ n ∧ n < prior k c i + chunks k c i := by
  unfold total at h
  generalize tasks k c = T at h
  induction T with
  | zero => simp [prior] at h
  | succ T ih =>
    by_cases l : n < prior k c T
    · obtain ⟨i,hi,h⟩ := ih l; exact ⟨i,by omega,h⟩
    · exact ⟨T,by omega,by omega,h⟩

theorem task_end {c i : Nat} (h : i < tasks k c) : prior k c i + chunks k c i ≤ total k c := orderedPrior k c (show i+1 ≤ _ from h)

/-- A piece stands within its task. -/
theorem Piece.within (p : Piece t i n B) : i < tasks k t.1 ∧ prior k t.1 i ≤ n ∧ n ≤ prior k t.1 i + chunks k t.1 i := by
  cases p <;> refine ⟨‹_›,?_⟩ <;> omega

/-- Later chunks are of the same task or of later ones. -/
theorem task_mono {c i i' n n' : Nat} (h : prior k c i ≤ n) (h' : n' < prior k c i' + chunks k c i') (le : n ≤ n') : i ≤ i' := by
  by_contra lt
  have := orderedPrior k c (show i'+1 ≤ i by omega)
  rw [prior] at this
  omega

/-- The script's cues that make an arrival, a wait, a fence or a barrier, at a chunk that counts from another. -/
theorem Piece.has {H : History k d} {σ : Scene H} (hσ : σ.lines = scriptOf) {m a : Nat} (p : Piece t i (m+a) B) : σ.Has t m (window B a) := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  exact ⟨i,by rw [hσ]; exact p.lines (List.mem_of_mem_filter hc)⟩

theorem Has.append {H : History k d} {σ : Scene H} {m : Nat} {W W' : Window} (h : σ.Has t m W) (h' : σ.Has t m W') : σ.Has t m (W ++ W') :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.piece_of
#print axioms Lachesis.GatedDelta.Piece.lines
