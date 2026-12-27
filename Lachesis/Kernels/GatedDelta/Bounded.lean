import Kernels.GatedDelta.Filled
import Kernels.GatedDelta.WordsAll

/-! # The two barriers around all work

Every thread that uses Tensor Memory stands behind its cue of the first barrier. The warps of the inverse and of the state
come to the last barrier when all their work is over, and that is behind the products' last use. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n : Nat} {B : List Cue} {c : Cue}

/-- The roles whose warps meet at the first barrier. -/
def Role.early (r : Role) : Bool := decide (r ≠ .loader ∧ r ≠ .output)

/-- The cue of the first barrier. -/
def entered (r : Role) : Line := (0,0,⟨if r = .state then 1 else 0,.bar .alloc,[]⟩)
/-- The cue of the last barrier. -/
def finished (t : Thread k) : Line := (tasks k t.1,prior k t.1 (tasks k t.1),⟨if role (wp t) = .state then 3700 else 2130,.bar .finish,[]⟩)

theorem entered_mem (r : (role (wp t)).early = true) : entered (role (wp t)) ∈ scriptOf t := by
  unfold scriptOf entered
  split <;> rename_i h <;> rw [h] at r ⊢
  · exact .head _
  · exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  · exact .head _
  · exact .head _
  · cases r
  · cases r

theorem finished_mem (r : role (wp t) = .inverse ∨ role (wp t) = .state) : finished t ∈ scriptOf t := by
  unfold scriptOf finished
  rcases r with r | r <;> rw [r]
  · exact .tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨⟨2130,.bar .finish,[]⟩,by simp [Inverse.ending],rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (.head _))

/-- No cue of a piece is at either barrier, and each is behind the first. -/
theorem inner_ok : (roles.all fun r => (texts r).all fun B => B.all fun c => !decide (c.sync = .bar .alloc) && !decide (c.sync = .bar .finish) && (!r.early || Nat.blt (entered r).2.2.pos c.pos)) = true := by decide +kernel

theorem Piece.inner (p : Piece t i n B) (hc : c ∈ B) : c.sync ≠ .bar .alloc ∧ c.sync ≠ .bar .finish ∧ ((role (wp t)).early = true → Scene.Before (entered (role (wp t))) (i,n,c)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp inner_ok _ (mem_roles _)) _ p.mem) _ hc
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,Nat.blt_eq] at h
  refine ⟨h.1.1,h.1.2,fun e => ?_⟩
  have := h.2.resolve_left (by rw [e]; simp)
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact .inr ⟨rfl,this⟩
  · exact .inl pos

/-- Each barrier has one cue. -/
theorem bar_line (h : (i,n,c) ∈ scriptOf t) : (c.sync = .bar .alloc → (i,n,c) = entered (role (wp t))) ∧ (c.sync = .bar .finish → (i,n,c) = finished t) := by
  have piece {B} (p : Piece t i n B) (hc : c ∈ B) : (c.sync = .bar .alloc → (i,n,c) = entered (role (wp t))) ∧ (c.sync = .bar .finish → (i,n,c) = finished t) :=
    ⟨fun h => ((p.inner hc).1 h).elim,fun h => ((p.inner hc).2.1 h).elim⟩
  have other {E : List Cue} (e : (E.all fun c => !decide (c.sync = .bar .alloc) && !decide (c.sync = .bar .finish)) = true) (h : c ∈ E) :
      (c.sync = .bar .alloc → (i,n,c) = entered (role (wp t))) ∧ (c.sync = .bar .finish → (i,n,c) = finished t) := by
    have := List.all_eq_true.mp e _ h
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at this
    exact ⟨fun h => (this.1 h).elim,fun h => (this.2 h).elim⟩
  unfold scriptOf at h
  split at h <;> rename_i r
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨fun _ => by rw [r]; rfl,nofun⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.inverse r hi ha) hc
    · obtain ⟨rfl,rfl,hc⟩ := mem_line.mp h
      unfold Inverse.ending at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨nofun,?_⟩ <;> first | (intro h; cases h; done) | exact fun _ => by unfold finished; rw [r]; rfl
  · rcases mem_state.mp h with h | ⟨hi,h⟩ | ⟨rfl,rfl,h'⟩
    · rcases List.mem_append.mp h with h | h
      · split at h
        · have := List.mem_singleton.mp h; cases this; unfold region; exact ⟨nofun,nofun⟩
        · cases h
      · have := List.mem_singleton.mp h; cases this; exact ⟨fun _ => by rw [r]; rfl,nofun⟩
    · rcases h with ⟨rfl,hc⟩ | ⟨a,ha,rfl,hc⟩ | ⟨rfl,hc⟩
      · exact piece (.opening r hi) hc
      · exact piece (.state r hi ha) hc
      · exact piece (.closing r hi) hc
    · unfold GatedDelta.State.ending at h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact ⟨nofun,fun _ => by unfold finished; rw [r]; rfl⟩
      · refine other ?_ h'
        unfold region
        split_ifs <;> rfl
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨fun _ => by rw [r]; rfl,nofun⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.first r hi ha) hc
    · have := List.mem_singleton.mp h; cases this; exact ⟨nofun,nofun⟩
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨fun _ => by rw [r]; rfl,nofun⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.second r hi ha) hc
    · exact other (by decide) (mem_line.mp h).2.2
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.loader r hi ha) hc
    · exact other (by decide) (mem_line.mp h).2.2
  · rcases mem_output.mp h with ⟨hi,⟨a,ha,rfl,hc⟩ | ⟨a,ha,rfl,hc⟩⟩ | ⟨-,-,h⟩
    · exact piece (.early r hi ha) hc
    · unfold Output.chunkCues at hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · exact piece (.fetch r hi ‹_›) hc
        · cases hc
      · exact piece (.send r hi ha) hc
    · exact other (by decide) h

/-- What a warp of the inverse or of the state does is before its last barrier. -/
theorem Piece.over (h : Setup k d) (p : Piece t i n B) (hc : c ∈ B) (r : role (wp t) = .inverse ∨ role (wp t) = .state) : Scene.Before (i,n,c) (finished t) := by
  have mono {i : Nat} (hi : i < tasks k t.1) := orderedPrior k t.1 (show i+1 ≤ tasks k t.1 from hi)
  simp only [prior] at mono
  cases p with
  | inverse _ hi ha => exact .inl (by have := mono hi; simp only [finished]; omega)
  | opening _ hi => exact .inl (by have := mono hi; have := h.chunks_pos t.1.isLt hi; simp only [finished]; omega)
  | state _ hi ha => exact .inl (by have := mono hi; simp only [finished]; omega)
  | closing r hi =>
    have := mono hi
    have low : (State.closing.all fun c => Nat.blt c.pos 3700) = true := by decide +kernel
    have low := List.all_eq_true.mp low _ hc
    rw [Nat.blt_eq] at low
    rcases Nat.lt_or_eq_of_le this with lt | eq
    · exact .inl lt
    · exact .inr ⟨eq,by simp only [finished,r,ite_true]; exact low⟩
  | _ q => rcases r with r | r <;> rw [q] at r <;> cases r

/-- A cue that stands once in a script has no round before it. -/
theorem rounds_first {S : List Line} {z : Bar} {r : Nat} {s : Line} (sorted : S.Pairwise fun s s' => s.2.1 < s'.2.1 ∨ s.2.1 = s'.2.1 ∧ s.2.2.pos < s'.2.2.pos)
    (hs : S[r]? = some s) (one : ∀ s' ∈ S, s'.2.2.sync = .bar z → s' = s) : rounds S z r = 0 := by
  refine List.countP_eq_zero.mpr fun s' h e => ?_
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at hq
  split at hq
  · obtain rfl := one s' (List.mem_of_getElem? hq) (of_decide_eq_true e)
    obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.mp hq
    obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.mp hs
    have := List.pairwise_iff_getElem.mp sorted q r h1 h2 ‹_›
    rw [e1,e2] at this
    omega
  · cases hq
end Lachesis.GatedDelta
