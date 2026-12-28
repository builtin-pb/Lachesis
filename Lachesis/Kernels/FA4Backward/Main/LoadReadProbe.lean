import Kernels.FA4Backward.Main.LoadReadLoadPoll

/-! # The full tests on the loader itself

When a tensor slot is recycled, the first poll waits for the MMA
return, the next poll for the preceding transfer. The drain does
the last Q and G polls immediately before its release. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {z : Feed}

theorem Probe.valid {n : Nat} (g : z.Probe n i) : z.Valid true n i := by
  rcases g with ⟨rfl,h⟩|⟨rfl|rfl,_,h⟩ <;> exact ⟨by change i ≤ _; omega,by simp⟩

theorem Probe.prev {n : Nat} (g : z.Probe n (i+1)) (pos : 0 < i) : z.Probe n i := by
  rcases g with ⟨eq,h⟩|⟨eq,_,h⟩
  · exact .inl ⟨eq,by omega⟩
  exact .inr ⟨eq,pos,by omega⟩

private theorem keepLeft {f g : List Act} {a : Act} (h : f[i]? = some a) :
    (f ++ g)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

private theorem second {f g : List Act} {a b : Act} (e : i = f.length) :
    (f ++ (a::b::g))[i+1]? = some b := by
  rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

private theorem middle (D : Setup S) (t : S.Thread) (i : Nat) (lt : i+1 < work D t)
    (pair : z = .q ∨ z = .g) :
    (step D t i)[z.probeSlot D t (i+1)]? = some (z.probe t (i+1)) := by
  rcases pair with rfl | rfl
  all_goals
    simp only [probeSlot,slot,loading,lt.ne,Nat.succ_ne_zero,↓reduceIte,step,wait,consume_parity]
  case' inl => iterate 10 apply keepLeft
  case' inr => iterate 5 apply keepLeft
  all_goals
    apply second
    simp only [List.length_append,List.length_cons,List.length_nil,expect,stats,tensor,pick_width]
    omega

private theorem terminal (D : Setup S) (t : S.Thread) (i : Nat) (eq : i+1 = work D t)
    (pair : z = .q ∨ z = .g) :
    (drain D t i)[z.probeSlot D t (i+1)]? = some (z.probe t (i+1)) := by
  rcases pair with rfl | rfl <;> by_cases e : lane t = leader D t <;>
    simp only [probeSlot,ite_eq_left eq,↓reduceIte,reduceCtorEq,drain,wake,tensor,expect,picked,gate,
      pickWidth,e,wait,consume_parity] <;> rfl

theorem probe_index (_h : Active D t) (ok : z.Probe (work D t) i) :
    ((loadBook D t).turn (z.sectionNo (work D t) i))[z.probeSlot D t i]? =
      some (z.probe t i) := by
  rcases ok with ⟨rfl,lt⟩|⟨pair,pos,le⟩
  · simp only [loadBook,sectionNo,min_eq_left (show i+1 ≤ work D t from lt),↓reduceIte,
      Book.sandwich,probeSlot,lt.ne,slot,loading]
    by_cases cond : i < work D t-1
    · rw [ite_eq_left cond]
      simp only [step,wait,produce_parity]
      cases i <;> rfl
    rw [ite_eq_right cond,show work D t-1 = i by omega]
    simp only [drain,wait,produce_parity]
    cases i <;> rfl
  cases i with
  | zero => omega
  | succ i =>
    have ne : z ≠ .qt := by rcases pair with rfl|rfl <;> decide
    rw [sectionNo,ite_eq_right ne,loadBook]
    dsimp only
    rw [Book.sandwich]
    split
    · exact middle D t i (by omega) pair
    next =>
      rw [show work D t-1 = i by omega]
      exact terminal D t i (by omega) pair

theorem probe_get (h : Active D t) (role : warp t = 13) (ok : z.Probe (work D t) i) :
    (Main.actions D t)[z.probeAt D t i]? = some (z.probe t i) :=
  (load_exact D role).get ok.valid.bound (probe_index h ok)

theorem probe_order (h : Active D t) (p : z.Probe (work D t) i) (q : z.Probe (work D t) j)
    (lt : i < j) : z.probeAt D t i < z.probeAt D t j := by
  have hit := (List.getElem?_eq_some_iff.mp (probe_index h p)).1
  have sep : z.sectionNo (work D t) i < z.sectionNo (work D t) j := by
    rcases q with ⟨rfl,hj⟩|⟨rfl|rfl,_,hj⟩ <;> simp only [sectionNo,↓reduceIte,reduceCtorEq] <;> omega
  exact lt_of_lt_of_le (Book.apart _ sep hit) (Nat.le_add_right _ _)

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.probe_get
