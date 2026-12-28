import Kernels.FA4Backward.Main.ForwardArrival

/-! # Barrier 5 after allocation

The first visit of each of 416 participants has phase zero. In
warp 12 it follows allocation. In all other participating warps,
it immediately follows the common path. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {w z : Bool} {b : BarId}

theorem Tag.lt (u : Tag D t b i w) (lt : i < j) : phase D t b i < phase D t b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [phase]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · rw [ite_eq_left (show ∃ w, Tag D t b i w from ⟨_,u⟩)]; omega
    exact lt_of_lt_of_le (ih h) (Nat.le_add_right ..)

theorem Tag.unique (u : Tag D t b i w) (v : Tag D t b j z)
    (eq : phase D t b i = phase D t b j) : i = j := by
  rcases lt_trichotomy i j with lt|same|gt
  · exact ((u.lt lt).ne eq).elim
  · exact same
  exact ((v.lt gt).ne eq.symm).elim

open private Common program from Kernels.FA4Backward.Main.NamedPending in
theorem prefix_avoids (D : Setup S) (t : S.Thread) (lt : i < Forward.atTake D t)
    (tag : Tag D t 5 i w) : False := by
  obtain ⟨pc,ha⟩ := tag.2
  have common : Common t (.barrier t pc 5 (size 5) w) := by
    apply program D t
    have eq : actions D t = (prologue D t ++ [firstAction t]) ++ role D t := by
      rw [actions,List.append_assoc]; rfl
    rw [eq,List.getElem?_append_left (by simpa [Forward.atTake] using lt)] at ha
    exact List.mem_of_getElem? ha
  have ne : ∀ a, Common t a → point a ≠ some (.check pc 5) := by
    intro a ha
    cases ha <;> simp [point,fixed,elect,together,firstAction]
  exact ne _ common rfl

end Lachesis.Backward.Main.Named

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Warp Named

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
    {i j : Nat} {w : Bool} {x y : Point} {a b : Act}

def atGate (D : Setup S) (t : S.Thread) := atTake D t + if warp t = 12 then 1 else 0

theorem gate_at (D : Setup S) (st : Seat t 5) : Tag D t 5 (atGate D t) true := by
  refine ⟨nofun,?_⟩
  have limit : tid t < 416 := st.high
  have bound : warp t ≤ 12 := by unfold warp; omega
  unfold atGate atTake
  rw [actions,List.getElem?_append_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]
  unfold role
  by_cases low : warp t < 4
  · rw [ite_eq_left low,ite_eq_right (show warp t ≠ 12 by omega)]
    exact ⟨2880,rfl⟩
  rw [ite_eq_right low]

  by_cases mid : warp t < 12
  · rw [ite_eq_left mid,ite_eq_right (show warp t ≠ 12 by omega)]
    exact ⟨1614,rfl⟩
  have eq : warp t = 12 := by omega
  rw [ite_eq_left eq,ite_eq_right mid,ite_eq_left eq]
  exact ⟨762,rfl⟩

theorem phase_gate (D : Setup S) (t : S.Thread) : phase D t 5 (atGate D t) = 0 := by
  by_contra ne
  obtain ⟨j,lt,⟨w,tag⟩,_⟩ := previous
    (show phase D t 5 (atGate D t) = phase D t 5 (atGate D t) - 1 + 1 by omega)
  by_cases early : j < atTake D t
  · exact prefix_avoids D t early tag
  unfold atGate at lt
  split at lt
  · next hw =>
    have eq : j = atTake D t := by omega
    obtain ⟨pc,hp⟩ := tag.2
    rw [eq,take_at D hw] at hp
    have arg := congrArg (Option.bind · point) hp
    change some (Point.check 761 (Nat.pair 512 (base t+288))) =
      some (.check pc 5) at arg
    have no := (Point.check.inj (Option.some.inj arg)).2
    unfold Nat.pair at no
    split at no <;> omega
  omega

theorem slot_step (ha : (actions D t)[i]? = some a) :
    slot D t (i+1) = slot D t i + (point a).toList.length := by
  obtain ⟨hi,hi'⟩ := List.getElem?_eq_some_iff.mp ha

  unfold slot
  rw [List.take_succ_eq_append_getElem hi,hi',List.filterMap_append,List.length_append]
  cases hx : point a <;> simp [hx]

theorem slot_unique (ha : (actions D t)[i]? = some a) (hx : point a = some x)
    (hb : (actions D t)[j]? = some b) (hy : point b = some y)
    (same : slot D t i = slot D t j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((slot_lt ha hx lt).ne same).elim
  · exact eq
  exact ((slot_lt hb hy gt).ne same.symm).elim

theorem role_slot (D : Setup S) (t : S.Thread) :
    slot D t (atTake D t) = ((prologue D t).filterMap point).length + 1 := by
  have ha : (actions D t)[(prologue D t).length]? = some (firstAction t) := by
    rw [actions,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  rw [atTake,slot_step ha]
  unfold slot
  rw [actions,List.take_left]
  rfl

theorem gate_slot_eq (D : Setup S) (same : SameWarp t u) :
    slot D t (atGate D t) = slot D u (atGate D u) := by
  have eq : slot D t (atTake D t) = slot D u (atTake D u) := by
    rw [role_slot,role_slot,prologue_agree D same]
  unfold atGate
  rw [same.2.2]

  split
  · next hu =>
    have ht := same.2.2.trans hu
    rw [slot_step (take_at D ht),slot_step (take_at D hu),eq]
    simp only [Act.alloc,Alloc.request,point,Option.toList_some,List.length_singleton]
  exact eq

theorem gate_prior (h : Active D t) (before : σ.Earlier 1) :
    ∀ i < atGate D t, ¬Pending σ D t i := by
  intro i lt
  by_cases early : i < atTake D t
  · exact prior_common h before i early
  unfold atGate at lt
  split at lt
  · next ht =>
    rw [show i = atTake D t by omega]
    exact allocated h before ht
  omega

theorem gate_done (h : Active D t) (before : σ.Earlier 1) (st : Seat t 5) :
    ¬ Pending σ D t (atGate D t) := by
  apply barrier_ready h before st (gate_at D st)
  · intro u _ _ su
    exact ⟨_,_,gate_at D su,(phase_gate D u).trans (phase_gate D t).symm⟩
  intro u _ _ su j w tag eq v hv same n a x ha pt sync
  have atJ := tag.unique (gate_at D su) (eq.trans ((phase_gate D t).trans (phase_gate D u).symm))
  subst j
  have sv : Seat v 5 := by
    have lt : tid u < 416 := su.high
    have hw := same.2.2
    unfold warp at hw
    exact ⟨by decide,Nat.zero_le _,show tid v < 416 by omega⟩
  obtain ⟨pc,atG⟩ := (gate_at D sv).2
  obtain rfl := slot_unique ha pt atG rfl (sync.trans (gate_slot_eq D same))
  exact gate_prior hv before

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.gate_done
