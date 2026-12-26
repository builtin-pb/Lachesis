import Kernels.TopkMask.RangeMaskAllowed
import Kernels.TopkMask.BeforeDigits
import Kernels.TopkMask.ResetTape

/-! # The record used between blocks

The progress increment, zeroing the auxiliary counter, and the final
clear only write inside the block group's record. The prefix and the
last-arrival flag are local to a block. -/

namespace Lachesis.TopkMask.History.Allowed
open Front Exec

variable {S : Launches} {t : S.Thread} {H : History S} {E : H.E}
    {n m pc i j k phase : Nat} {x : Ev (Option Nat × Loc)} {z : Record}
    {l : Option Nat × Loc} {xs : Actions}

private theorem singleton {e : Ev (Option Nat × Loc)}
    (own : ([[e]][k]?).bind (·[j]?) = some x) : x = e := by
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp own
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  exact List.mem_singleton.mp (List.mem_of_getElem? hj)

theorem of_store {w o : Nat} {s : Strength Wr}
    (he : H.X.ev E = .own t (t,n) k x)
    (own : ((Action.writes s [stateWord t o] [w]).own[k]?).bind (·[j]?) = some x)
    (ho : o + 4 ≤ 3104) (hal : o % 4 = 0) : H.StateAccess E t := by
  have hx := Lane.mem_flat own
  simp [Action.writes] at hx
  subst x
  exact state he ho hal

theorem of_signal {f spin threshold : Nat} {a v w : Val}
    (hm : H.X.IsMemOp E) (he : H.X.ev E = .own t (t,n) k x)
    (hit : (pc,z) ∈ Signal.actions t f spin threshold a v w)
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  unfold Signal.actions at hit
  split at hit
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · obtain rfl := singleton own
      simp [IsMemOp,Reads,Writes,acc?,he] at hm
    · obtain rfl := singleton own
      exact state he (by decide) rfl
    · have hx := Lane.mem_flat own
      simp [Action.waiting] at hx
      rcases hx with rfl | rfl <;> exact state he (by decide) rfl
  · cases hit

theorem of_handoff {round : Nat}
    (hm : H.X.IsMemOp E) (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (shape : Copy.Handoff t round phase m xs)
    (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  obtain ⟨a,u,v,b,c,rfl⟩ := shape
  have mem := List.mem_of_getElem? hit
  simp only [List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact of_signal hm he h own
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.copyWait) rfl h) own
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.copyClear) rfl h) own
  · unfold Copy.erased at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact of_store he own (by omega) (by omega)
    · cases h

theorem of_start {limit : Nat}
    (hm : H.X.IsMemOp E) (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (shape : Setup.Start t limit phase m xs)
    (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  obtain ⟨u,v,a,y,w,b,c,rfl⟩ := shape
  have mem := List.mem_of_getElem? hit
  simp only [List.mem_append] at mem
  rcases mem with (((((h|h)|h)|h)|h)|h)|h
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.keys) rfl h) own
  · unfold Setup.initial at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have hx := Lane.mem_flat own
      change x ∈ (Action.writes .weak [Lane.sharedWord t 2048,Lane.sharedWord t 2052]
        [0,limit]).own.flatten at hx
      simp [Action.writes] at hx
      rcases hx with rfl|rfl <;> exact of_shared hl hg he
    · cases h
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.seed) rfl h) own
  · exact of_signal hm he h own
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.startWait) rfl h) own
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.aux) rfl h) own
  · unfold Setup.aux at h
    split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
      · obtain rfl := singleton own
        simp [IsMemOp,Reads,Writes,acc?,he] at hm
      · exact of_store he own (by decide) rfl
    · cases h

private theorem of_ending {reply : Told × Pick} {last : Told}
    (hm : H.X.IsMemOp E) (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x)
    (hit : (pc,z) ∈ Reset.ending t m reply last)
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  simp only [Reset.ending,List.mem_append] at hit
  rcases hit with (h|h)|h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    obtain rfl := singleton own
    exact of_flag hl hg he
  · split at h
    · simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · unfold Reset.bins at h
        split at h
        · obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
          have := List.mem_range.mp ha
          obtain ⟨_,rfl⟩ := Prod.mk.inj eq
          exact of_store he own (by omega) (by omega)
        · cases h
      · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.cleared) rfl h) own
      · unfold Reset.released at h
        split at h
        · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
          rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
          · obtain rfl := singleton own
            simp [IsMemOp,Reads,Writes,acc?,he] at hm
          · exact of_store he own (by decide) rfl
        · cases h
    · cases h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    obtain rfl := singleton own
    simp [IsMemOp,Reads,Writes,acc?,he] at hm

theorem of_finish
    (hm : H.X.IsMemOp E) (hl : H.X.In E l) (hg : H.X.space l = .global)
    (he : H.X.ev E = .own t (t,n) k x) (shape : Reset.Finish t phase m xs)
    (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  obtain ⟨v,ticket,w,reply,last,rfl⟩ := shape
  have mem := List.mem_of_getElem? hit
  simp only [List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.last) rfl h) own
  · unfold Reset.wrote at h
    split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · obtain rfl := singleton own
        simp [IsMemOp,Reads,Writes,acc?,he] at hm
      · obtain rfl := singleton own
        exact state he (by decide) rfl
      · have hx := Lane.mem_flat own
        simp [Action.writes] at hx
        subst x
        exact of_flag hl hg he
      · obtain rfl := singleton own
        simp [IsMemOp,Reads,Writes,acc?,he] at hm
    · cases h
  · exact of_meeting hl hg he (Lane.Meeting.of_item (pc := Site.flag) rfl h) own
  · exact of_ending hm hl hg he h own

end Lachesis.TopkMask.History.Allowed
#print axioms Lachesis.TopkMask.History.Allowed.of_finish
#print axioms Lachesis.TopkMask.History.Allowed.of_handoff
#print axioms Lachesis.TopkMask.History.Allowed.of_start
