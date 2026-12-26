import Kernels.TopkMask.RangeSlot

/-! # Dynamic-array slots and the reset flag

The key array starts at byte 2080. The only reads at or above the
boundary come from a scalar visit of the radix or count loop. -/

namespace Lachesis.TopkMask.SharedHead
open Front VectorPass
set_option Elab.async false
variable {S : Launches} {t : S.Thread} {x : Ev (Option Nat × Loc)}
    {name : String} {o n pc k j b m r i phase d : Nat} {xs : Actions} {z : Record}

variable (h : SharedHead t x name o)
include h

theorem finish (shape : Reset.Finish t phase m xs) (hit : (pc,z) ∈ xs)
    (own : (z.own[k]?).bind (·[j]?) = some x) : name = flagName := by
  obtain ⟨v,ticket,w,p,u,rfl⟩ := shape
  simp only [List.mem_append,Reset.ending] at hit
  rcases hit with ((g|g)|g)|((g|g)|g)
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.last) rfl g) own).elim
  · unfold Reset.wrote at g
    split at g
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
      rcases g with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      all_goals
        have hx := Lane.mem_flat own
        simp [Action.add,Action.writes] at hx
        subst x
        first | exact (Loc.byte.inj (Prod.mk.inj (Option.some.inj h)).2).1.symm | cases h
    · cases g
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.flag) rfl g) own).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
    have hx := Lane.mem_flat own
    simp [Action.reads] at hx
    subst x
    exact (Loc.byte.inj (Prod.mk.inj (Option.some.inj h)).2).1.symm
  · split at g
    · simp only [List.mem_append] at g
      rcases g with (g|g)|g
      · unfold Reset.bins at g
        split at g
        · obtain ⟨_,_,eq⟩ := List.mem_map.mp g
          obtain ⟨_,rfl⟩ := Prod.mk.inj eq
          have hx := Lane.mem_flat own
          simp [Action.writes] at hx
          subst x
          cases h
        · cases g
      · exact (h.meeting (Lane.Meeting.of_item (pc := Site.cleared) rfl g) own).elim
      · unfold Reset.released at g
        split at g
        · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
          rcases g with ⟨_,rfl⟩|⟨_,rfl⟩
          all_goals
            have hx := Lane.mem_flat own
            simp [Action.writes] at hx
            subst x
            cases h
        · cases g
    · cases g
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
    have hx := Lane.mem_flat own
    simp at hx
    subst x
    cases h

theorem staging {a : Replies} (hit : (Stage.script t r Script.finish m a)[i]? = some (pc,z))
    (own : (z.own[k]?).bind (·[j]?) = some x) :
    name = smem ∧ o%4 = 0 ∧ 2080 ≤ o ∧ ∃ ls v, x = .acc ⟨ls,.write .weak v⟩ := by
  obtain ⟨v,_,_,⟨_,_,_,rfl⟩|⟨e,_,_,_,_,rfl⟩⟩ := Stage.classify hit own
  · cases h
  · obtain ⟨rfl,rfl⟩ := smem_eq (n := 2080 + 4*cursor 4 t.2.2.val v + e*4) h
    exact ⟨rfl,by omega,by omega,_,_,rfl⟩

omit h in
private theorem key_at {v : Val} {a : Nat} (bound : a < Lane.countVisits t)
    (hh : SharedHead t (.acc ⟨Lane.keyWord t a,.read .weak .ret v⟩) name o) :
    name = smem ∧ o%4 = 0 ∧
      (2080 ≤ o → ∃ j < Lane.countVisits t, ∃ y,
        (Ev.acc ⟨Lane.keyWord t a,.read .weak .ret v⟩) =
          .acc ⟨Lane.keyWord t j,.read .weak .ret y⟩) := by
  obtain ⟨rfl,rfl⟩ := smem_eq (n := 2080 + 4*cursor 1 t.2.2.val a) hh
  exact ⟨rfl,by omega,fun _ => ⟨a,bound,v,rfl⟩⟩

theorem digit (a : Radix.Access t i phase d b pc x) :
    name = smem ∧ o%4 = 0 ∧
      (2080 ≤ o → ∃ j < Lane.countVisits t, ∃ y, x = .acc ⟨Lane.keyWord t j,.read .weak .ret y⟩) := by
  cases a
  case key hj v => exact key_at hj h
  all_goals first
    | solve | cases h
    | obtain ⟨rfl,rfl⟩ := smem_eq h
      refine ⟨rfl,by omega,fun ge => ?_⟩
      omega

theorem mask (shape : Lane.Mask t r m xs) (hit : (pc,z) ∈ xs)
    (own : (z.own[k]?).bind (·[j]?) = some x) :
    name = smem ∧ o%4 = 0 ∧
      (2080 ≤ o → ∃ j < Lane.countVisits t, ∃ y, x = .acc ⟨Lane.keyWord t j,.read .weak .ret y⟩) := by
  obtain ⟨y,p,u,q,steps,extra,w,a,len,sites,ex,rfl⟩ := shape
  simp only [List.mem_append] at hit
  rcases hit with (((((g|g)|g)|g)|g)|g)|g
  · rcases List.mem_cons.mp g with eq|g
    · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      have hx := Lane.mem_flat own
      simp [Action.reads] at hx
      subst x
      obtain ⟨rfl,rfl⟩ := smem_eq h
      exact ⟨rfl,rfl,by omega⟩
    · split at g
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
        have hx := Lane.mem_flat own
        simp [Action.writes] at hx
        subst x
        obtain ⟨rfl,rfl⟩ := smem_eq h
        exact ⟨rfl,rfl,by omega⟩
      · cases g
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.pivot) rfl g) own).elim
  · obtain ⟨s,hs,eq⟩ := List.mem_map.mp g
    obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    have hx := Lane.mem_flat own
    simp [Action.reads] at hx
    subst x
    exact key_at (List.mem_range.mp hs) h
  · obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp g
    have lt : a < 5 := by rw [←len]; exact (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨_,_,_,_,eq,rep⟩ := sites a lt
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans eq))
    exact (h.meeting (Lane.Meeting.of_reply lt rep) own).elim
  · rcases ex with rfl|⟨_,_,_,_,_,rfl⟩
    · cases g
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
    have hx := Lane.mem_flat own
    simp [Lane.atom,Action.add] at hx
    subst x
    obtain ⟨rfl,rfl⟩ := smem_eq h
    exact ⟨rfl,rfl,by omega⟩
  · exact (h.meeting (Lane.Meeting.of_item (pc := Site.totals) rfl g) own).elim
  · exact (h.outputs (Lane.outputs t _ _ _ a) g own).elim

end Lachesis.TopkMask.SharedHead
#print axioms Lachesis.TopkMask.SharedHead.finish
#print axioms Lachesis.TopkMask.SharedHead.digit
#print axioms Lachesis.TopkMask.SharedHead.mask
