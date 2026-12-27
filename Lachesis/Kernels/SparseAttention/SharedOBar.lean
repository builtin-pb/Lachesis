import Kernels.SparseAttention.SharedOMeet

/-! # Pair and four-warp barrier turns -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {pc m x y i : Nat} {s z : Frame} {q : Tree} {u : Told} {b a : Bar}

private theorem update (hr : (H.runs t)[i]? = some (Named.record t m pc b u))
    (h : turn (H.runs t) t.1 a i = x) :
    turn (H.runs t) t.1 a (i+1) = if b = a then x+1 else x := by
  split
  · subst a
    rw [turn_succ hr (b := b) (c := t.1) (u := u.own 2) (v := u.own 3) ⟨rfl,rfl⟩,h]
  · exact (no_turn hr (other (by assumption))).trans h

theorem bar
    (pair : (if b = Soft.sync (wp t) then s.x+1 else s.x) = z.x)
    (full : (if b = .all then s.y+1 else s.y) = z.y)
    (sent : s.sends = z.sends) (window : z.window = s.window)
    (clear : s.clear = true)
    (time : b = .all → s.sends = .drained ∨ OutputBell H t s)
    (more : Checks H t z q) : Checks H t s (Tree.bar t pc b q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro m u _ _ rfl
  refine ⟨meetSite ?_,fun good => ?_⟩
  · refine fun h => ⟨clear,time ?_⟩
    obtain ⟨st,v,h,mem⟩ := h
    unfold Tree.meetRecord at h
    split at h
    · obtain rfl := Option.some.inj h
      have eq := (List.mem_singleton.mp mem).symm
      have ids := congrArg Ev.fp eq
      exact id_inj (Loc.bar.inj (List.cons.inj ids).1).2
    · contradiction
  · rw [(Tree.meetRecord_ok good).2.2.2]
    change Step H t s z none (Named.record t m pc b u)
    refine carry (fun _ hr h => (update hr h).trans pair)
      (fun _ hr h => (update hr h).trans full)
      (fun _ => .inr ⟨clear,by simp [Chunk,Named.record,Tree.met]⟩)
      (.inr ⟨by simp [Bulk,Named.record,Tree.met],.inl sent⟩) ?_
    unfold Opens
    rw [window]
    exact nonstore s (by simp [Door,Named.record,Tree.met,CLC.waited])
      (r := Named.record t m pc b u) rfl

theorem separate (w : Nat) : Soft.sync w ≠ .all := by
  unfold Soft.sync
  split <;> decide

theorem pair (more : Checks H t (base (x+1) y) q) :
    Checks H t (base x y) (Tree.bar t pc (Soft.sync (wp t)) q) :=
  bar (z := base (x+1) y) (by simp [base]) (by simp [base,separate]) rfl rfl rfl (fun _ => .inl rfl) more

theorem full (more : Checks H t (base x (y+1)) q) :
    Checks H t (base x y) (Tree.bar t pc .all q) :=
  bar (z := base x (y+1)) (by simp [base,(separate (wp t)).symm]) rfl rfl rfl rfl (fun _ => .inl rfl) more

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.full
