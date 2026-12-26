import Kernels.TopkMask.RangeState
import Kernels.TopkMask.LaneTailMap

/-! # Which state word a turn can touch

Except for the progress counter at 3080, the setup stores only to
3084. A copy clears one bin, a digit can read, publish or clear a
bin and reset clears all three versions of it. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {op : Op Empty .thread} {o p i d b pc k j m l : Nat} {z : Record}

theorem state_inj (h : stateWord t o = stateWord t p) : o = p := by
  have head := congrArg (fun ls => ls[0]?) h
  simpa [stateWord] using head

private theorem offset_op {op' : Op Empty .thread}
    (h : Ev.acc ⟨stateWord t o,op⟩ = .acc ⟨stateWord t p,op'⟩) : o = p ∧ op = op' := by
  obtain ⟨eq,v⟩ := Access.mk.inj (Ev.acc.inj h)
  exact ⟨state_inj eq,v⟩

private theorem not_meet (meet : Lane.Meeting t m pc z)
    (own : (z.own[k]?).bind (·[j]?) = some (.acc ⟨stateWord t o,op⟩)) : False := by
  have first : (some t.1.val,Loc.heap 0 (3104*(t.2.1.val/3) + o + 0)) ∈ stateWord t o :=
    List.mem_cons_self
  rcases meet.place own first with bad|bad
  · rw [History.meet] at bad; cases bad
  · rw [History.bar] at bad; cases bad

private theorem not_signal {f spin threshold : Nat} {u v w : Val} (ne : o ≠ 3080)
    (hit : (pc,z) ∈ Signal.actions t f spin threshold u v w)
    (own : (z.own[k]?).bind (·[j]?) = some (.acc ⟨stateWord t o,op⟩)) : False := by
  unfold Signal.actions at hit
  split at hit
  · generalize eq : Ev.acc ⟨stateWord t o,op⟩ = x at own
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals
      have hx := Lane.mem_flat own
      simp [Action.add,Action.waiting] at hx
    · cases (eq.trans hx)
    · exact ne (offset_op (eq.trans hx)).1
    · rcases hx with h|h <;> exact ne (offset_op (eq.trans h)).1
  · cases hit

theorem Radix.Row.SetupAt.auxiliary {r : Radix.Row T i}
    (a : r.SetupAt pc e (.acc ⟨stateWord t o,op⟩)) (ne : o ≠ 3080) :
    o = 3084 ∧ pc = 366 ∧ t.2.1.val%3 = 0 ∧ t.2.2.val = 0 ∧
      op = .write (.strong .release .gpu) 0 := by
  have hit := List.mem_of_getElem? a.hit
  have own := a.own
  generalize a.z = z at hit own
  obtain ⟨u,v,n,y,w,b,c,eq⟩ := r.setup
  rw [eq] at hit
  simp only [List.mem_append] at hit
  rcases hit with (((((h|h)|h)|h)|h)|h)|h
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.keys) rfl h) own).elim
  · unfold Setup.initial at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have hx := Lane.mem_flat own
      generalize he : Ev.acc ⟨stateWord t o,op⟩ = x at hx
      change x ∈ (Action.writes .weak [Lane.sharedWord t 2048,Lane.sharedWord t 2052]
        [0,(T.seq.atRow i).value]).own.flatten at hx
      simp [Action.writes] at hx
      rcases hx with hx|hx <;> cases (he.trans hx)
    · cases h
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.seed) rfl h) own).elim
  · exact (not_signal ne h own).elim
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.startWait) rfl h) own).elim
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.aux) rfl h) own).elim
  · unfold Setup.aux at h
    split at h
    · rename_i lead
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨hp,rfl⟩
      · have hx := Lane.mem_flat own
        simp at hx
      · have hx := offset_op (List.mem_singleton.mp (Lane.mem_flat own))
        exact ⟨hx.1,hp,lead.1,lead.2,hx.2⟩
    · cases h

theorem Copy.Row.HandoffAt.erased {r : Copy.Row T i}
    (a : r.HandoffAt pc e (.acc ⟨stateWord t o,op⟩)) (ne : o ≠ 3080) :
    o = 4*t.2.2.val + 1024*((4*i+4)%3) ∧ pc = 194 ∧ t.2.1.val%3 = 0 ∧
      t.2.2.val < 256 ∧ op = .write .weak 0 := by
  have hit := List.mem_of_getElem? a.hit
  have own := a.own
  generalize a.z = z at hit own
  obtain ⟨u,v,n,w,b,eq⟩ := r.handoff
  rw [eq] at hit
  simp only [List.mem_append] at hit
  rcases hit with ((h|h)|h)|h
  · exact (not_signal ne h own).elim
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.copyWait) rfl h) own).elim
  · exact (not_meet (Lane.Meeting.of_item (pc := Site.copyClear) rfl h) own).elim
  · unfold Copy.erased at h
    split at h
    · rename_i act
      obtain ⟨hp,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have hx := offset_op (List.mem_singleton.mp (Lane.mem_flat own))
      exact ⟨hx.1,hp,act.1,act.2,hx.2⟩
    · cases h

theorem History.Trace.Finish.reset_bin (F : T.Finish)
    (hit : T.seq.done[j]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t o,op⟩)) (ne : o ≠ 3080) :
    k = 0 ∧ op = .write .weak 0 ∧ Reset.clears F.reply ∧ t.2.2.val < 256 ∧
      ∃ s < 3, o = 4*t.2.2.val + 1024*s ∧ j = F.flagPos+1+s := by
  obtain ⟨hk,h⟩ := F.touch hit own rfl
  rw [Nat.zero_add] at h
  generalize eq : stateWord t o = ls at h
  cases h with
  | bin clear lane hd => exact ⟨hk,rfl,clear,lane,_,hd,state_inj eq,rfl⟩
  | mark | release => exact (ne (state_inj eq)).elim
  | store | read =>
    have bad := congrArg (fun xs => xs[0]?) eq
    simp [Reset.flag,stateWord] at bad

theorem Radix.Access.bins {x : Ev (Option Nat × Loc)} {phase : Nat}
    (h : Radix.Access t i phase d b pc x)
    (eq : x = .acc ⟨stateWord t o,op⟩) (ne : o ≠ 3080) :
    t.2.2.val < 256 ∧
      ((o = 4*t.2.2.val+1024*((4*i+d)%3) ∧ b = 2 ∧ pc = 442) ∨
       (o = 4*t.2.2.val+1024*((4*i+d+1)%3) ∧ b = 2 ∧ pc = 452 ∧
         t.2.1.val % 3 = 0 ∧ op = .write .weak 0) ∨
       (o = 4*t.2.2.val+1024*((4*i+d)%3) ∧ b = 5 ∧ pc = 466 ∧ op.writes = false)) := by
  cases h
  case release => cases eq
  all_goals
    have addr := (Lachesis.Access.mk.inj (Ev.acc.inj eq)).1
    try
      have bad := congrArg (fun xs => xs[0]?) addr
      solve | simp [stateWord,Lane.sharedWord] at bad
  all_goals
    have off := state_inj addr
    try exact (ne off.symm).elim
  case publish hu _ _ => exact ⟨hu,.inl ⟨off.symm,rfl,rfl⟩⟩
  case clear hc hu => exact ⟨hu,.inr (.inl ⟨off.symm,rfl,rfl,hc,(offset_op eq).2.symm⟩)⟩
  case copy hu _ =>
    exact ⟨hu,.inr (.inr ⟨off.symm,rfl,rfl,by rw [←(offset_op eq).2]; rfl⟩)⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Radix.Row.SetupAt.auxiliary
#print axioms Lachesis.TopkMask.Copy.Row.HandoffAt.erased
#print axioms Lachesis.TopkMask.Radix.Access.bins
#print axioms Lachesis.TopkMask.History.Trace.Finish.reset_bin
