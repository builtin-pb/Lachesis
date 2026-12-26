import Kernels.TopkMask.RangeParts

/-! # The two counter instructions of one signal

Only the leader issues them. The stage of the poll is retained,
including an execution cut between the test and the wait. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {op : Op Empty .thread} {z : Record}
    {i d b pc k j l m phase : Nat}

namespace Signal

theorem position {f spin threshold : Nat} {u v w : Val}
    (hit : (actions t f spin threshold u v w)[j]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t 3080,op⟩)) :
    t.2.2.val = 0 ∧ ((j = 1 ∧ k = 0) ∨ (j = 2 ∧ (k = 0 ∨ k = 1))) := by
  unfold actions at hit
  split at hit
  · rename_i lead
    refine ⟨lead,?_⟩
    have hj := (List.getElem?_eq_some_iff.mp hit).1
    simp only [List.length_cons,List.length_nil] at hj
    interval_cases j <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq,Prod.mk.injEq] at hit
    · obtain ⟨_,rfl⟩ := hit
      have hx := Lane.mem_flat own
      simp at hx
    · obtain ⟨_,rfl⟩ := hit
      exact .inl ⟨rfl,(VectorPass.one_stage own).1⟩
    · obtain ⟨_,rfl⟩ := hit
      obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp own
      have lt : k < 2 := (List.getElem?_eq_some_iff.mp h).1
      exact .inr ⟨rfl,by omega⟩
  · simp at hit

private theorem no_bar {p : Nat} {v : Told} (line : Lane.IsBar p) (h : (pc,z) ∈ Bar.item t p m v)
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t 3080,op⟩)) : False := by
  have first : (some t.1.val,Loc.heap 0 (3104*(t.2.1.val/3)+3080+0)) ∈ stateWord t 3080 :=
    List.mem_cons_self
  rcases (Lane.Meeting.of_item line h).place own first with bad|bad
  · rw [History.meet] at bad; cases bad
  · rw [History.bar] at bad; cases bad

theorem setup {r : Radix.Row T i} (a : r.SetupAt pc e (.acc ⟨stateWord t 3080,op⟩)) :
    t.2.2.val = 0 ∧ ((a.j = 4 ∧ a.k = 0) ∨ (a.j = 5 ∧ (a.k = 0 ∨ a.k = 1))) := by
  obtain ⟨u,v,n,y,w,b,c,eq⟩ := r.setup
  let m := (T.seq.atRow i).meets
  let pre := Bar.item t Site.keys m u ++ Setup.initial t (T.seq.atRow i).value ++
    Bar.item t Site.seed (m+1) v
  let sig := actions t 352 358 (3*((T.seq.atRow i).phase+1)) n y w
  let post := Bar.item t Site.startWait (m+2) b ++ Bar.item t Site.aux (m+3) c ++ Setup.aux t
  have dec : r.first = pre ++ sig ++ post := by rw [eq]; simp only [pre,sig,post,m,List.append_assoc]
  have hit := a.hit
  have own := a.own
  rw [dec] at hit
  have after : a.j < (pre ++ sig).length := by
    by_contra! le
    rw [List.getElem?_append_right le] at hit
    have mem := List.mem_of_getElem? hit
    simp only [post,List.mem_append] at mem
    rcases mem with (h|h)|h
    · exact no_bar (p := Site.startWait) rfl h own
    · exact no_bar (p := Site.aux) rfl h own
    · unfold Setup.aux at h
      split at h
      · generalize a.z = z at h own
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
        · have hx := Lane.mem_flat own
          simp at hx
        · have hx : Ev.acc ⟨stateWord t 3080,op⟩ =
              .acc ⟨stateWord t 3084,.write (.strong .release .gpu) 0⟩ :=
            List.mem_singleton.mp (Lane.mem_flat own)
          have := state_inj (Access.mk.inj (Ev.acc.inj hx)).1
          omega
      · cases h
  rw [List.getElem?_append_left after] at hit
  have before : pre.length ≤ a.j := by
    by_contra! lt
    rw [List.getElem?_append_left lt] at hit
    have mem := List.mem_of_getElem? hit
    simp only [pre,List.mem_append] at mem
    rcases mem with (h|h)|h
    · exact no_bar (p := Site.keys) rfl h own
    · unfold Setup.initial at h
      split at h
      · generalize a.z = z at h own
        obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        have hx := Lane.mem_flat own
        generalize he : Ev.acc ⟨stateWord t 3080,op⟩ = x at hx
        change x ∈ (Action.writes .weak [Lane.sharedWord t 2048,Lane.sharedWord t 2052]
          [0,(T.seq.atRow i).value]).own.flatten at hx
        simp [Action.writes] at hx
        rcases hx with hx|hx <;> cases (he.trans hx)
      · cases h
    · exact no_bar (p := Site.seed) rfl h own
  rw [List.getElem?_append_right before] at hit
  obtain ⟨lead,pos⟩ := position hit own
  have size : pre.length = 3 := by unfold pre; rw [Setup.initial,ite_eq_left lead]; rfl
  exact ⟨lead,by omega⟩

theorem handoff {r : Copy.Row T i} (a : r.HandoffAt pc e (.acc ⟨stateWord t 3080,op⟩)) :
    t.2.2.val = 0 ∧ ((a.j = 1 ∧ a.k = 0) ∨ (a.j = 2 ∧ (a.k = 0 ∨ a.k = 1))) := by
  obtain ⟨v,x,y,b,c,eq⟩ := r.handoff
  let sig := actions t 174 181 (3*((T.seq.atRow i).phase+1)) v x y
  have hit := a.hit
  have own := a.own
  rw [eq,List.append_assoc,List.append_assoc] at hit
  by_cases lt : a.j < sig.length
  · rw [List.getElem?_append_left lt] at hit
    exact position hit own
  rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hit
  have h := List.mem_of_getElem? hit
  simp only [List.mem_append] at h
  rcases h with h|h|h
  · exact (no_bar (p := Site.copyWait) rfl h own).elim
  · exact (no_bar (p := Site.copyClear) rfl h own).elim
  · unfold Copy.erased at h
    split at h
    · rename_i act
      generalize a.z = z at h own
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have hx : Ev.acc ⟨stateWord t 3080,op⟩ =
          .acc ⟨stateWord t (4*t.2.2.val + 1024 * ((4*i+4)%3)),.write .weak 0⟩ :=
        List.mem_singleton.mp (Lane.mem_flat own)
      have := state_inj (Access.mk.inj (Ev.acc.inj hx)).1
      omega
    · cases h

private theorem third {x : Ev (Option Nat × Loc)} (h : Radix.Access t i phase d b pc x)
    (eq : x = .acc ⟨stateWord t 3080,op⟩) : b = 3 := by
  cases h
  case release => cases eq
  all_goals
    first
    | rfl
    | have addr := (Access.mk.inj (Ev.acc.inj eq)).1
      have bad := congrArg (fun xs => xs[0]?) addr
      simp [stateWord,Lane.sharedWord,Radix.Scan.offset] at bad
  all_goals omega

theorem digit {r : Radix.Row T i} (a : r.At d b pc e (.acc ⟨stateWord t 3080,op⟩)) :
    b = 3 ∧ t.2.2.val = 0 ∧
      ((a.j = 1 ∧ a.k = 0) ∨ (a.j = 2 ∧ (a.k = 0 ∨ a.k = 1))) := by
  obtain rfl := third a.access rfl
  have h := a.hit
  rw [Radix.Row.segment,Radix.PassData.segment] at h
  exact ⟨rfl,position h a.own⟩

end Signal
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Signal.setup
#print axioms Lachesis.TopkMask.Signal.handoff
#print axioms Lachesis.TopkMask.Signal.digit
