import Kernels.SparseScores.Least

/-! # The meetings and the block's barriers let the first of their waits go -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

/-- What meets is not one lane's alone. -/
theorem mem_mate {t u : Thread k} {x : Entry} (hx : x ∈ plan t) (hs : x.act.site.isSome) (hc : u.1 = t.1) (hw : wp u = wp t) : x ∈ plan u := by
  have h1 : x ∈ mts (plan t) := List.mem_filter.2 ⟨hx, hs⟩
  unfold plan at h1 ⊢
  rw [mts_prog k t.1 (wp t) _ (ln u = Elected k t.1 (wp t)) (ln t) (ln u)] at h1
  rw [hc, hw]
  exact (List.mem_filter.1 h1).1

/-- All come to a barrier of the block at one time. -/
theorem tau_bar {c w l : Nat} {e : Prop} [Decidable e] {y : Entry} {b : Bool} (hy : y ∈ prog k c w e l) (h : y.at_ k c = bkey (past k c) b) : tau k c w y = if b then 1000 * (2 * its k c + pre k c (its k c) + 10) else 52 := by
  have hp : 128 * (2 * its k c + pre k c (its k c)) + 1280 ≤ past k c := by unfold past; omega
  unfold Entry.at_ Entry.key bkey at h
  unfold tau
  rcases num_le hy with ⟨p1, n1⟩ | ⟨p1, n1⟩ | ⟨p1, n1⟩ <;> rw [p1] at h <;> simp only [p1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

/-- An entry's wait comes after its arrival. -/
theorem halt_late (h : Halt k d runs G D P ts F' t x i j acc b) (hs : x.act.site.isSome) : x.act.at_ < j := by
  rcases h.what with ⟨r, m, -, -, ha⟩ | ⟨-, hj, -⟩
  · have hb := h.blocks
    generalize x.act = a at ha hs
    cases ha <;> first | (cases hb; done) | (cases hs; done) | exact Nat.lt_succ_self _ | (simp only [Act.at_]; split at * <;> omega) | (simp only [Act.at_]; omega)
  · omega

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include hp hH hb hmin

/-- **At a meeting that is not later, every lane has come.** -/
theorem all_come (hx : x ∈ plan t) (hs : x.act.site.isSome) (hr : 8 * tau k t.1 (wp t) x ≤ rk k d runs P ts F' G b) (hc : u.1 = t.1) (hw : wp u = wp t) : Warp.Early G D u (.meet t.1 (wp t) full x.m) := by
  have hxu := mem_mate hx hs hc hw
  have hat : x.act.at_ ≤ 1 := by unfold Act.at_; split <;> omega
  rcases A.reach hp hH hb hmin hxu (by rw [hc, hw]; exact hr) with ⟨i, r, h1, h2⟩ | ⟨i, j, acc, b', h1, -⟩
  · obtain ⟨s, v, hv⟩ := Did.comes h1.is hs
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := x.act.at_) (j := 1) (x := .acc ⟨[.meet u.1 (wp u) full x.m], .rmw s .rendezvousArrive none v⟩) (by simp only [ownAt, A.in_runs h1.rec_, Option.bind_some]; exact hv)
    rw [hc, hw] at he
    exact ⟨e, _, _, s, v, h2 _ _ _ he, hat, he⟩
  · obtain ⟨a, s, v, h3, h4⟩ := h1.come hs (A.halt_late h1 hs)
    rw [hc, hw] at h4
    exact ⟨a, _, _, s, v, h3, hat, h4⟩

/-- A warp's meeting. -/
theorem meet_goes (h : Halt k d runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) w⟩ b) (hs : x.act.site.isSome) : G.AnswersLast H b := by
  refine Warp.answer A.set.apart A.isRuns A.he A.hh hp hH h.ev (fun u hc hw _ => A.all_come hp hH hb hmin (A.came_mem h.came) hs ?_ hc hw) (.inl (A.set.peers t).symm)
  rw [A.rk_halt h]; omega

omit hp hH hb hmin in
/-- The lane that allocates comes to its meeting once more, before it waits for that. -/
theorem again {rc : Rec} {q : Nat} (hs : Seen k d runs P ts u i x rc) (hq : x.act = .alloc q) (h0 : ln u = 0) : ∃ (j9 : Nat) (v : Val), 1 < j9 ∧ (rc.own[j9]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .rmw .weak .rendezvousArrive none v⟩) ∧
    ∀ (j m : Nat) (w : Val), (rc.own[j]?).bind (·[m]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .read .weak (.wait (.reached 33)) w⟩) → j9 < j := by
  have hd := hs.is
  unfold Is at hd; rw [hq] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | @allocLead _ _ _ _ x9 _ _ =>
    refine ⟨5, x9, by decide, rfl, fun j m w h => ?_⟩
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met, allocLast, allocAgain] at h ⊢

/-- The end of an allocation. -/
theorem last_goes {q : Nat} {w : Val} (h : Halt k d runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read .weak (.wait (.reached 33)) w⟩ b) (hq : x.act = .alloc q) : G.AnswersLast H b := by
  have hs : x.act.site.isSome := by rw [hq]; rfl
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 5 := A.rk_halt h
  refine Warp.answer A.set.apart A.isRuns A.he A.hh hp hH h.ev (fun u hc hw _ => A.all_come hp hH hb hmin (A.came_mem h.came) hs (by omega) hc hw) (.inr ⟨by rw [A.set.peers t], ?_⟩)
  have h8 := A.set.wp_lt t
  let u : Thread k := (t.1, ⟨32 * wp t, by rw [A.set.nthreads]; omega⟩)
  have hw : wp u = wp t := by change 32 * wp t / 32 = wp t; omega
  have h0 : ln u = 0 := by change 32 * wp t % 32 = 0; omega
  have hxu := mem_mate (A.came_mem h.came) hs (u := u) rfl hw
  have fin {i j9 : Nat} {rc : Rec} {v : Val} (hs' : Seen k d runs P ts u i x rc) (h9 : 1 < j9) (hv : (rc.own[j9]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .rmw .weak .rendezvousArrive none v⟩)) (hd : ∀ e v, G.ev e = .own u (u, i) j9 v → D e) : Warp.Extra G D (.meet t.1 (t.2.val / 32) full x.m) := by
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := j9) (j := 0) (by simp only [ownAt, A.in_runs hs'.rec_, Option.bind_some]; exact hv)
    refine ⟨e, u, (u, i), j9, .weak, v, hd _ _ he, h9, ?_⟩
    rw [hw] at he; exact he
  rcases A.reach hp hH hb hmin hxu (by rw [hw]; change 8 * tau k t.1 (wp t) x ≤ _; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc, b', h1, h2⟩
  · obtain ⟨j9, v, h9, hv, -⟩ := A.again h1 hq h0
    exact fin h1 h9 hv fun e v he => h2 _ _ _ he
  · have h3 : 5 ≤ sub acc.op := by rw [hr, hw] at h2; change 8 * tau k t.1 (wp t) x + 5 ≤ 8 * tau k t.1 (wp t) x + _ at h2; omega
    rcases h1.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
    · obtain ⟨j9, v, h9, hv, hlt⟩ := A.again hs' hq h0
      have : ∃ w, acc = ⟨[.meet u.1 (wp u) full x.m], .read .weak (.wait (.reached 33)) w⟩ := by
        have hbl := h1.blocks
        rw [hq] at ha
        cases ha <;> first | exact ⟨_, rfl⟩ | (cases hbl; done) | (exfalso; simp [sub] at h3; done)
      obtain ⟨w', rfl⟩ := this
      exact fin hs' h9 hv fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, hlt _ _ _ hm⟩)
    · simp [sub] at h3

/-- A barrier of the block. -/
theorem gate_goes {v : Val} {n l n0 : Nat} {q0 : Fin 16} (h : Halt k d runs G D P ts F' t x i 3 ⟨[.bar t.1 q0], .read (.strong .acquire .cta) (.wait (.past n)) v⟩ b) (ha : x.act = .bar l q0 n0) {rc : Rec} (hs : Seen k d runs P ts t i x rc) (hm : (rc.own[3]?).bind (·[m]?) = some (Ev.acc ⟨[.bar t.1 q0], .read (.strong .acquire .cta) (.wait (.past n)) v⟩)) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 1 := A.rk_halt h
  obtain ⟨b1, rfl, rfl, hw, hat⟩ := W.bar_entry hs ha
  obtain ⟨u0, v0, h2, h3⟩ := W.bar_rec hs ha
  have hnu : n = u0.phase := by rw [h3] at hm; rcases m with _ | m <;> simp at hm; exact hm.1.symm
  obtain ⟨a, hea⟩ := A.he.own_event (t := t) (i := i) (k := 2) (j := 0) (x := barA t.1 b1 u0) (by simp only [ownAt, A.in_runs hs.rec_, Option.bind_some, h2]; rfl)
  have hda := A.done_before hb h.ev hea (.inr ⟨rfl, by decide⟩)
  have Da : Do k d runs P ts H t x i 2 (barA t.1 b1 u0) ⟨a, hda⟩ := ⟨⟨_, hs⟩, (ev_iff hp _).2 hea⟩
  have harr : (gates k d runs P ts H).arr (t.1.val, b1) 0 t.2.val ⟨a, hda⟩ := ⟨rfl, t, x, i, u0, l, rfl, rfl, hw, ha, Da⟩
  obtain ⟨z0, hz⟩ := W.gate_word (e := ⟨a, hda⟩) (c := t.1) (b := b1) (by simp [Exec.In, Exec.fp, Da.ev, Ev.fp]) (not_init_own Da.ev)
  refine Plan.Rules.bar_answer W.gate_rules hH hz rfl (fun l => ?_) harr ⟨t, (t, i), 3, [.bar t.1 (bid b1)], .cta, v, ?_⟩ fun p hp128 => ?_
  · have := hz.arr _ ⟨_, _, harr⟩ l
    rw [← this]; simp [Exec.In, Exec.fp, Da.ev, h.ev, Ev.fp]
  · rw [h.ev, hnu]; simp [Exec.rv, acc?, Da.ev, Op.mapR, Op.rv?]
  · change p < btot b1 at hp128
    have h512 : p < 512 ∧ (b1 = true → p < 384) := by rw [btot_eq] at hp128; cases b1 <;> simp at hp128 ⊢ <;> omega
    let u : Thread k := (t.1, ⟨p, by rw [A.set.nthreads]; omega⟩)
    have hwu : b1 = true → wp u < 12 := fun h => by change p / 32 < 12; have := h512.2 h; omega
    obtain ⟨y, hy, ⟨l', hya⟩, h5⟩ := Play.bar_plan u b1 hwu
    have htau : tau k u.1 (wp u) y = tau k t.1 (wp t) x := by rw [tau_bar hy h5, tau_bar (A.came_mem h.came) hat]
    have fin {i : Nat} {r : Rec} (hs' : Seen k d runs P ts u i y r) (hd : ∀ e v, G.ev e = .own u (u, i) 2 v → D e) : ∃ a, (gates k d runs P ts H).arr (t.1.val, b1) 0 p a := by
      obtain ⟨u1, v1, g2, -⟩ := W.bar_rec hs' hya
      obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := 2) (j := 0) (x := barA u.1 b1 u1) (by simp only [ownAt, A.in_runs hs'.rec_, Option.bind_some, g2]; rfl)
      exact ⟨⟨e, hd _ _ he⟩, rfl, u, y, i, u1, l', rfl, rfl, hwu, hya, ⟨_, hs'⟩, (ev_iff hp _).2 he⟩
    rcases A.reach hp hH hb hmin hy (by rw [htau]; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc, b', h1, h2⟩
    · exact fin h1 fun e v he => h2 _ _ _ he
    · have h3' : 1 ≤ sub acc.op := by omega
      rcases h1.what with ⟨r, m, hs', hm, ha'⟩ | ⟨-, -, s, v, rfl⟩
      · have hj : j' = 3 := by
          have hbl := h1.blocks
          rw [hya] at ha'
          cases ha' <;> first | rfl | (cases hbl; done) | (exfalso; simp [sub] at h3'; done)
        subst hj
        exact fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, by decide⟩)
      · simp [sub] at h3'
end Hang
end Lachesis.SparseScores.Pf
