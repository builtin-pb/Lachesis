import Kernels.FA4Causal.Hang

/-! # The first wait that never ends has what it waits for -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call}

/-- The lanes of a warp are in the same meetings. -/
theorem mem_mate {runs : Thread k → List Rec} {t u : Thread k} {x : Item} (hx : x ∈ plan q runs t) (hs : x.act.site.isSome) (hc : u.1 = t.1) (hw : wp u = wp t) : x ∈ plan q runs u := by
  have h := meeting_at hs hx
  rw [meets_prog (l' := ln u)] at h
  have h := item_of_meet (m := 0) h
  rw [Nat.sub_zero, Nat.zero_add] at h
  unfold plan
  rw [hc, hw]; exact h

/-- An item is known by its entry. -/
theorem item_one {runs : Thread k → List Rec} {t : Thread k} (hw : wp t < 16) {x y : Item} (hx : x ∈ plan q runs t) (hy : y ∈ plan q runs t) (h : x.place = y.place) : x = y := by
  have hm := entry_mem hx
  obtain ⟨F1, F2, e⟩ := List.append_of_mem hm
  have h1 := item_at hw e hx rfl
  have h2 := item_at hw e hy h.symm
  have h3 := place_one hw hm (entry_mem hy) h
  cases x; cases y; simp only at h1 h2 h3; subst h3; rw [h1, h2]

/-- What a record waits for at its meeting: all lanes, or, in an allocation, the leading one once more. -/
theorem Did.waits {c w l m m' n j j' : Nat} {a : Act} {r : Rec} {s : Strength Rd} {v : Val} (h : Did k q c w l m a r) (hj : (r.own[j]?).bind (·[j']?) = some (.acc ⟨[.meet c w full m'], .read s (.wait (.reached n)) v⟩)) : m' = m ∧ a.site.isSome ∧ a.at_ < j ∧ (n = 32 ∨ n = 33 ∧ j = (if l = 0 then 6 else 2) ∧ ∃ p, a = .alloc p) := by
  have two {site arg j : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hj : ((met c w m site arg ord told ++ rest)[j]?).bind (·[j']?) = some (.acc ⟨[.meet c w full m'], .read s (.wait (.reached n)) v⟩)) : (m' = m ∧ j = 1 ∧ n = 32) ∨ ∃ j0, j = j0 + 2 ∧ (rest[j0]?).bind (·[j']?) = some (.acc ⟨[.meet c w full m'], .read s (.wait (.reached n)) v⟩) := by
    rcases j with _ | _ | j
    · rcases j' with _ | _ | j' <;> simp [met] at hj
    · rcases j' with _ | j' <;> simp [met] at hj; exact .inl ⟨hj.1.symm, rfl, hj.2.2.1.symm⟩
    · exact .inr ⟨j, rfl, by simpa [met] using hj⟩
  have one {site arg j : Nat} {ord : Bool} {told : Told} (hj : ((met c w m site arg ord told)[j]?).bind (·[j']?) = some (.acc ⟨[.meet c w full m'], .read s (.wait (.reached n)) v⟩)) : m' = m ∧ j = 1 ∧ n = 32 := by
    rcases two (rest := []) (by simpa using hj) with h | ⟨_, _, h⟩
    · exact h
    · simp at h
  have nb {c' o x : Nat} (h : by_ c' o x = [Loc.meet c w full m']) : False := by
    have : Loc.meet c w full m' ∈ by_ c' o x := by rw [h]; exact .head _
    obtain ⟨p, h, -⟩ := mem_by.1 this; rw [sm_eq] at h; cases h
  cases h with
  | shfl | elect | wbar | vote => obtain ⟨h1, h2, h3⟩ := one hj; exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
  | bar =>
    rw [List.append_assoc] at hj
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · exfalso
      rename_i ws _ _ _
      cases ws <;> rcases j0 with _ | _ | j0 <;> rcases j' with _ | j' <;> simp at h
  | regs =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h
  | allocLane hl =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp [allocLast] at h
      exact ⟨h.1.symm, rfl, by simp [Act.at_, Act.issues], .inr ⟨h.2.2.1.symm, by rw [ite_eq_right hl], _, rfl⟩⟩
  | allocLead hl hb =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · rcases j0 with _ | _ | _ | _ | _ | j0 <;> rcases j' with _ | j' <;> simp [allocLast, allocAgain] at h
      exact ⟨h.1.symm, rfl, by simp [Act.at_, Act.issues], .inr ⟨h.2.2.1.symm, by rw [ite_eq_left hl], _, rfl⟩⟩
  | relinq =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · split at h
      · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h
      · simp at h
  | dealloc =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · split at h
      · rcases j0 with _ | j0 <;> rcases j' with _ | _ | j' <;> simp at h
      · simp at h
  | tcwait =>
    rcases two hj with ⟨h1, h2, h3⟩ | ⟨j0, rfl, h⟩
    · exact ⟨h1, rfl, by subst h2; exact Nat.one_pos, .inl h3⟩
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h
  | tcld | tcst =>
    rcases j with _ | j
    · rcases j' with _ | j' <;> simp at hj
    · rw [List.getElem?_cons_succ] at hj
      obtain ⟨h1, h2, h3⟩ := one hj; exact ⟨h1, rfl, by subst h2; exact Nat.lt_succ_self 1, .inl h3⟩
  | wait | arrive | init | told | handle | ld | st => exfalso; rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at hj <;> exact nb hj.1
  | stv => exfalso; rcases j with _ | j <;> simp at hj
  | stl => exfalso; rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hj
  | _ => exfalso; rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hj

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (A : Hang k d q runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c p : Nat} {x x' : Item} {en : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread} {wd : Wd}
include A

/-- An entry's wait comes after its arrival. -/
theorem halt_late (h : Halt k q runs G D P ts F' t x i j acc b) (hs : x.act.site.isSome) : x.act.at_ < j := by
  rcases h.what with ⟨r, m, hs', hj, ha⟩ | ⟨-, hj, -⟩
  · have hb := h.blocks
    have hd := hs'.is
    generalize hx : x.act = a at ha hs
    cases ha <;> first | (cases hb; done) | (cases hs; done) | exact Nat.succ_pos _ | skip
    unfold Is at hd; rw [hx] at hd
    exact (hd.waits hj).2.2.1
  · omega


theorem ne_nil (h : Halt k q runs G D P ts F' t x i j acc b) : runs t ≠ [] := by
  obtain ⟨_, _, _, h1, h2, -⟩ := A.he.upTo.own_at h.ev
  cases h1; intro h0; rw [h0] at h2; cases h2

include hp hH in
/-- A thread that waits at an entry has done nothing after it. -/
theorem not_past (h : Halt k q runs G D P ts F' t x i j acc b) (hx : x.place.lt x'.place) (hc : Came P ts F' t i' x') {e : {e // D e}} (he : H.ev e = .own t (t, i') j' v) : False := by
  have W := A.play hp hH
  have hlt := (W.lt_iff h.came hc).2 hx
  exact h.waits.1 (A.he.before A.hh _ _ e.2 (A.po h.ev ((ev_iff hp e).1 he) (.inl hlt)))

section
variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k q runs P ts F' G b ≤ rk k q runs P ts F' G b')
include hp hH hb hmin

/-- **At a meeting that is not later, every lane has come.** -/
theorem all_come (h : Halt k q runs G D P ts F' t x i j acc b) (hs : x.act.site.isSome) (hc : u.1 = t.1) (hw : wp u = wp t) : Warp.Early G D u (.meet t.1 (wp t) full x.m) := by
  have W := A.play hp hH
  have hxt := W.mem h.came
  have hxu := mem_mate hxt hs hc hw
  have hat : x.act.at_ ≤ 1 := by unfold Act.at_; split <;> omega
  have hen : x.toEntry ∈ prog k q u.1 (wld runs u) (wp u) (ln u) := entry_mem hxu
  have hr := A.rk_halt h
  have ht : tau k q u.1 (wld runs u) (wp u) x.place = tau k q t.1 (wld runs t) (wp t) x.place := by unfold wld; rw [hc, hw]
  rcases A.reach hp hH hb hmin ⟨t, hc.symm, A.ne_nil h⟩ hen (by rw [ht, hr]; omega) with ⟨i, m, r, h1, h2⟩ | ⟨i, j, m, acc, b', h1, -⟩
  · have := W.mem h1.came
    obtain rfl : m = x.m := congrArg Item.m (item_one (W.wp_lt u) this hxu rfl)
    obtain ⟨s, v, hv⟩ := Did.comes h1.is hs
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := x.act.at_) (j := 1) (x := .acc ⟨[.meet u.1 (wp u) full x.m], .rmw s .rendezvousArrive none v⟩) (by simp only [ownAt, h1.rec_, Option.bind_some]; exact hv)
    rw [hc, hw] at he
    exact ⟨e, _, _, s, v, h2 _ _ _ he, hat, he⟩
  · have := W.mem h1.came
    obtain rfl : m = x.m := congrArg Item.m (item_one (W.wp_lt u) this hxu rfl)
    obtain ⟨a, s, v, h3, h4⟩ := h1.come hs (A.halt_late h1 hs)
    rw [hc, hw] at h4
    exact ⟨a, _, _, s, v, h3, hat, h4⟩

/-- A warp's meeting. -/
theorem meet_goes {s : Strength Rd} {w : Val} (h : Halt k q runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) w⟩ b) (hs : x.act.site.isSome) : G.AnswersLast H b :=
  Warp.answer (.unpaired A.set.dec.paired) A.isRuns A.he A.hh hp hH h.ev (fun _ hc hw _ => A.all_come hp hH hb hmin h hs hc hw) (.inl (A.set.peers t).symm)

/-- The end of an allocation. -/
theorem last_goes {s : Strength Rd} {w : Val} {p0 : Nat} (h : Halt k q runs G D P ts F' t x i j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 33)) w⟩ b) (hx : x.act = .alloc p0) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hs : x.act.site.isSome := by rw [hx]; rfl
  refine Warp.answer (.unpaired A.set.dec.paired) A.isRuns A.he A.hh hp hH h.ev (fun _ hc hw _ => A.all_come hp hH hb hmin h hs hc hw) (.inr ⟨by rw [A.set.peers t], ?_⟩)
  have h8 := W.wp_lt t
  obtain ⟨u, hc, hu⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 32 * wp t := ⟨(t.1, ⟨32 * wp t, by rw [A.set.nthreads]; omega⟩), rfl, rfl⟩
  have hw : wp u = wp t := by change u.2.val / 32 = wp t; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  have hxu := mem_mate (W.mem h.came) hs hc hw
  have ht : tau k q u.1 (wld runs u) (wp u) x.place = tau k q t.1 (wld runs t) (wp t) x.place := by unfold wld; rw [hc, hw]
  have hr : rk k q runs P ts F' G b = 4 * tau k q t.1 (wld runs t) (wp t) x.place + 2 := A.rk_halt h
  -- its second arrival
  have fin {i : Nat} {rc : Rec} (hs' : Seen k q runs P ts F' u i x rc) (hd : ∀ e v, G.ev e = .own u (u, i) 5 v → D e) : Warp.Extra G D (.meet t.1 (t.2.val / 32) full x.m) := by
    obtain ⟨v, hv⟩ : ∃ v, (rc.own[5]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x.m], .rmw .weak .rendezvousArrive none v⟩) := by
      have hd := hs'.is
      unfold Is at hd; rw [hx] at hd
      cases hd with
      | allocLane hl => exact (hl h0).elim
      | allocLead hl hb => exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := 5) (j := 0) (by simp only [ownAt, hs'.rec_, Option.bind_some]; exact hv)
    refine ⟨e, u, (u, i), 5, .weak, v, hd _ _ he, by decide, ?_⟩
    rw [hc, hw] at he; exact he
  rcases A.reach hp hH hb hmin ⟨t, hc.symm, A.ne_nil h⟩ (entry_mem hxu) (by rw [ht, hr]; omega) with ⟨i', m, r, h1, h2⟩ | ⟨i', j', m, acc, b', h1, h2⟩
  · obtain rfl : m = x.m := congrArg Item.m (item_one (W.wp_lt u) (W.mem h1.came) hxu rfl)
    exact fin h1 fun e v he => h2 _ _ _ he
  · obtain rfl : m = x.m := congrArg Item.m (item_one (W.wp_lt u) (W.mem h1.came) hxu rfl)
    rw [ht, hr] at h2
    have h3 : 2 ≤ sub acc.op := by omega
    rcases h1.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
    · refine fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, ?_⟩)
      have hbl := h1.blocks
      have ha' := ha
      rw [hx] at ha'
      cases ha' <;> first | (cases hbl; done) | (simp [sub] at h3; done) | skip
      obtain ⟨-, -, -, h4 | ⟨-, h4, -⟩⟩ := hs'.is.waits hm
      · subst h4; simp [sub] at h3
      · rw [ite_eq_left h0] at h4; omega
    · simp [sub] at h3
end
end Hang
end Lachesis.FA4Causal
