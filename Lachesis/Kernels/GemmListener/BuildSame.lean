import Kernels.GemmListener.BuildValue

/-! # All threads of a cluster are told the same

An answer's number is that of its request: the `v`-th answer that a thread of cluster `L` loads is what the cluster's one request for it asks for, however far the execution goes.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Which answer thread `t` is at with its record `i`: how many it has loaded before. -/
noncomputable def turn (runs : Thread k → List Rec) (t : Thread k) (i : Nat) : Nat := ((loads t.1 0 (runs t)).filter (· < i)).length

/-- The answers `ans L v`, those of cluster `L`, are the numbers of its requests, 0 (a no) where none is made; and every thread is told so. -/
structure Common (runs : Thread k → List Rec) (st : Thread k → Nat → State) (H : Exec (ids (Thread k) Nat Nat Loc) E) (ans : Nat → Nat → Nat) : Prop where
  asked : ∀ {t : Thread k} {i j n : Nat} {e : E}, H.ev e = .own t (t, i) j (.issue (.tryCancel n)) → n = ans (World.clu t) (turn runs t i)
  made : ∀ {L v : Nat}, more (ans L v) = true → ∃ (t : Thread k) (i j : Nat) (e : E), World.clu t = L ∧ turn runs t i = v ∧ H.ev e = .own t (t, i) j (.issue (.tryCancel (ans L v)))
  told : Heeded runs st H fun t => ans (World.clu t)

/-! ## The loads of answers, by the list -/

theorem loads_sorted (c : Nat) : ∀ (rs : List Rec) (i : Nat), (loads c i rs).Pairwise (· < ·) ∧ ∀ j ∈ loads c i rs, i ≤ j
  | [], _ => ⟨.nil, nofun⟩
  | r :: rs, i => by
    obtain ⟨h1, h2⟩ := loads_sorted c rs (i + 1)
    unfold loads; split
    · exact ⟨.cons (fun j hj => h2 j hj) h1, List.forall_mem_cons.2 ⟨le_rfl, fun j hj => (Nat.le_succ i).trans (h2 j hj)⟩⟩
    · exact ⟨h1, fun j hj => (Nat.le_succ i).trans (h2 j hj)⟩
theorem loads_ans (c : Nat) : ∀ (rs : List Rec) (i j : Nat), j ∈ loads c i rs → ∃ r, i ≤ j ∧ rs[j - i]? = some r ∧ IsAns c r
  | [], _, _, h => by cases h
  | r :: rs, i, j, h => by
    unfold loads at h
    have up (h : j ∈ loads c (i + 1) rs) : ∃ r', i ≤ j ∧ (r :: rs)[j - i]? = some r' ∧ IsAns c r' := by
      obtain ⟨r', h1, h2, h3⟩ := loads_ans c rs (i + 1) j h
      exact ⟨r', by omega, by rw [show j - i = (j - (i + 1)) + 1 by omega]; exact h2, h3⟩
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨r, le_rfl, by simp, ‹_›⟩
      · exact up h
    · exact up h
/-- In a sorted list, what stands below `i` is the first `v` if they do and the next does not. -/
theorem filter_lt {l : List Nat} (h : l.Pairwise (· < ·)) {i v : Nat} (h1 : ∀ v' < v, ∃ j < i, l[v']? = some j) (h2 : ∀ j, l[v]? = some j → i ≤ j) : (l.filter (· < i)).length = v := by
  have hv : v ≤ l.length := by
    cases v with
    | zero => exact Nat.zero_le _
    | succ v => obtain ⟨j, -, hj⟩ := h1 v (Nat.lt_succ_self v); exact (List.getElem?_eq_some_iff.1 hj).1
  rw [← List.take_append_drop v l, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil, List.length_take, Nat.min_eq_left hv]
  · intro j hj
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hj
    rw [List.getElem?_drop] at hn
    have hlt := (List.getElem?_eq_some_iff.1 hn).1
    obtain ⟨j0, h0⟩ : ∃ j0, l[v]? = some j0 := ⟨_, List.getElem?_eq_getElem (show v < l.length by omega)⟩
    have := h2 _ h0
    have : j0 ≤ j := by
      cases n with
      | zero => rw [Nat.add_zero, h0] at hn; cases hn; exact le_rfl
      | succ n =>
        obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 hn; obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.1 h0
        rw [← e1, ← e2]; exact (List.pairwise_iff_getElem.1 h _ _ _ _ (by omega)).le
    simp; omega
  · intro j hj
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hj
    rw [List.getElem?_take] at hn
    split at hn <;> [skip; cases hn]
    obtain ⟨j', h3, h4⟩ := h1 n ‹_›
    rw [hn] at h4; cases h4; simpa using h3

section
variable {a : Thread k → Nat → Nat} {N : Thread k → Nat} (T : Track k d runs st a N) (V : View k d runs st H) {t : Thread k} {i v : Nat}
include V

theorem tag_loads (h : T.tag t i = some (readE k t.1 (wp t) v 1 (.answer (v % 2) v))) : (loads t.1 0 (runs t))[v]? = some i := by
  have h8 : wp t < 8 := V.set.wp_lt t
  have := (((T.path t).answers (j0 := 0) (post := T.Q t) (acts_answers h8) (fun x hx s v e => ?_) fun x hx hl => ((stands hx).1 hl).2.1).1 h (v := v) rfl).2
  · rw [← T.eq t] at this; simpa using this
  · have := only hx; unfold Only at this; rw [e] at this
    obtain ⟨-, v', -, h⟩ := this
    have := congrArg Entry.act h
    rw [e] at this; cases this; exact Nat.mod_lt _ (by decide)
theorem loads_tag (h : (loads t.1 0 (runs t))[v]? = some i) (hi : i < (T.P t).length) : v < N t ∧ Ans.Reads k t.1 (wp t) (ln t) (el t) ∧ T.tag t i = some (readE k t.1 (wp t) v 1 (.answer (v % 2) v)) := by
  obtain ⟨r, -, hr, ha⟩ := loads_ans _ _ _ _ (List.mem_of_getElem? h)
  rw [Nat.sub_zero] at hr
  have key {x : Entry} {s v' : Nat} (ht : T.tag t i = some x) (hx : x.act = .answer s v') : v < N t ∧ Ans.Reads k t.1 (wp t) (ln t) (el t) ∧ T.tag t i = some (readE k t.1 (wp t) v 1 (.answer (v % 2) v)) := by
    have := only (Track.mem ht); unfold Only at this; rw [hx] at this
    obtain ⟨hrd, v1, hv, rfl⟩ := this
    have h1 := tag_loads T V ht
    obtain ⟨a1, e1⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨a2, e2⟩ := List.getElem?_eq_some_iff.1 h1
    obtain rfl : v = v1 := by
      have hp := List.pairwise_iff_getElem.1 (loads_sorted t.1 (runs t) 0).1
      rcases Nat.lt_trichotomy v v1 with h | h | h
      · have := hp _ _ a1 a2 h; omega
      · exact h
      · have := hp _ _ a2 a1 h; omega
    exact ⟨hv, hrd, ht⟩
  rcases Track.at_ hi hr with ⟨-, ⟨h, -⟩ | ⟨_, _, _, _, h⟩⟩ | ⟨x, F2, ht, -, -, hm⟩
  · exact (h.not_ans ha).elim
  · exact (h.not_ans ha).elim
  · cases hm with
    | stray _ h _ => exact (h.not_ans ha).elim
    | did _ hd _ _ =>
      obtain ⟨s, v', hx⟩ := (hd.ans fun s v e => by have := off (Track.mem ht); unfold Off at this; rw [e] at this; exact this).1 ha
      exact key ht hx

/-- On any list, the request at square `v + 1` is made when `v` answers have been loaded. -/
theorem turn_ask (h : T.tag t i = some (askE v)) : turn runs t i = v := by
  obtain ⟨hw, hr, v', hv, h'⟩ : wp t = 1 ∧ rk k t.1 = 0 ∧ ∃ v' < N t, askE v = askE v' := only (Track.mem h)
  obtain rfl : v = v' := by simpa [askE] using congrArg Entry.v h'
  refine filter_lt (loads_sorted t.1 (runs t) 0).1 (fun v' hv' => ?_) fun j hj => ?_
  · obtain ⟨i', hi, ht⟩ := Track.Came.all V (.inl h) (reads_on (a := a) V ⟨fun _ => hr, fun h => by omega⟩ (hv'.trans hv)).2.1 (.inl (by simp only [askE, readE]; omega)) rfl
    exact ⟨i', hi, tag_loads T V ht⟩
  · by_contra hn
    obtain ⟨-, -, ht⟩ := loads_tag T V hj ((Nat.not_le.1 hn).trans (Track.tag_lt_len h))
    have := (Track.lt_iff V ht h).1 (Nat.not_le.1 hn)
    rw [hw] at this
    simp [Entry.lt, askE, readE, stepR, line5] at this
end

/-! ## Requests -/

section
variable {a : Thread k → Nat → Nat} {N : Thread k → Nat} (T : Track k d runs st a N) (V : View k d runs st H) (hh : Heeded runs st H a) {t : Thread k} {i j n n' v : Nat} {e e' : E}
include V hh

theorem ask_tag (h : H.ev e = .own t (t, i) j (.issue (.tryCancel n))) : j = 0 ∧ ∃ v, T.tag t i = some (askE v) := by
  rcases inside (T := T) V hh h with hlt | ⟨-, _, _, _, -, -, -, -, -, -, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  swap; · cases h
  swap; · cases h
  obtain ⟨_, n1, r, h1, hr, hz⟩ := V.he.own_at h
  cases h1
  obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
  have h1' := List.mem_of_getElem? h1
  have h2' := List.mem_of_getElem? h2
  have stray (h : Astray r) : False := by
    rcases h with rfl | ⟨_, _, rfl, -⟩ <;> simp [StepOut.fail] at h1' <;> subst h1' <;> simp at h2'
  rcases Track.at_ hlt hr with ⟨-, ⟨⟨-, h3⟩, -⟩ | ⟨_, _, _, _, h3⟩⟩ | ⟨x, F2, ht, -, -, hm⟩
  · rcases h3 with h3 | ⟨st1, h3, h4⟩
    · rw [h3] at h1'; cases h1'
    · rw [h3] at h1'; obtain rfl := List.mem_singleton.1 h1'; exact (h4 _ h2').elim
  · exact (stray h3).elim
  · cases hm with
    | stray _ h _ => exact (stray h).elim
    | did _ hd _ _ =>
      obtain ⟨s, hs⟩ := hd.cancels (clean V hh (.of h) hlt.le).1 h1' h2'
      have hx := only (Track.mem ht); unfold Only at hx; rw [hs] at hx
      obtain ⟨-, -, v, -, rfl⟩ := hx
      obtain ⟨n2, z, rfl⟩ := Track.ask_rec ht hr rfl
      exact ⟨by rcases j with _ | j <;> simp at h1 ⊢, v, ht⟩
omit hh in
/-- A request's record has one number. -/
theorem ask_num (ht : T.tag t i = some (askE v)) (h : H.ev e = .own t (t, i) 0 (.issue (.tryCancel n))) (h' : H.ev e' = .own t (t, i) 0 (.issue (.tryCancel n'))) : n = n' := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  obtain ⟨n0, z, rfl⟩ := Track.ask_rec ht hr rfl
  have same {n' : Nat} {e : E} (h : H.ev e = .own t (t, i) 0 (.issue (.tryCancel n'))) : n' = n0 := by
    obtain ⟨_, j, r, h4, h5, h6⟩ := V.he.own_at h
    cases h4; rw [hr] at h5; cases h5
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at h6
    obtain ⟨_, -, h6⟩ := h6; cases h6; rfl
  rw [same h, same h']
/-- The number of a request is one of 128 bits. -/
theorem ask_bits (h : H.ev e = .own t (t, i) 0 (.issue (.tryCancel n))) : n < 2 ^ 128 := by
  obtain ⟨_, j, r, h4, h5, h6⟩ := V.he.own_at h
  cases h4
  have := V.sched.1 t i j n (by simpa only [ownAt, h5, Option.bind_some] using h6)
  by_contra hn
  have h7 : (k.prog d).answer n = none := by change clcAnswer k.clusters n = none; unfold clcAnswer; simp only; rw [ite_eq_left (by omega)]
  rw [h7] at this; cases this
end

/-- **All threads of a cluster are told the same**, in every execution, whole or as far as it is done. -/
theorem View.common (V : View k d runs st H) : ∃ ans, Common runs st H ans := by
  classical
  -- each thread on the list that its own answers make
  have hh : Heeded runs st H fun t => told t.1 (runs t) (st t) := fun h _ => by simp [GemmListener.told, h]
  obtain ⟨T, -⟩ := V.track (a := fun t => told t.1 (runs t) (st t)) (N := fun t => squares t.1 (runs t) (st t)) fun t => squares_spec _ _ _
  let Asked (L v n : Nat) : Prop := ∃ (t : Thread k) (i j : Nat) (e : E), World.clu t = L ∧ turn runs t i = v ∧ H.ev e = .own t (t, i) j (.issue (.tryCancel n))
  have one {L v n n' : Nat} (h : Asked L v n) (h' : Asked L v n') : n = n' := by
    obtain ⟨t, i, j, e, rfl, rfl, he⟩ := h
    obtain ⟨t', i', j', e', hc, hv, he'⟩ := h'
    obtain ⟨rfl, v, ht⟩ := ask_tag T V hh he
    obtain ⟨rfl, v', ht'⟩ := ask_tag T V hh he'
    rw [turn_ask T V ht, turn_ask T V ht'] at hv
    subst hv
    have hb := V.same_block hc ((ask_lane V hh ht' (.of he')).2.1.trans (ask_lane V hh ht (.of he)).2.1.symm)
    obtain ⟨rfl, rfl⟩ := ask_same V hh (congrArg Fin.val hb) ht' (.of he') ht (.of he)
    exact ask_num T V ht he he'
  let ans (L v : Nat) : Nat := if h : ∃ n, Asked L v n then h.choose else 0
  have eq {L v n : Nat} (h : Asked L v n) : ans L v = n := by
    have h' : ∃ n, Asked L v n := ⟨n, h⟩
    exact (dite_eq_left h').trans (one h'.choose_spec h)
  refine ⟨ans, fun he => (eq ⟨_, _, _, _, rfl, rfl, he⟩).symm, fun {L v} h => ?_, fun {t v i} hl hev => ?_⟩
  · by_cases h' : ∃ n, Asked L v n
    · obtain ⟨n, h'⟩ := h'; rw [eq h']; exact h'
    · rw [show ans L v = 0 from dite_eq_right h'] at h; cases h
  · rw [hh hl hev]
    obtain ⟨e, j, y, he⟩ := hev
    have hlt : i < (T.P t).length := by
      rcases inside (T := T) V hh he with h | ⟨rfl, x, r, n, -, -, -, hr, -, ⟨-, h⟩, -⟩
      · exact h
      · obtain ⟨r', -, hr', s, -, u, rfl⟩ := loads_ans _ _ _ _ (List.mem_of_getElem? hl)
        rw [Nat.sub_zero, hr] at hr'; cases hr'
        rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
    obtain ⟨hv, hrd, ht⟩ := loads_tag T V hl hlt
    obtain ⟨r, hr⟩ := Track.tag_rec ht
    obtain ⟨u, rfl⟩ := Track.answer_rec ht hr rfl
    obtain ⟨_, n0, r, h1, h2, h3⟩ := V.he.own_at he
    cases h1; rw [hr] at h2; cases h2
    obtain rfl : j = 0 := by rcases j with _ | j <;> simp at h3 ⊢
    obtain rfl : y = _ := (by rcases n0 with _ | n0 <;> simp at h3; exact h3.symm : y = .acc ⟨by_ t.1 (respAt (v % 2)) 16, .read .weak .ret u⟩)
    have hL : World.clu t < k.nctas := V.set.bl_lt t.1.isLt (by decide)
    have hL0 : bl k (World.clu t) 0 = World.clu t := V.set.bl_bl t.1.isLt (by decide) (by decide)
    have hs : v % 2 < 2 := Nat.mod_lt _ (by decide)
    have hv2 : 2 * (v / 2) + v % 2 = v := by omega
    have z0 {r o cnt : Nat} (hr : r < 4) (ho : o = ansAt (v % 2) ∧ cnt = 1 ∨ o = backAt (v % 2) ∧ cnt = 802) : ∃ z, Zeroed T H (bl k (World.clu t) r) o cnt z := by
      obtain ⟨z, hz⟩ := zeroed V hh he ht (Nat.succ_pos _) rfl hr hs ho
      exact ⟨z, by rwa [show bl k (World.clu t) r = bl k t.1 r from V.set.bl_bl t.1.isLt (by decide) hr]⟩
    obtain ⟨zb, hb⟩ := z0 (r := 0) (by decide) (.inr ⟨rfl, rfl⟩)
    choose zr hzr using fun p : Reader => z0 p.1.1.isLt (.inl ⟨rfl, rfl⟩)
    obtain ⟨p, hp⟩ := is_of V hrd rfl
    rw [hL0] at hb
    obtain ⟨n, w, ⟨u0, i0, e0, h4, h5, h6, h7, -⟩, rfl⟩ := loaded T V hh hL hL0 hs hb hzr hp (by rw [hv2]; exact ht) he
    rw [hv2] at h6
    change _ = ans (World.clu t) v
    rw [eq (n := n) ⟨u0, i0, 0, e0, by unfold World.clu; rw [h4]; exact hL0, turn_ask T V h6, h7⟩]
    obtain ⟨-, -, hm⟩ := Track.made ht hr
    cases hm with
    | stray _ _ h => rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | did _ _ _ ha => exact (ha _ _ rfl _ _ rfl).symm.trans (Nat.mod_eq_of_lt (ask_bits V hh h7))
end Lachesis.GemmListener
