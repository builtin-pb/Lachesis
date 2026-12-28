import Kernels.GemmListener.WorldMake

/-! # Told the same, all threads do what is on the lists

With one `ans` for all threads of a cluster, each square that a thread comes to is one of the grid's (`real_sq`), each record of an entry is made as the entry says (`rec_did`), whatever is behind a thread is over (`gone_by`), and the `World` that this makes is right.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {a : Thread k → Nat → Nat} {N : Thread k → Nat} (T : Track k d runs st a N)
open Classical in
/-- Which entry thread `t` has come to with its record `i`, on its way or at a meeting of the opening that is not over. -/
noncomputable def Track.mark (t : Thread k) (i : Nat) : Option Entry := if h : ∃ x, T.Came t i x then some h.choose else none
variable {T} {t : Thread k} {i i' : Nat} {x y : Entry}
theorem mark_iff : T.mark t i = some x ↔ T.Came t i x := by
  unfold Track.mark
  split
  · rename_i h
    exact ⟨fun e => by cases e; exact h.choose_spec, fun h' => congrArg some (came_eq h.choose_spec h')⟩
  · rename_i h
    exact ⟨nofun, fun h' => (h ⟨_, h'⟩).elim⟩
theorem came_lt (V : View k d runs st H) (h : T.Came t i x) (h' : T.Came t i' y) : i < i' ↔ x.lt y := by
  have low {i i' : Nat} {x y : Entry} (h : T.Came t i x) (h' : T.Came t i' y) (hl : i < i') : x.lt y := by
    rcases h with h | ⟨rfl, h⟩
    · exact Track.Came.behind V h' h hl
    · exact absurd h'.len (by omega)
  refine ⟨low h h', fun hl => ?_⟩
  rcases Nat.lt_trichotomy i i' with h1 | rfl | h1
  · exact h1
  · cases came_eq h h'; exact (Entry.lt_irrefl hl).elim
  · exact (Entry.lt_asymm hl (low h' h h1)).elim
end

/-- All that thread `t` does before its record `i` is done. -/
def Gone (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) : Prop := ∀ i' < i, ∀ {j n : Nat} {z : Ev Loc}, ownAt runs t i' j n = some z → ∃ e, H.ev e = .own t (t, i') j z
theorem Nears.gone (V : View k d runs st H) {t : Thread k} {i : Nat} (h : Nears runs H t i) : Gone runs H t i := fun i' hi _ _ _ hz => by
  obtain ⟨r, hr, hz⟩ := Option.bind_eq_some_iff.1 hz
  exact V.there h hi hr hz

variable {ans : Nat → Nat → Nat} {sq : Nat → Nat}

section
variable {T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)} (V : View k d runs st H) (C : Common runs st H ans) {t u : Thread k} {i i' j n v L : Nat} {x y : Entry} {r : Rec} {e : E} {z : Ev Loc}
include V C

theorem same_all : Same T H fun _ _ => True := same_of V C.told fun {u u'} _ hc hw {x y} hx hy h1 h2 hm => by
  have e : World.clu u' = World.clu u := by unfold World.clu; rw [hc]
  unfold plan el at hx hy
  simp only [← hc, ← hw, e] at hy
  exact same_meet V.set.host.depth.1 hx hy h1 h2 hm (.inl rfl)

theorem clean_gone (hg : Gone runs H t i) (hi : i ≤ (T.P t).length) : (T.told t i).ptr = 0 ∧ (T.told t i).slip = 0 :=
  Track.zero V hi fun i' h' _ ht ha => base_zero_of V C.told ht ha (hg i' h')

/-- A request is the entry of one. -/
theorem ask_at (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) (hev : H.ev e = .own t (t, i) j (.issue (.tryCancel n))) : ∃ v < sq (World.clu t), T.tag t i = some (askE v) ∧ j = 0 ∧ n = ans (World.clu t) v ∧ ∃ n', ownAt runs t i 0 n' = some (.issue (.tryCancel n)) := by
  obtain ⟨i1, n', r, h1, hr, hz⟩ := V.he.own_at hev
  cases h1
  rcases inside (T := T) V C.told hev with hlt | ⟨-, _, _, _, -, -, -, -, -, -, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  swap; · cases h
  swap; · cases h
  have astray (h : Astray r) : False := by
    rcases h with rfl | ⟨_, _, rfl, -⟩ <;> rcases j with _ | j <;> rcases n' with _ | n' <;> simp [StepOut.fail] at hz
  rcases Track.at_ hlt hr with ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨_, _, _, _, h⟩⟩ | ⟨x, F2, ht, -, -, hm⟩
  · exfalso
    obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    rcases h with h | ⟨st1, h, h3⟩
    · rw [h] at h1; simp at h1
    · rw [h] at h1; obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
      exact h3 _ (List.mem_of_getElem? h2)
  · exact (astray h).elim
  · cases hm with
    | stray _ h _ => exact (astray h).elim
    | did _ hd _ _ =>
      obtain ⟨rfl, s, hx⟩ := hd.asks hz
      have ho := only (Track.mem ht)
      unfold Only at ho; rw [hx] at ho
      obtain ⟨-, -, v, hv, rfl⟩ := ho
      exact ⟨v, hv, ht, rfl, by rw [C.asked hev, turn_ask T V ht], n', by simp only [ownAt, hr, Option.bind_some]; exact hz⟩

/-- **Each square that a cluster comes to is one of the grid's**: its answer was asked for, and the launch can give it. -/
theorem real_sq (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) (hv : ∀ L, Visits (ans L) (sq L)) (h : v < sq L) : Real k (ans L) v := by
  rcases v with _ | v
  · exact .inl rfl
  right
  have hm := (hv L).2.1 v h
  obtain ⟨t, i, j, e, rfl, -, hev⟩ := C.made hm
  obtain ⟨-, -, -, -, -, n', ho⟩ := ask_at V C T hev
  have hs := V.sched.1 t i n' _ ho
  change (clcAnswer k.clusters (ans (World.clu t) v)).isSome = true at hs
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
  rcases q with _ | q
  · exfalso
    unfold clcAnswer at hq
    unfold more at hm
    simp only [clcSuccess, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq
    split at hq
    · cases hq
    · split at hq <;> cases hq
  · exact ⟨q, hq⟩

variable (hv : ∀ L, Visits (ans L) (sq L))
include hv

theorem real_glob (hx : x ∈ plan (fun t => ans (World.clu t)) (fun t => sq (World.clu t)) t) (h : x.act.glob = true) (h0 : 0 < x.v ∧ ¬Real k (ans (World.clu t)) (x.v - 1)) (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) : False :=
  h0.2 (real_sq V C T hv (glob_lt hx h h0.1))

/-- The record of an entry is made as the entry says. -/
theorem rec_did (ht : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hg : Gone runs H t i) : (T.told t i).ptr = 0 ∧ (∃ m, Did k d t.1 (wp t) (ln t) x.i x.m x.act (T.told t i) r m (T.told t (i + 1))) ∧
    ∀ s v, x.act = .answer s v → ∀ fp y, r = ⟨[[.acc ⟨fp, .read .weak .ret (.num y)⟩]], []⟩ → y % 2 ^ 128 = ans (World.clu t) v := by
  have hz := clean_gone V C hg (Track.tag_lt_len ht).le
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  cases hm with
  | stray h0 _ h =>
    refine (real_glob V C hv (Track.mem ht) ?_ h0 T).elim
    rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] <;> rfl
  | did hmm hd _ ha =>
    rw [hz.2, Nat.add_zero] at hmm; subst hmm
    exact ⟨hz.1, ⟨_, hd⟩, ha⟩

/-- A record that is no entry's is of no matter. -/
theorem rec_quiet (hi : i < (T.P t).length) (hr : (runs t)[i]? = some r) (ht : T.tag t i = none) : Quiet k d r := by
  rcases Track.at_ hi hr with ⟨-, ⟨h, -⟩ | ⟨x, F2, ⟨F1, h1, -⟩, h, -⟩⟩ | ⟨x, F2, h, -⟩
  · exact h
  · exact (real_glob V C hv (by rw [h1]; simp) h.1 h.2 T).elim
  · cases ht.symm.trans h

/-- **What a thread has gone past is over.** -/
theorem gone_by (h : T.Came t i x) (hf : Nears runs H t (i + 1)) : ∃ r, T.tag t i = some x ∧ (runs t)[i]? = some r ∧ r.fails = false ∧ ∀ {j n : Nat} {y : Ev Loc}, (r.own[j]?).bind (·[n]?) = some y → ∃ e, H.ev e = .own t (t, i) j y := by
  rcases id h with h | ⟨rfl, F', r, post, arg, ins, -, hQ, h0, hs, hl, -, hn⟩
  · obtain ⟨r, hr⟩ := Track.tag_rec h
    refine ⟨r, h, hr, ?_, fun hy => V.there hf (Nat.lt_succ_self _) hr hy⟩
    cases hs : x.act.isMeet with
    | true => exact fine_at V C.told (same_all V C) h hs (.inr trivial) hr hf
    | false =>
      obtain ⟨h0, ⟨m, hd⟩, -⟩ := rec_did V C hv h hr ((hf.le (Nat.le_succ _)).gone V)
      exact hd.fine h0 hs
  · exfalso
    have hr : (runs t)[(T.P t).length]? = some r := by rw [T.eq t, hQ]; simp
    exact not_over V C.told (T := T) h h0 hs hr hl hn (hl.over V hf (Nat.lt_succ_self _) hr)

/-- **Nothing fails.** -/
theorem no_fail (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) {q : Thread k × Nat} : H.ev e ≠ .own t q j .fail := fun hev => by
  rcases V.all with h | hA
  · exact h _ _ _ _ hev
  obtain ⟨i, n, r, rfl, hr, hz⟩ := V.he.own_at hev
  rcases inside (T := T) V C.told hev with hlt | ⟨-, _, _, _, -, -, -, -, -, -, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  swap; · cases h
  swap; · cases h
  obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  cases ht : T.tag t i with
  | none =>
    obtain ⟨-, h | ⟨st1, h, h3⟩⟩ := rec_quiet V C hv hlt hr ht
    · rw [h] at h1; cases h1
    · rw [h] at h1; obtain rfl := List.mem_singleton.1 h1
      exact h3 _ h2
  | some x =>
    obtain ⟨r', -, hr', hf, -⟩ := gone_by V C hv (.inl ht) (.inr hA)
    cases hr.symm.trans hr'
    rw [StepOut.fails_iff.2 ⟨st0, h1, h2⟩] at hf; cases hf
omit hv

/-- **A load of an answer returns a number**: nobody has an object there. -/
theorem answer_num (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) {s : Nat} (hs : s < 2) {w : Val} (hev : H.ev e = .own t (t, i) j (.acc ⟨by_ t.1 (respAt s) 16, .read .weak .ret w⟩)) : ∃ n, w = .num n := by
  have ret := V.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, hev, Op.reads])
  rw [show H.rv e = w by simp [Exec.rv, acc?, hev, Op.mapR, Op.rv?]] at ret
  rcases ret with ⟨ho, q, l, hrf, rfl⟩ | ⟨⟨n, h, -⟩, -⟩
  swap; · exact ⟨n, h⟩
  exfalso
  obtain ⟨hw, -, hl, hl'⟩ := V.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨p, hp, hp1, hp2⟩ := mem_by.1 (show l ∈ by_ t.1 (respAt s) 16 by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl')
  have hp0 : 352 ≤ p ∧ p < 384 := by unfold respAt at hp1 hp2; omega
  clear hp1 hp2 hl' hrf hev
  have nel (h : Else l) : False := by
    subst hp; rw [sm_eq] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | cases h | (injection h with _ h; cases h)
  have nsm {c' o' n : Nat} (h : l ∈ by_ c' o' n) (hr : o' + n ≤ 352 ∨ 384 ≤ o') : False := by
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 h
    rw [hp] at h; obtain ⟨rfl, rfl⟩ := sm_inj h; omega
  cases hev : H.ev q with
  | init l' v => 
    rw [V.init_val ⟨_, _, hev⟩ hl, hp, sm_eq] at ho; cases ho
  | own u q' j y =>
    obtain ⟨i, n, r, rfl, hr, hz⟩ := V.he.own_at hev
    cases y with
    | acc b =>
      have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      rcases touch (T := T) V C.told hev with ⟨x, m, ht, -, hA⟩ | h
      swap; · exact nel (h _ hl2)
      have hO := off (Track.mem ht)
      generalize hx : x.act = y at hA hO
      cases hA
      case init | test | query | wait | arrive => unfold Off at hO; exact nsm hl2 (by omega)
      case answer | ptr => simp [Exec.Writes, acc?, hev, Op.writes] at hw
      case ptrPut => exact nsm hl2 (by unfold ptrAt; omega)
      case stage | cols => exact nsm hl2 (by unfold scaleAt; omega)
      case put => unfold Off at hO; exact nsm hl2 (by omega)
      case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl2; exact nel (.inr (.inl ⟨_, _, _, h⟩))
      case scale => have := ((‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ hl2).1; exact nel (.inr (.inr (.inr (.inl this))))
      all_goals (have h := List.mem_singleton.1 hl2; rw [hp, sm_eq] at h; cases h)
    | _ => simp [Exec.Writes, acc?, hev] at hw
  | unit i0 b =>
    have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨u, i, x, o', r, u', n, b0, name, hi0, ht, -, -, -, h5, -, -, -, -, hU⟩ := unit_at V C.told T hev
    have hO := off (Track.mem ht)
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at h5
    obtain ⟨h6, h7⟩ := h5
    simp only at hl2 h6; rw [h6] at hl2
    generalize hx : x.act = y at hU hO
    cases hU
    case askE => have hs : _ < 2 := hO; exact nsm hl2 (by unfold ansAt; omega)
    case askW =>
      cases op <;> simp [Op.mapR] at h7
      rw [show H.wv q = .num _ by simp only [Exec.wv, acc?, hev]; rfl] at ho; cases ho
    case loadS h => exact nel (.inr (.inr (.inr (.inl (h _ hl2).1))))
    case loadW _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
    case loadZ _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
    case loadE | commit => unfold Off at hO; exact nsm hl2 (by omega)
    case storeS h => exact nsm (h _ hl2) (by unfold bufAt; omega)
    case storeW h =>
      obtain ⟨_, -, _, -, _, -, h⟩ := h _ hl2
      unfold Arr.at at h; split at h <;> [skip; cases h]
      obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h
      exact nel (.inr (.inr (.inr (.inl ⟨_, _, h⟩))))
    case tcld h => 
      obtain ⟨_, -, h⟩ := List.mem_map.1 h
      exact nel (.inr (.inl ⟨_, _, _, (List.mem_singleton.1 hl2).trans h.symm⟩))
    case mmaS _ h => rcases h _ hl2 with h | h <;> exact nsm h (by first | (unfold rowsAt; omega) | (unfold colsAt; omega))
    case mmaA | mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl2; exact nel (.inr (.inl ⟨_, _, _, h⟩))
end
end Lachesis.GemmListener
