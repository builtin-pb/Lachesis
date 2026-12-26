import Kernels.MoeGemmSecond.Count
import Kernels.MoeGemmSecond.Keep
import Proofs.Kit.Warp.Answer

/-! # What the threads hear is right

One argument for an admitted execution, for the done part of a stall, and for what the threads issue before and after a failure: by the number of the meeting, no lane hears anything there but what the plan has the others offer.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c w l m : Nat} {a : Act} {r : Rec} {st : List (Ev Loc)} {l' : Loc} {o : Offer} {ins : Offers}

theorem mem_mets {site arg : Nat} {ord : Bool} {told : Told} (hs : st ∈ met c w m site arg ord told) (hm : Ev.meet l' o ins ∈ st) : l' = .meet c w full m ∧ o = ⟨site, arg⟩ ∧ ins = told.ins := by
  simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp at hm
  exact hm

/-- What a planned record offers. -/
theorem Did.meets (h : Did k d c w l m a r) (hs : st ∈ r.own) (hm : Ev.meet l' o ins ∈ st) : l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off c l, o.arg = v) := by
  have key {site arg : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hr : ∀ st ∈ rest, Ev.meet l' o ins ∉ st) (hs : st ∈ met c w m site arg ord told ++ rest) (ha : a.site = some site) (hv : ∀ v ∈ a.off c l, arg = v) :
      l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off c l, o.arg = v) := by
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨rfl, rfl, -⟩ := mem_mets hs hm; exact ⟨rfl, ha, hv⟩
    · exact (hr st hs hm).elim
  cases h
  case arr | come | bar8 | tcwait | allocLane => exact key (by simp [allocLast]) hs rfl (by simp [Act.off])
  case shfl => exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case wbar => exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case elect site told => exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case stmat => exact key (by simp) hs rfl (by simp [Act.off])
  case tcld =>
    rcases List.mem_cons.1 hs with rfl | hs
    · simp at hm
    · exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case allocEven blk hl hc hb hf => exact key (by cases blk <;> simp [handWait, handPut, ptrPut, allocAgain, allocLast]) hs rfl (by simp [Act.off])
  case allocOdd => exact key (by simp [handWait, handPut, ptrPut, allocAgain, allocLast]) hs rfl (by simp [Act.off])
  case dealloc site told v u x blk => exact key (by split <;> cases blk <;> simp) hs rfl (by simp [Act.off])
  all_goals exfalso
  all_goals simp at hs
  all_goals first | (subst hs; simp at hm; done) | (rcases hs with rfl | rfl <;> simp at hm; done)

/-- And one that looks like an entry's. -/
theorem Shape.meets {t : Thread k} {s0 : State} {i j μ : Nat} (h : Shape k d c w l m a r) (hf : Warp.Fp (Low k) (env k d t) s0 μ r) (hd : Setup k d) (hm : (r.own[i]?).bind (·[j]?) = some (.meet l' o ins)) :
    l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off c l, o.arg = v) := by
  cases h with
  | plain hs h =>
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
    have := (h.meets (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)).2.1
    rw [hs] at this; cases this
  | bad hs ha hb hn =>
    rcases i with _ | i <;> rcases j with _ | j <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, hs, ha⟩
  | @met site arg told rest hs ha hn =>
    obtain ⟨pre, _, _, _, _, -, -, -, hp, hc⟩ := Warp.meet_word (P := Low k) (fun _ c w μ m h => h.1 c w μ m rfl) (k := 0) (j := 1) hf (by simp [MoeGemmSecond.met]; rfl) (List.mem_singleton_self _)
    have h0 : pre.length = 0 := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, h⟩ <;> [exact h.symm; omega; cases h]
    obtain ⟨rfl, rfl⟩ := hp _ _ _ _ _ hm
    rw [h0] at hm
    simp [MoeGemmSecond.met] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, hs, ha⟩
  | tcldBad e hb hv =>
    subst e
    rcases i with _ | _ | i <;> rcases j with _ | j <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, by simp [Act.off]⟩
  | @tcld site q told vs e hv =>
    subst e
    obtain ⟨pre, _, _, _, _, -, -, -, hp, hc⟩ := Warp.meet_word (P := Low k) (fun _ c w μ m h => h.1 c w μ m rfl) (k := 1) (j := 1) hf (by simp [MoeGemmSecond.met]; rfl) (List.mem_singleton_self _)
    have h0 : pre.length = 1 := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, h⟩ <;> [exact h.symm; omega; cases h]
    obtain ⟨rfl, rfl⟩ := hp _ _ _ _ _ hm
    rw [h0] at hm
    simp [MoeGemmSecond.met] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, by simp [Act.off]⟩
end

theorem Fixed.kinds {l : Loc} (h : Fixed k l) : (∃ v j, l = .byte v none j) ∨ ∃ i b, l = .heap i b := by
  rcases h with ⟨v, -, j, -, h⟩ | ⟨j, -, h⟩
  · exact .inl ⟨_, _, h⟩
  · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact .inr ⟨_, _, h⟩
theorem meet_unfixed {c w μ m : Nat} : ¬Fixed k (.meet c w μ m) := fun h => by rcases h.kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-! ## An execution, whole or as far as it is done -/

/-- The threads' runs `pre`, what they may issue past a failure (`runs`), and an admitted execution of it that has with each event what comes before it in its thread. -/
structure View (k : KLaunch) (d : KDecoded) (pre runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) : Prop where
  set : Setup k d
  tails : ∀ t, ∃ s tl, Run (env k d t) (env k d t).start (pre t) s ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) s tl)
  later : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)
  met : (k.prog d).Met runs
  he : (k.prog d).ExecutesUpTo runs H
  ha : H.Admitted
  back : ∀ {e : E} {t : Thread k} {i k' : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) k' y → ∀ {i' k'' j : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ k'' < k' → ownAt runs t i' k'' j = some z → ∃ e', H.ev e' = .own t (t, i') k'' z
  all : (∀ e t r k', H.ev e ≠ .own t r k' .fail) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z

namespace View
variable (V : View k d pre runs H) {t u : Thread k} {i j k' m c w : Nat} {o o' : Offer} {ins ins' : Offers} {r : Rec} {e : E}
include V

theorem step (hi : (runs t)[i]? = some r) : (∃ (q : Rec) (s0 : State) (μ : Nat), Warp.Fp (Low k) (env k d t) s0 μ q ∧ r.unit = q.unit ∧ ∀ {k' j : Nat} {e : Ev Loc}, e ≠ .fail → ((r.own[k']?).bind (·[j]?) = some e ↔ (q.own[k']?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ := by
  obtain ⟨q, s0, s1, -, ⟨μ, hf⟩, hu, hq⟩ | h := issued_at V.set (Keep.start V.set) (V.later t) hi
  · exact .inl ⟨q, s0, μ, hf, hu, hq⟩
  · exact .inr h

/-- Nothing writes a byte that stays. -/
theorem fixed {l : Loc} (hw : H.Writes e) (hi : ¬H.IsInit e) (hl : H.In e l) : ¬Fixed k l := by
  obtain ⟨name, -, -, hn, -⟩ := V.he
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own th rr k' x =>
    obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn hev
    cases x with
    | acc b =>
      obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 hj
      rcases V.step hr with ⟨q, s0, μ, hf, -, hq⟩ | rfl
      swap; · simp [Warp.fail_at] at hj
      obtain ⟨-, pre, sync, post, he, hs, hp, hp'⟩ := hf
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 ((hq (by simp)).1 hj)
      have h1 := List.mem_of_getElem? h1
      have h2 := List.mem_of_getElem? h2
      have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      have side {sy la : Bool} (h : Warp.Beside (Low k) (env k d th) s0 μ sy la (.acc b)) : ¬Fixed k l := by
        rcases h with h | ⟨-, -, h, -⟩
        · exact (h l hl').2 hw'
        · rw [h, List.mem_singleton] at hl'; subst hl'
          exact meet_unfixed
      rw [he] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact side (hp st h1 _ h2)
        · rcases hs with rfl | ⟨x, ord, told, rfl⟩
          · cases h1
          · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> simp [meetEv] at h2 <;> subst h2 <;> (rw [List.mem_singleton.1 hl']; exact meet_unfixed)
      · exact side (hp' st h1 _ h2)
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i b =>
    obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
    have hl' : l ∈ b0.fp := by rw [← congrArg Access.fp heq]; simpa [Exec.In, Exec.fp, hev] using hl
    have hw' : b0.op.writes = true := by
      have h1 : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have h2 := congrArg (fun a => Op.writes a.op) heq
      have h3 {R R' : Type} (f : R → R') (o : Op R .unit) : (o.mapR f).writes = o.writes := by cases o <;> rfl
      simp only [h3] at h2
      rw [← h2]; exact h1
    rcases V.step hrn with ⟨q, s0, μ, hf, hq, -⟩ | rfl
    · rw [hq] at hb0
      obtain ⟨us, hus, hb⟩ := Warp.bind_getElem_mem hb0
      exact (hf.1 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) l hl').2 hw'
    · simp [StepOut.fail] at hb0

/-- **What is read of the host's bytes is what the host gave.** -/
theorem heard {k' : Nat} {fp : Fp} {s : Strength Rd} {v : Val} (he : H.ev e = .own t (t, i) k' (.acc ⟨fp, .read s .ret v⟩)) (hf : ∀ l ∈ fp, Fixed k l) {a : Nat}
    (hi : ∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) : ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length :=
  load_of_inits V.he V.ha he hi fun w l hrf => by
    obtain ⟨hw, -, h1, h2⟩ := V.ha.wf.rf_wf _ _ _ hrf
    by_contra hn
    exact V.fixed hw hn h1 (hf l (by simpa [Exec.In, Exec.fp, he, Ev.fp] using h2))
end View

/-! ## A thread's path -/

theorem Quiet.no_meet {r : Rec} {i j : Nat} {l : Loc} {o : Offer} {ins : Offers} (h : Quiet k r) : (r.own[i]?).bind (·[j]?) ≠ some (.meet l o ins) := by
  intro hm
  obtain ⟨-, h | ⟨x, h, hq⟩⟩ := h
  · simp [h] at hm
  · rcases i with _ | i <;> rcases j with _ | j <;> simp [h] at hm
    subst hm; exact hq

/-- Later records meet later. -/
theorem meets_mono {t : Thread k} : ∀ {rs : List Rec} {s : State}, Prog.Later (env k d t) s rs → ∀ {i i' : Nat}, i < i' → ∀ {k1 j1 k2 j2 c w m c' w' m' : Nat} {o o' : Offer} {y y' : Offers},
    ((rs[i]?).bind fun r => (r.own[k1]?).bind (·[j1]?)) = some (.meet (.meet c w full m) o y) → ((rs[i']?).bind fun r => (r.own[k2]?).bind (·[j2]?)) = some (.meet (.meet c' w' full m') o' y') → m < m'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | r0 :: rs, s, ⟨z, s1, hv, hr⟩, i, i', hi, k1, j1, k2, j2, c, w, m, c', w', m', o, o', y, y', h, h' => by
    obtain ⟨i', rfl⟩ : ∃ q, i' = q + 1 := ⟨i' - 1, by omega⟩
    cases i with
    | zero =>
      obtain ⟨_, m1, hm1, -, hlm⟩ := (Warp.later_meets hr).2 _ _ _ (Warp.meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) h')
      obtain ⟨hlt, hl0⟩ := Warp.next_meets hv
      rw [ite_eq_left ⟨_, _, _, ⟨k1, j1, h⟩⟩] at hlt
      obtain ⟨_, -, hl0⟩ := hl0 _ _ _ ⟨k1, j1, h⟩
      rw [show (env k d t).meet = fun μ m => .meet t.1 (wp t) μ m from rfl] at hl0 hlm
      cases hl0; cases hlm; omega
    | succ i => exact meets_mono (i := i) (i' := i') ⟨z, hr⟩ (by omega) (by simpa using h) (by simpa using h')

/-- How far thread `t` is on its plan. -/
structure Lane (k : KLaunch) (d : KDecoded) (pre runs : Thread k → List Rec) (t : Thread k) (p post : List Rec) (ts : List (Option Entry)) (F' : List Entry) (z : State) : Prop where
  eq : pre t = p ++ post
  path : Path k d t (plan t) p ts F'
  ends : Ends k d t z p ts post F'
  run : Run (env k d t) (env k d t).start (pre t) z
  tail : ∃ tl, runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) z tl)

/-- Past a run that is as it should be, the thread's line had no step. -/
theorem Lane.clean {pre runs : Thread k → List Rec} {t : Thread k} {p post tl : List Rec} {ts : List (Option Entry)} {F' : List Entry} {z : State} (L : Lane k d pre runs t p post ts F' z) (h : pre t = p) (ht : tl = [] ∨ Prog.Past (env k d t) (pre t) z tl) :
    tl = [] ∨ Prog.NoStep (env k d t) z ∧ Prog.Later (env k d t) z tl :=
  ht.imp_right fun g => g.resolve_right fun ⟨r, hm, hf⟩ => by cases (L.path.passes r (h ▸ hm)).symm.trans hf

theorem View.lanes (V : View k d pre runs H) (t : Thread k) : ∃ p post ts F' z, Lane k d pre runs t p post ts F' z := by
  obtain ⟨z, tl, hz, ht⟩ := V.tails t
  obtain ⟨n, hs⟩ := follows V.set t
  obtain ⟨p, post, ts, F', h1, -, h2, h3⟩ := follow hs hz
  exact ⟨p, post, ts, F', z, h1, h2, h3, hz, tl, ht⟩

/-- A record that hears something wrong is at a meeting, which failed or whose wait is in it. -/
theorem Shape.parts {c w l m : Nat} {a : Act} {r : Rec} (h : Shape k d c w l m a r) (ho : ¬Right c w m a r) :
    (∃ (i j : Nat) (o : Offer) (ins : Offers), (r.own[i]?).bind (·[j]?) = some (Ev.meet (Loc.meet c w full m) o ins)) ∧ a.site.isSome ∧ (Bad a r ∨ ∃ (i j : Nat) (sem : Strength Rd) (v : Val), (r.own[i]?).bind (·[j]?) = some (Ev.acc ⟨[Loc.meet c w full m], .read sem (.wait (.reached 32)) v⟩)) := by
  cases h with
  | plain hs h =>
    refine (ho fun st hst o ins hm => ?_).elim
    have := (h.meets hst hm).2.1
    rw [hs] at this; cases this
  | @bad site arg ins hs ha hb hn => exact ⟨⟨0, 0, _, _, rfl⟩, by rw [hs]; rfl, .inl ⟨by rw [hs]; rfl, by simp⟩⟩
  | met hs ha hn => exact ⟨⟨0, 0, _, _, rfl⟩, by rw [hs]; rfl, .inr ⟨1, 0, _, _, rfl⟩⟩
  | tcldBad e hb hv => subst e; exact ⟨⟨1, 0, _, _, rfl⟩, rfl, .inl ⟨rfl, by simp⟩⟩
  | tcld e hv => subst e; exact ⟨⟨1, 0, _, _, rfl⟩, rfl, .inr ⟨2, 0, _, _, rfl⟩⟩

theorem Shape.of_site {c w l m : Nat} {a : Act} {r : Rec} (h : Shape k d c w l m a r) (ho : ¬Right c w m a r) : a.site.isSome := (h.parts ho).2.1

/-- A record that says of its meeting `m` what is wrong counts: its meeting failed, or its wait there is over. -/
def Counts (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (u : Thread k) (i : Nat) (x : Entry) (r : Rec) : Prop :=
  (Bad x.act r ∧ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) ∨
    ∃ (e : E) (j : Nat) (sem : Strength Rd) (v : Val), H.ev e = .own u (u, i) j (.acc ⟨[.meet u.1 (wp u) full x.m], .read sem (.wait (.reached 32)) v⟩)

section
variable (V : View k d pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State} (L : ∀ t, Lane k d pre runs t (P t) (Q t) (ts t) (F' t) (z t))
  {t u : Thread k} {i j k' m c w : Nat} {o o' : Offer} {ins ins' : Offers} {r : Rec} {x : Entry}
include V L

/-- **What a lane offers is what the plan has it offer**, if nothing wrong counts at an earlier meeting. -/
theorem offer (ih : ∀ u : Thread k, u.1.val = c → wp u = w → ∀ x r rs F'', Q u = r :: rs → F' u = x :: F'' → ¬Ok k u x r → x.m < m → ¬Counts runs H u (P u).length x r)
    (ho : ownAt runs u i k' j = some (.meet (.meet c w full m) o ins))
    (hp : (∃ (e : E) (k'' : Nat) (y : Ev Loc), H.ev e = .own u (u, i) k'' y) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) :
    u.1.val = c ∧ wp u = w ∧ ∃ x ∈ plan u, x.m = m ∧ x.act.site = some o.site ∧ (∀ v ∈ x.act.off u.1 (ln u), o.arg = v) := by
  obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨tl, he, ht⟩ := (L u).tail
  have e1 := (L u).eq
  have pre_ {r' : Rec} {i : Nat} (hr : (pre u)[i]? = some r') : (runs u)[i]? = some r' := by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr]
  -- what a record made at a step says
  have own {a : Act} {r' : Rec} {m' i j k' : Nat} {l : Loc} {o : Offer} {ins : Offers} (hr' : (pre u)[i]? = some r') (h : Shape k d u.1 (wp u) (ln u) m' a r') (hj : (r'.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
      l = .meet u.1 (wp u) full m' ∧ a.site = some o.site ∧ (∀ v ∈ a.off u.1 (ln u), o.arg = v) := by
    obtain ⟨s0, μ, hf⟩ := run_foot V.set (Keep.start V.set) (L u).run hr'
    exact h.meets hf V.set hj
  have fin {x : Entry} (hx : x ∈ plan u) (hr' : (pre u)[i]? = some r) (h : Shape k d u.1 (wp u) (ln u) x.m x.act r) :
      u.1.val = c ∧ wp u = w ∧ ∃ x ∈ plan u, x.m = m ∧ x.act.site = some o.site ∧ (∀ v ∈ x.act.off u.1 (ln u), o.arg = v) := by
    obtain ⟨h1, h2, h3⟩ := own hr' h hj
    cases h1
    exact ⟨rfl, rfl, x, hx, rfl, h2, h3⟩
  by_cases h1 : i < (P u).length
  · have hr1 : (P u)[i]? = some r := by
      rw [he, e1, List.append_assoc, List.getElem?_append_left h1] at hr; exact hr
    rcases (L u).path.at hr1 with ⟨-, hq, -⟩ | ⟨x, hx, -, hd, -⟩
    · exact (hq.no_meet hj).elim
    · obtain ⟨st, a, b⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨h1, h2, h3⟩ := hd.meets (List.mem_of_getElem? a) (List.mem_of_getElem? b)
      cases h1
      exact ⟨rfl, rfl, x, hx, rfl, h2, h3⟩
  -- the record is in the thread's next records, or past them
  have hin {r0 : Rec} (hr0 : (runs u)[(P u).length]? = some r0) (hlt : (P u).length < i) {k1 j1 : Nat} {y : Ev Loc} (hy : (r0.own[k1]?).bind (·[j1]?) = some y) : ∃ e, H.ev e = .own u (u, (P u).length) k1 y := by
    have hy : ownAt runs u (P u).length k1 j1 = some y := by simp [ownAt, hr0, hy]
    rcases hp with ⟨e, k'', y', he'⟩ | ha
    · exact V.back he' (.inl hlt) hy
    · exact ha hy
  have out : pre u = P u → tl = [] → False := fun h h' => by
    rw [he, h', List.append_nil, h] at hr
    exact h1 (List.getElem?_eq_some_iff.1 hr).1
  have hE := (L u).ends
  generalize hQ : Q u = q at hE
  generalize hF : F' u = f at hE
  rw [hQ] at e1
  cases hE with
  | live hv =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · obtain ⟨_, _, hv⟩ := hv; exact (hn.2 _ _ hv).elim
  | over hx =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · exact (hn.1 hx).elim
  | doomed hs hd =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, hl⟩
    · exact (out e1 ht).elim
    · have := hs hn tl hl
      rw [he, e1, List.getElem?_append_right (by omega)] at hr
      rw [this r (List.mem_of_getElem? hr)] at hj
      simp [Warp.fail_at] at hj
  | @untold r0 rs _ hq ho' =>
    have hr0 : (pre u)[(P u).length]? = some r0 := by rw [e1]; simp
    have hne : i ≠ (P u).length := fun e => by
      rw [e, pre_ hr0] at hr; cases hr; exact hq.no_meet hj
    refine (ho' fun st hst fp v hm hfix a hi => ?_).elim
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, hev⟩ := hin (pre_ hr0) (by omega) (k1 := k1) (j1 := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
    exact V.heard hev hfix hi
  | @wrong x r0 rs F'' hx ho' hb =>
    have hr0 : (pre u)[(P u).length]? = some r0 := by rw [e1]; simp
    have hxp : x ∈ plan u := by rw [(L u).path.split.1, hF]; simp
    by_cases hi : i = (P u).length
    · subst hi
      have : r = r0 := by rw [pre_ hr0] at hr; exact (Option.some.inj hr).symm
      subst this
      exact fin hxp hr0 hx
    · obtain ⟨⟨k1, j1, o1, ins1, hm⟩, hs, hc⟩ := hx.parts ho'
      have hlt : (P u).length < i := by omega
      have hm' := meets_mono (V.later u) hlt (by rw [pre_ hr0]; exact hm) (by rw [hr]; exact hj)
      obtain ⟨_, m1, -, -, hl⟩ := (Warp.later_meets (V.later u).choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt (rs := fun _ : Unit => runs u) (t := ()) (show ownAt (fun _ : Unit => runs u) () i k' j = some (.meet (.meet c w full m) o ins) from ho))
      rw [show (env k d u).meet = fun μ m => .meet u.1 (wp u) μ m from rfl] at hl
      cases hl
      refine (ih u rfl rfl x r0 rs F'' hQ hF ho' hm' ?_).elim
      rcases hc with hb' | ⟨i1, j2, sem, v, hw⟩
      · rcases V.all with ha | ha
        · obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hb hb')
          obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
          obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
          obtain ⟨e, hev⟩ := hin (pre_ hr0) hlt (k1 := k1) (j1 := j1) (y := .fail) (by simp [hk, hj1])
          exact (ha _ _ _ _ hev).elim
        · exact .inl ⟨hb', ha⟩
      · obtain ⟨e, hev⟩ := hin (pre_ hr0) hlt hw
        exact .inr ⟨e, i1, sem, v, hev⟩

/-- **No meeting that counts hears anything wrong.** -/
theorem truth : ∀ (m : Nat) (u : Thread k) (x : Entry) (r : Rec) (rs : List Rec) (F'' : List Entry), Q u = r :: rs → F' u = x :: F'' → ¬Ok k u x r → x.m = m → ¬Counts runs H u (P u).length x r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t x r rs F'' hQ hF ho hm hc
  subst hm
  have hr0 : (pre t)[(P t).length]? = some r := by rw [(L t).eq, hQ]; simp
  have hrun : (runs t)[(P t).length]? = some r := by
    obtain ⟨tl, he, -⟩ := (L t).tail
    rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr0).1, hr0]
  have hxp : x ∈ plan t := by rw [(L t).path.split.1, hF]; simp
  have hE : Shape k d t.1 (wp t) (ln t) x.m x.act r := by
    have := (L t).ends
    rw [hQ, hF] at this
    cases this with
    | wrong h => exact h
    | untold h => exact (ho fun st hst o ins hm => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hst
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
        exact (h.no_meet (i := i) (j := j) (by rw [hi]; exact hj)).elim).elim
  have ih' : ∀ u : Thread k, u.1.val = t.1.val → wp u = wp t → ∀ x' r rs F'', Q u = r :: rs → F' u = x' :: F'' → ¬Ok k u x' r → x'.m < x.m → ¬Counts runs H u (P u).length x' r :=
    fun u _ _ x' r rs F'' h1 h2 h3 h4 => ih _ h4 u x' r rs F'' h1 h2 h3 rfl
  -- an offer heard is the plan's
  have right {o' : Offer} {i j k' : Nat} {u : Thread k} {y : Offers} {q : Fin 32} (hh : ownAt runs u i k' j = some (.meet (.meet t.1 (wp t) full x.m) o' y)) (hl : ((k.prog d).env u).lane = q)
      (hp : (∃ (e : E) (k'' : Nat) (y : Ev Loc), H.ev e = .own u (u, i) k'' y) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) :
      x.act.site = some o'.site ∧ ∀ v ∈ x.act.off t.1 q, o'.arg = v := by
    obtain ⟨h1, h2, x', hx', hm', hs', ha'⟩ := offer V L ih' hh hp
    have hc : u.1 = t.1 := Fin.ext h1
    have hlu : q.val = ln u := by rw [← hl]; rfl
    unfold plan at hx'
    rw [hc, h2] at hx'
    obtain rfl := same_meet hxp hx' (hE.of_site ho) (by rw [hs']; rfl) hm'.symm
    refine ⟨hs', fun v hv => ?_⟩
    rw [hc, ← hlu] at ha'
    exact ha' v hv
  have ev {i j : Nat} {y : Ev Loc} (hy : (r.own[i]?).bind (·[j]?) = some y) : ownAt runs t (P t).length i j = some y := by simp [ownAt, hrun, hy]
  rcases hc with ⟨hb, hall⟩ | ⟨b, j, sem, v, hb⟩
  · have fine {ins : Offers} {o : Offer} {i j : Nat} (hm : (r.own[i]?).bind (·[j]?) = some (.meet (.meet t.1 (wp t) full x.m) o ins)) : Fine t.1 x.act ins := fun q o' hq => by
      obtain ⟨u, i', k1, j', y, hu, hlq⟩ := (V.met _ _ _ _ _ _ _ (ev hm) q o').1 hq
      exact right hu hlq (.inr hall)
    cases hE with
    | plain hs => rw [Bad, hs] at hb; cases hb.1
    | bad hs ha hn => exact hn (fine (i := 0) (j := 0) rfl)
    | met => exact hb.2 _ (.head _) _ (.tail _ (.head _))
    | tcldBad e hn => exact hn (e ▸ fine (i := 1) (j := 0) rfl)
    | tcld => exact hb.2 _ (.tail _ (.head _)) _ (.tail _ (.head _))
  · refine ho fun st hst o ins hm q => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    have hm := ev (i := i) (j := j) (by rw [hi]; exact hj)
    rw [← V.set.peers t] at hb
    have hq : (env k d t).lanes.testBit q := V.set.lanes t ▸ full_names q
    obtain ⟨_, _, _, u, hlu, a, ⟨i', k1, _, _, ha, j', o', y, ho'⟩, -⟩ := Warp.lane_joined V.set.apart V.later V.he (fun ha hlt hw => V.back ha (.inr ⟨rfl, hlt⟩) hw) V.ha hb hq (full_names q)
    exact ⟨o', (V.met _ _ _ _ _ _ _ hm q o').2 ⟨u, i', k1, j', y, ho', hlu⟩, right ho' hlu (.inl ⟨a, _, _, ha⟩)⟩
end
end Lachesis.MoeGemmSecond
