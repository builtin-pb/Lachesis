import Kernels.GemmListener.BuildView
import Proofs.Kit.Warp.Arrivals

/-! # What the lanes hear at their meetings is right

By the number of the meeting: whoever comes back from one has heard all lanes of its warp, each at the same entry of its own list, offering what the list has it offer. In the opening the lists are the same whatever a thread was told; behind it they are wherever the lanes' lists have the same meetings (`S`).
-/

namespace Lachesis.GemmListener
open Front Flow Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

/-- What the `v`-th load of an answer gave thread `t` is `a t v`, if it has been done. -/
def Heeded (runs : Thread k → List Rec) (st : Thread k → Nat → State) (H : Exec (ids (Thread k) Nat Nat Loc) E) (a : Thread k → Nat → Nat) : Prop :=
  ∀ {t : Thread k} {v i : Nat}, (loads t.1 0 (runs t))[v]? = some i → (∃ e j y, H.ev e = .own t (t, i) j y) → got (st t (i + 1)) = a t v

/-- The full mask names every lane. -/
theorem named (q : Fin 32) : full.testBit q = true := by revert q; decide
/-- So a wait for 32 is one for all that it names. -/
theorem View.all32 (V : View k d runs st H) {t : Thread k} {b : E} {r j s v} {l : Loc} (hb : H.ev b = .own t r j (.acc ⟨[l], .read s (.wait (.reached 32)) v⟩)) :
    H.ev b = .own t r j (.acc ⟨[l], .read s (.wait (.reached (((k.prog d).env t).peers full))) v⟩) := by rw [V.set.peers t]; exact hb

/-- A record that arrives at a meeting has one meeting. -/
theorem View.one (V : View k d runs st H) {t : Thread k} {i j n j1 n1 j2 n2 c w m : Nat} {r : Rec} (hr : (runs t)[i]? = some r) {s : Strength (Rd × Wr)} {u : Val} (h : (r.own[j]?).bind (·[n]?) = some (.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none u⟩)) {l l' : Loc} {o o' : Offer} {y y' : Offers}
    (h1 : (r.own[j1]?).bind (·[n1]?) = some (.meet l o y)) (h2 : (r.own[j2]?).bind (·[n2]?) = some (.meet l' o' y')) : j1 = j2 ∧ n1 = n2 := by
  have ow {j n : Nat} {e : Ev Loc} : ownAt runs t i j n = (r.own[j]?).bind (·[n]?) := by simp [ownAt, hr]
  obtain ⟨r0, s0, _, hF, hq⟩ := Warp.ownAt_step V.set.apart V.later (ow (e := .fail) ▸ h) (by simp)
  obtain ⟨pre, _, _, _, _, -, -, -, hp, -⟩ := Warp.meet_word Warp.no_meet hF ((hq (by simp)).1 (ow (e := .fail) ▸ h)) (List.mem_singleton_self _)
  have a := hp _ _ _ _ _ ((hq (by simp)).1 (ow (e := .fail) ▸ h1))
  have b := hp _ _ _ _ _ ((hq (by simp)).1 (ow (e := .fail) ▸ h2))
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

/-- A record of a meeting, whole or failed, by its first stages. -/
def Begun (c w m : Nat) (ord : Bool) (r : Rec) : Prop := r.unit = [] ∧ ((∃ o ins u v rest, r.own = [.meet (.meet c w full m) o ins, .acc ⟨[.meet c w full m], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none u⟩] ::
    [.acc ⟨[.meet c w full m], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩] :: rest) ∨
  ∃ o ins, r.own = [[.meet (.meet c w full m) o ins], [.fail]])

namespace Track
variable (T : Track k d runs st a N)

abbrev told (t : Thread k) (i : Nat) : St := toldAt {} (T.ts t) i
abbrev tag (t : Thread k) (i : Nat) : Option Entry := tagAt (T.ts t) i

/-- Thread `t` has come to entry `x` with its record `i`: it is on its way, or it is a meeting of the opening behind which there is none. -/
def Came (t : Thread k) (i : Nat) (x : Entry) : Prop := T.tag t i = some x ∨ i = (T.P t).length ∧ ∃ F' r post arg ins, T.F t = x :: F' ∧ T.Q t = r :: post ∧ x.v = 0 ∧ x.act.isMeet = true ∧ Looks k t.1 (wp t) x.m x.i x.act (T.told t i) r arg ins ∧ (x.act = .shfl → arg = wp t) ∧ ¬Right (wp t) x.i x.act ins

variable {T} {t u : Thread k} {i i' j n m : Nat} {x y : Entry} {r : Rec} {e : E}

theorem on (hi : i < (T.P t).length) (hr : (runs t)[i]? = some r) : (T.P t)[i]? = some r := by rwa [T.eq t, List.getElem?_append_left hi] at hr
theorem at_ (hi : i < (T.P t).length) (hr : (runs t)[i]? = some r) : At1 k d t (a t) {} (plan a N t) (T.ts t) i r := (T.path t).facts.2.2.1 (on hi hr)
theorem tag_lt_len (h : T.tag t i = some x) : i < (T.P t).length := by
  rw [← (T.path t).facts.1]
  by_contra hn
  rw [tag, tagAt, List.getElem?_eq_none (by omega)] at h; cases h
theorem tag_rec (h : T.tag t i = some x) : ∃ r, (runs t)[i]? = some r := ⟨(T.P t)[i]'(tag_lt_len h), by rw [T.eq t, List.getElem?_append_left (tag_lt_len h)]; exact List.getElem?_eq_getElem _⟩
theorem made (h : T.tag t i = some x) (hr : (runs t)[i]? = some r) : (∃ F2, Upto (plan a N t) {} (T.ts t) i (x :: F2)) ∧ (x.lead = true → (T.told t i).fl = true) ∧ Made k d t (a t) (T.told t i) x r (T.told t (i + 1)) := by
  rcases at_ (tag_lt_len h) hr with ⟨h1, -⟩ | ⟨x', F2, h1, h2, h3, h4⟩
  all_goals change T.tag t i = _ at h1
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1; exact ⟨⟨F2, h2⟩, h3, h4⟩
theorem mem (h : T.tag t i = some x) : x ∈ plan a N t := (T.path t).tag_mem h

theorem Came.upto (h : T.Came t i x) : ∃ F2, Upto (plan a N t) {} (T.ts t) i (x :: F2) := by
  rcases h with h | ⟨rfl, F', r, post, arg, ins, h, -⟩
  · obtain ⟨r, hr⟩ := tag_rec h; exact (made h hr).1
  · rcases (T.path t).facts.2.2.2 with h1 | ⟨h1, -⟩
    · exact ⟨F', h ▸ h1⟩
    · rw [h] at h1; cases h1
theorem Came.mem (h : T.Came t i x) : x ∈ plan a N t := by obtain ⟨F2, F1, e, -⟩ := h.upto; rw [e]; simp

variable (V : View k d runs st H)
include V

theorem lt_all (t : Thread k) : (plan a N t).Pairwise Entry.lt := acts_lt V.set.host.depth.1
theorem lt_iff (h : T.tag t i = some x) (h' : T.tag t i' = some y) : i < i' ↔ x.lt y := by
  refine ⟨(T.path t).tag_lt (lt_all V t) h h', fun hl => ?_⟩
  by_contra hn
  rcases Nat.lt_or_ge i' i with h1 | h1
  · exact Entry.lt_asymm hl ((T.path t).tag_lt (lt_all V t) h' h h1)
  · obtain rfl : i = i' := by omega
    rw [h] at h'; cases h'; exact Entry.lt_irrefl hl
/-- One entry has one record. -/
theorem tag_eq (h : T.tag t i = some x) (h' : T.tag t i' = some x) : i = i' := by
  rcases Nat.lt_trichotomy i i' with e | e | e
  · exact (Entry.lt_irrefl ((lt_iff V h h').1 e)).elim
  · exact e
  · exact (Entry.lt_irrefl ((lt_iff V h' h).1 e)).elim
theorem Came.past (h : T.Came t i x) (hy : y ∈ plan a N t) (hl : y.lt x) : Passed {} (T.ts t) i y := by
  obtain ⟨F2, F1, e, h⟩ := h.upto
  have hp := lt_all (a := a) (N := N) V t
  rw [e] at hy hp
  obtain ⟨-, h2, -⟩ := List.pairwise_append.1 hp
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact (Entry.lt_irrefl hl).elim
    · exact (Entry.lt_asymm hl ((List.pairwise_cons.1 h2).1 y hy)).elim
theorem Came.all (h : T.Came t i x) (hy : y ∈ plan a N t) (hl : y.lt x) (h0 : y.lead = false) : ∃ i' < i, T.tag t i' = some y :=
  (h.past V hy hl).resolve_right fun ⟨_, _, h, _⟩ => by rw [h0] at h; cases h
theorem Came.behind (h : T.Came t i x) (h' : T.tag t i' = some y) (hi : i' < i) : y.lt x := by
  rcases h with h | ⟨-, F', _, _, _, _, h, -⟩
  · exact (lt_iff V h' h).1 hi
  · exact (T.path t).tag_end (lt_all V t) h' (h ▸ .head _)

/-! ## What the thread goes by -/

/-- As long as the base of Tensor Memory is read as 0, it is so, and no meeting is missed. -/
theorem zero (hi : i ≤ (T.P t).length) (h : ∀ i' < i, ∀ y, T.tag t i' = some y → y.act = .ptr → (T.told t (i' + 1)).ptr = 0) : (T.told t i).ptr = 0 ∧ (T.told t i).slip = 0 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) fun i' hi' => h i' (by omega)
    cases e : T.tag t i with
    | none => rw [told, toldAt_stay e]; exact ⟨h1, h2⟩
    | some y =>
      obtain ⟨r, hr⟩ := tag_rec e
      obtain ⟨-, -, hm⟩ := made e hr
      cases hm with
      | did _ hd =>
        obtain ⟨h3, h4, -⟩ := hd.keeps h1
        exact ⟨if hy : y.act = .ptr then h i (by omega) y e hy else h4 hy, h3.trans h2⟩
      | stray _ _ hx => rw [hx.2]; exact ⟨h1, h2⟩
omit V in
theorem Came.len (h : T.Came t i x) : i ≤ (T.P t).length := h.elim (fun h => (tag_lt_len h).le) fun h => h.1.le
theorem Came.zero (h : T.Came t i x) (hv : x.v = 0) : (T.told t i).ptr = 0 ∧ (T.told t i).slip = 0 :=
  Track.zero V h.len fun _ hi _ hy ha => (last_ptr h.mem hv (Track.mem hy) ha (h.behind V hy hi)).elim

/-- What a thread that has come to a meeting offers there, and hears. -/
theorem Came.looks (h : T.Came t i x) (hs : x.act.isMeet = true) (h0 : (T.told t i).ptr = 0 ∧ (T.told t i).slip = 0) (hr : (runs t)[i]? = some r) :
    ∃ arg ins, Looks k t.1 (wp t) x.m x.i x.act (T.told t i) r arg ins ∧ (T.tag t i = some x → x.v = 0 → Right (wp t) x.i x.act ins ∨ r.fails = true ∧ ∃ i n, x.act = .barSync i n) ∧ (T.tag t i = none → x.act = .shfl → arg = wp t) := by
  rcases h with h | ⟨rfl, F', r', post, arg, ins, h1, h2, h3, h4, h5, h7, h6⟩
  · obtain ⟨-, -, hm⟩ := made h hr
    cases hm with
    | did hm hd ho _ =>
      rw [h0.2, Nat.add_zero] at hm; subst hm
      obtain ⟨arg, ins, hl, -⟩ := hd.looks h0.1 hs
      refine ⟨arg, ins, hl, fun _ hv => (ho hv hs).imp_left fun ho => ?_, fun h' => by rw [h] at h'; cases h'⟩
      obtain ⟨j, hj⟩ := hl.there
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
      exact ho st (List.mem_of_getElem? h1) _ _ _ (List.mem_of_getElem? h2)
    | stray _ _ hx => rcases hx.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] at hs <;> cases hs
  · rw [T.eq t, h2, List.getElem?_append_right le_rfl] at hr
    simp at hr; subst hr
    exact ⟨arg, ins, h5, fun h => absurd (tag_lt_len h) (lt_irrefl _), fun _ => h7⟩

/-- What stops a thread's list. -/
theorem halts {post : List Rec} (hQ : T.Q t = r :: post) : (Quiet k d r ∧ ¬Heard k d r) ∨ (∃ x, T.Came t (T.P t).length x ∧ x.v = 0 ∧ x.act.isMeet = true ∧ Begun t.1 (wp t) x.m x.act.ord r ∧ ∃ arg ins, Looks k t.1 (wp t) x.m x.i x.act (T.told t (T.P t).length) r arg ins ∧ ¬Right (wp t) x.i x.act ins) ∨
    ∃ (v s : Nat) (u : Val), (loads t.1 0 (runs t))[v]? = some (T.P t).length ∧ got (st t ((T.P t).length + 1)) ≠ a t v ∧ r = ⟨[[.acc ⟨by_ t.1 (respAt s) 16, .read .weak .ret u⟩]], []⟩ := by
  have hlen : (runs t)[(T.P t).length]? = some r := by rw [T.eq t, hQ]; simp
  rcases T.ends t with ⟨h, -⟩ | ⟨r', post', hQ', hs⟩
  · rw [hQ] at h; cases h
  rw [hQ] at hQ'; cases hQ'
  have hend := (T.path t).facts.2.2.2
  generalize hq : toldAt {} (T.ts t) (T.P t).length = q at hs
  generalize hF : T.F t = F at hs
  have upto {x : Entry} {F'} (h : F = x :: F') : ∃ F2, Upto (plan a N t) {} (T.ts t) (T.P t).length (x :: F2) := by
    rcases hend with h1 | ⟨h1, -⟩
    · exact ⟨F', by rw [← h, ← hF]; exact h1⟩
    · rw [hF, h] at h1; cases h1
  have onl {x : Entry} {F'} (h : F = x :: F') : x ∈ plan a N t := by obtain ⟨F2, F1, e, -⟩ := upto h; rw [e]; simp
  -- a meeting of the opening
  have key {x : Entry} {F' : List Entry} {arg : Nat} {ins : Offers} (h : F = x :: F') (hv : x.v = 0) (hm : x.act.isMeet = true) (hu : Begun t.1 (wp t) (T.m t) x.act.ord r) (hl : q.ptr = 0 → Looks k t.1 (wp t) (T.m t) x.i x.act q r arg ins) (hsh : x.act = .shfl → arg = wp t) (hw : ¬Right (wp t) x.i x.act ins) (hsl : x.m = T.m t + q.slip) :
      ∃ x, T.Came t (T.P t).length x ∧ x.v = 0 ∧ x.act.isMeet = true ∧ Begun t.1 (wp t) x.m x.act.ord r ∧ ∃ arg ins, Looks k t.1 (wp t) x.m x.i x.act (T.told t (T.P t).length) r arg ins ∧ ¬Right (wp t) x.i x.act ins := by
    have h0 := Track.zero (T := T) (t := t) V le_rfl fun i' hi' y hy ha => (last_ptr (onl h) hv (mem hy) ha ((T.path t).tag_end (lt_all V t) hy (by rw [hF, h]; exact .head _))).elim
    rw [told, hq] at h0
    rw [h0.2, Nat.add_zero] at hsl
    have hl := hl h0.1
    rw [← hsl, ← hq] at hl
    rw [← hsl] at hu
    exact ⟨x, .inr ⟨rfl, F', r, post, arg, ins, hF.trans h, hQ, hv, hm, hl, hsh, hw⟩, hv, hm, hu, arg, ins, hl, hw⟩
  cases hs with
  | param h o => exact .inl ⟨h, o⟩
  | @meet x F' told arg rest hv hm hsl ha hg hw =>
    have hf := (stands (onl rfl)).2
    have sh : x.act = .shfl → arg = wp t := fun e => ha _ (by rw [e]; rfl)
    refine .inr (.inl (key rfl hv hm ⟨rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩ (fun h0 => ⟨⟨0, rfl⟩, fun {st l o y} h1 h2 => ?_, given_agr h0 (fun a e => ?_) hg, fun e => .inl (sh e), .inl ⟨1, _, _, rfl⟩⟩) sh hw hsl))
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h2
      have h3 : ((⟨met t.1 (wp t) (T.m t) x.i arg x.act.ord told ++ rest, []⟩ : Rec).own[j]?).bind (·[n]?) = some (.meet l o y) := by rw [hj]; exact hn
      obtain ⟨rfl, rfl⟩ := V.one hlen (j := 0) (n := 1) rfl (j1 := 0) (n1 := 0) rfl h3
      simp [met] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3; exact ⟨rfl, rfl, rfl⟩
    · rw [e] at hf; simp only at hf; omega
  | @bad x F' arg ins hv hm hsl ha hg hb hw =>
    have hf := (stands (onl rfl)).2
    have sh : x.act = .shfl → arg = wp t := fun e => ha _ (by rw [e]; rfl)
    exact .inr (.inl (key rfl hv hm ⟨rfl, .inr ⟨_, _, rfl⟩⟩ (fun h0 => .failed (given_agr h0 (fun a e => by rw [e] at hf; simp only at hf; omega) hg) hb) sh hw hsl))
  | @answer x F' s v u hx h =>
    refine .inr (.inr ⟨v, s, u, ?_, h, rfl⟩)
    have h8 : wp t < 8 := V.set.wp_lt t
    have hs : s = v % 2 := by
      have := only (onl rfl); unfold Only at this; rw [hx] at this
      obtain ⟨-, v', -, h⟩ := this
      have := congrArg Entry.act h; rw [hx] at this; cases this; rfl
    have := (T.path t).answers (j0 := 0) (post := (⟨[[.acc ⟨by_ t.1 (respAt s) 16, .read .weak .ret u⟩]], []⟩ : Rec) :: post) (acts_answers h8) (fun x hx s v e => ?_) (fun x hx hl => ((stands hx).1 hl).2.1)
    · have := this.2 hF (v := v) (by simp [ansOf, hx]) rfl ?_
      · rw [← hQ, ← T.eq t] at this; simpa using this.2
      · exact ⟨s, by rw [hs]; exact Nat.mod_lt _ (by decide), u, rfl⟩
    · have := only hx; unfold Only at this; rw [e] at this
      obtain ⟨-, v', -, h⟩ := this
      have := congrArg Entry.act h
      rw [e] at this; cases this; exact Nat.mod_lt _ (by decide)
end Track

/-! ## What is heard -/

/-- What the lanes offer at entry `x`: its line, what all agree on, and the warp's number. -/
def Agreed (k : KLaunch) (c w : Nat) (x : Entry) (ins : Offers) : Prop := ∀ (j : Fin 32) (o : Offer), ins j = some o →
  o.site = x.i ∧ (∀ g, x.act.agr k c = some g → o.arg = g) ∧ (x.act = .shfl → x.v = 0 → o.arg = w)

theorem Agreed.right {c w : Nat} {x : Entry} {ins : Offers} (h : Agreed k c w x ins) (ha : ∀ j, ∃ o, ins j = some o) (hv : x.v = 0) : Right w x.i x.act ins := fun j => by
  obtain ⟨o, ho⟩ := ha j
  obtain ⟨h1, -, h4⟩ := h j o ho
  refine ⟨o, ho, h1, fun v hv' => ?_⟩
  unfold offer at hv'
  split at hv' <;> cases hv'
  exact h4 ‹_› hv
theorem Agreed.fine {c w : Nat} {x : Entry} {ins : Offers} {arg : Nat} (h : Agreed k c w x ins) (hs : x.act.isMeet = true) (ha : ∀ g, x.act.agr k c = some g → arg = g) : ¬Amiss x.i x.act arg ins := by
  rintro ⟨j, o, ho, h1⟩
  obtain ⟨h2, h3, -⟩ := h j o ho
  rcases h1 with h1 | ⟨a, b, c', d', e⟩
  · exact h1 h2
  · obtain ⟨g, hg⟩ := Act.agreed (k := k) (c := c) hs a b c' d'
    exact e ((h3 g hg).trans (ha g hg).symm)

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

/-- The warps whose lanes have the same meetings behind the opening too, and read 0 for the base of Tensor Memory as far as they go. -/
structure Same (T : Track k d runs st a N) (H : Exec (ids (Thread k) Nat Nat Loc) E) (S : Nat → Nat → Prop) : Prop where
  meets : ∀ {u u' : Thread k}, S u.1 (wp u) → u.1 = u'.1 → wp u = wp u' → ∀ {x y : Entry}, x ∈ plan a N u → y ∈ plan a N u' → x.act.isMeet = true → y.act.isMeet = true → x.m = y.m → x = y
  zero : ∀ {u : Thread k}, S u.1 (wp u) → ∀ {i i' : Nat} {y : Entry}, Nears runs H u i → i' < i → T.tag u i' = some y → y.act = .ptr → (T.told u (i' + 1)).ptr = 0

/-- A thread has done with its meeting `m`: its wait is over, or there is nothing that is not done. -/
def Over (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (u : Thread k) (i m : Nat) : Prop :=
  (∃ (e : E) (j : Nat) (s : Strength Rd) (v : Val), H.ev e = .own u (u, i) j (.acc ⟨[.meet u.1 (wp u) full m], .read s (.wait (.reached 32)) v⟩)) ∨ All runs H

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {S : Nat → Nat → Prop} {t u : Thread k} {i i' j n m : Nat} {x y : Entry} {r : Rec} {e : E}
include V

/-- The lanes that a thread has heard have come. -/
theorem Over.far (hO : Over runs H u i m) {ins : Offers} {o o' : Offer} {j n : Nat} (h : ownAt runs u i j n = some (.meet (.meet u.1 (wp u) full m) o' ins)) {q : Fin 32} (ho : ins q = some o) :
    ∃ (u' : Thread k) (i' j' n' : Nat) (y : Offers), u'.1 = u.1 ∧ wp u' = wp u ∧ ln u' = q ∧ ownAt runs u' i' j' n' = some (.meet (.meet u.1 (wp u) full m) o y) ∧ Nears runs H u' i' := by
  obtain ⟨u', i', j', n', y, hu', hq⟩ := (V.met _ _ _ _ _ _ _ h q o).1 ho
  obtain ⟨_, m', -, -, hl⟩ := (Warp.later_meets (V.later u').choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt (rs := runs) (t := u') hu')
  rw [show (env k d u').meet _ m' = .meet u'.1 (wp u') _ m' from rfl] at hl
  obtain ⟨h1, h2, -, h3⟩ := Loc.meet.inj hl
  have hc : u'.1 = u.1 := Fin.ext h1.symm
  have hln : ln u' = q := by rw [← hq]; rfl
  refine ⟨u', i', j', n', y, hc, h2.symm, hln, hu', ?_⟩
  rcases hO with ⟨b, jb, s, v, hb⟩ | h
  · obtain ⟨_, _, _, u2, hl2, a, ⟨i2, k2, _, _, ha, j2, o2, y2, ho2⟩, -⟩ := Warp.lane_joined V.set.apart V.later V.he (fun ha hlt hw => V.back ha (.inr ⟨rfl, hlt⟩) hw) V.ha (V.all32 hb) (by rw [V.set.lanes]; exact named q) (named q)
    obtain ⟨h4, h5, -⟩ := Warp.arrive_meets V.set.apart V.later V.he ha
    obtain rfl : u2 = u' := thread_ext (h4.trans h1) (h5.trans h2) (by rw [hln, ← hl2]; rfl)
    obtain rfl := Warp.meet_record (fun _ _ _ _ h => (Loc.meet.inj h).2.2.2) (V.later u2) ho2 hu'
    exact .of ha
  · exact .inr h
/-- After a wait that is over all lanes have been heard. -/
theorem Over.all_ {ins : Offers} {o' : Offer} {j n : Nat} (h : ownAt runs u i j n = some (.meet (.meet u.1 (wp u) full m) o' ins)) {b : E} {jb : Nat} {s : Strength Rd} {v : Val} (hb : H.ev b = .own u (u, i) jb (.acc ⟨[.meet u.1 (wp u) full m], .read s (.wait (.reached 32)) v⟩)) (q : Fin 32) : ∃ o, ins q = some o := by
  obtain ⟨_, _, _, u2, hl2, a, ⟨i2, k2, _, _, ha, j2, o2, y2, ho2⟩, -⟩ := Warp.lane_joined V.set.apart V.later V.he (fun ha hlt hw => V.back ha (.inr ⟨rfl, hlt⟩) hw) V.ha (V.all32 hb) (by rw [V.set.lanes]; exact named q) (named q)
  exact ⟨o2, (V.met _ _ _ _ _ _ _ h q o2).2 ⟨u2, i2, k2, j2, y2, ho2, hl2⟩⟩

/-- Who goes past a record has done with its meeting. -/
theorem Looks.over {arg : Nat} {ins : Offers} {w : Nat} {q : St} {x : Act} (h : Looks k u.1 (wp u) m w x q r arg ins) (hf : Nears runs H u i) (hi : i' < i) (hr : (runs u)[i']? = some r) : Over runs H u i' m := by
  rcases h.waits with ⟨j, s, v, h⟩ | ⟨h, -⟩
  · obtain ⟨e, he⟩ := V.there hf hi hr h; exact .inl ⟨e, j, s, v, he⟩
  · refine .inr (V.all.resolve_left fun hn => ?_)
    obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 h2
    obtain ⟨e, he⟩ := V.there hf hi hr (j := j) (n := n) (y := .fail) (by rw [hj]; exact hn')
    exact hn _ _ _ _ he

variable (hS : Same T H S)
include hh hS

/-- What holds of the meetings before the `m`-th. -/
def Before_ (T : Track k d runs st a N) (H : Exec (ids (Thread k) Nat Nat Loc) E) (S : Nat → Nat → Prop) (m : Nat) : Prop := ∀ (u : Thread k) (i : Nat) (x : Entry), T.Came u i x → x.act.isMeet = true → x.m < m → x.v = 0 ∨ S u.1 (wp u) →
  ∀ {r : Rec} {arg : Nat} {ins : Offers}, (runs u)[i]? = some r → Looks k u.1 (wp u) x.m x.i x.act (T.told u i) r arg ins → Over runs H u i x.m → Agreed k u.1 (wp u) x ins

theorem zero_at (h : T.Came u i x) (hf : Nears runs H u i) (hv : x.v = 0 ∨ S u.1 (wp u)) : (T.told u i).ptr = 0 ∧ (T.told u i).slip = 0 :=
  hv.elim (h.zero V) fun hs => Track.zero V h.len fun _ hi _ hy ha => hS.zero hs hf hi hy ha

/-- **A lane that is at the `m`-th meeting is at the same entry.** -/
theorem mates (ih : Before_ T H S m) (hx : x ∈ plan a N u) (hs : x.act.isMeet = true) (hm : x.m = m) (hv : x.v = 0 ∨ S u.1 (wp u)) (hc : u'.1 = u.1) (hw : wp u' = wp u) (hf : Nears runs H u' i') {o : Offer} {ins : Offers} (ho : ownAt runs u' i' j n = some (.meet (.meet u.1 (wp u) full m) o ins)) :
    T.Came u' i' x ∧ ∃ r arg, (runs u')[i']? = some r ∧ Looks k u'.1 (wp u') x.m x.i x.act (T.told u' i') r arg ins ∧ o = ⟨x.i, arg⟩ := by
  obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨st0, hst, hmt⟩ := Option.bind_eq_some_iff.1 hj
  have hst := List.mem_of_getElem? hst
  have hmt := List.mem_of_getElem? hmt
  have hx' : x.v = 0 → x ∈ plan a N u' := fun h => by
    have := same_open (l' := ln u') (a' := a u') (V' := N u') hx h hs
    unfold plan el; rwa [hc, hw]
  -- a meeting of the same number is the same
  have fin {y : Entry} (hy : T.Came u' i' y) (hys : y.act.isMeet = true) (hv' : y.v = 0 ∨ S u'.1 (wp u')) (h0 : x.v = 0 → y.v = 0) {arg : Nat} {ins' : Offers} (hl : Looks k u'.1 (wp u') y.m y.i y.act (T.told u' i') r arg ins') :
      T.Came u' i' x ∧ ∃ r arg, (runs u')[i']? = some r ∧ Looks k u'.1 (wp u') x.m x.i x.act (T.told u' i') r arg ins ∧ o = ⟨x.i, arg⟩ := by
    obtain ⟨h1, h2, rfl⟩ := hl.only hst hmt
    obtain ⟨h3, h4, -, h5⟩ := Loc.meet.inj h1
    have e : x = y := by
      rcases hv with hv | hv
      · exact meet_uniq (hx' hv) hy.mem hs hys (hm.trans h5)
      · exact hS.meets hv hc.symm hw.symm hx hy.mem hs hys (hm.trans h5)
    subst e
    exact ⟨hy, r, arg, hr, hl, h2⟩
  have hvS {y : Entry} (h : x.v = 0 → y.v = 0) : y.v = 0 ∨ S u'.1 (wp u') := hv.imp h fun h => by rw [hc, hw]; exact h
  by_cases hlt : i' < (T.P u').length
  · rcases Track.at_ hlt hr with ⟨ht, h⟩ | ⟨y, F2, ht, -, -, hmd⟩
    · exfalso
      rcases h with ⟨h, -⟩ | ⟨_, _, _, _, h⟩
      · exact h.no_meet hst hmt
      · exact h.no_meet hst hmt
    have hy : T.Came u' i' y := .inl ht
    by_cases hb : y.v ≠ 0 ∧ x.v = 0
    · -- the thread has been at `x` before
      exfalso
      obtain ⟨i0, hi0, ht0⟩ := hy.all V (hx' hb.2) (.inl (by omega)) (by
        by_contra hn
        have := ((stands hx).1 (by simpa using hn)).1; rw [hs] at this; cases this)
      obtain ⟨r0, hr0⟩ := Track.tag_rec ht0
      obtain ⟨arg, ins0, hl, -⟩ := Track.Came.looks V (.inl ht0) hs (Track.Came.zero V (.inl ht0) hb.2) hr0
      obtain ⟨j0, hj0⟩ := hl.there
      have := meets_mono (V.later u') hi0 (by rw [hr0]; exact hj0) (by rw [hr]; exact hj)
      omega
    · have h0 : x.v = 0 → y.v = 0 := fun h => by by_contra hn; exact hb ⟨hn, h⟩
      have hz := zero_at V hh hS hy hf (hvS h0)
      cases hmd with
      | stray _ h _ => exact (h.no_meet hst hmt).elim
      | did hmm hd _ _ =>
        cases hys : y.act.isMeet with
        | false => exact (hd.no_meet hz.1 hys hst hmt).elim
        | true => obtain ⟨arg, ins', hl, -⟩ := hy.looks V hys hz hr; exact fin hy hys (hvS h0) h0 hl
  cases hQ : T.Q u' with
  | nil =>
    have := (List.getElem?_eq_some_iff.1 hr).1
    rw [T.eq u', hQ, List.append_nil] at this; exact absurd this hlt
  | cons r0 post =>
    have hr0 : (runs u')[(T.P u').length]? = some r0 := by rw [T.eq u', hQ]; simp
    by_cases he : i' = (T.P u').length
    · subst he
      rw [hr] at hr0; cases hr0
      rcases Track.halts V hQ with ⟨h, -⟩ | ⟨y, hy, hy0, hys, -, arg, ins', hl, -⟩ | ⟨_, _, _, -, -, rfl⟩
      · exact (h.no_meet hst hmt).elim
      · exact fin hy hys (.inl hy0) (fun _ => hy0) hl
      · simp at hst; subst hst; simp at hmt
    · exfalso
      have hp : (T.P u').length < i' := by omega
      rcases Track.halts V hQ with ⟨h, hn⟩ | ⟨y, hy, hy0, hys, -, arg, ins', hl, hn⟩ | ⟨v, s, w, h, hn, rfl⟩
      · exact hn (V.heard h fun h => V.there hf hp hr0 h)
      · obtain ⟨j0, hj0⟩ := hl.there
        have hlm := meets_mono (V.later u') hp (by rw [hr0]; exact hj0) (by rw [hr]; exact hj)
        have hsd := ih u' _ y hy hys hlm (.inl hy0) hr0 hl (hl.over V hf hp hr0)
        rcases hl.waits with ⟨jb, s, v, h⟩ | ⟨-, h⟩
        · obtain ⟨b, hb⟩ := V.there hf hp hr0 h
          exact hn (hsd.right (Over.all_ V (by simp only [ownAt, hr0, Option.bind_some]; exact hj0) hb) hy0)
        · exact hsd.fine hys hl.agr h
      · obtain ⟨e, he⟩ := V.there hf hp hr0 (j := 0) (n := 0) rfl
        exact hn (hh h ⟨e, _, _, he⟩)

/-- **What is heard is right.** -/
theorem truth : ∀ m, Before_ T H S m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro u i x hc hs hlt hv r arg ins hr hl hO q o ho
  have ih := IH x.m hlt
  obtain ⟨j0, hj0⟩ := hl.there
  obtain ⟨u', i', j', n', y, hc', hw', hln, ho', hf'⟩ := hO.far V (j := j0) (n := 0) (by simp only [ownAt, hr, Option.bind_some]; exact hj0) ho
  obtain ⟨hcame, r', arg', hr', hl', rfl⟩ := mates V hh hS ih hc.mem hs rfl hv hc' hw' hf' ho'
  have hv' : x.v = 0 ∨ S u'.1 (wp u') := hv.imp_right fun h => by rw [hc', hw']; exact h
  have hz := zero_at V hh hS hcame hf' hv'
  refine ⟨rfl, fun g hg => hl'.agr g (by rw [hc']; exact hg), fun he h0 => ?_⟩
  · obtain ⟨arg2, ins2, hl2, h3, h4⟩ := hcame.looks V hs hz hr'
    obtain ⟨j2, hj2⟩ := hl2.there
    obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hj2
    obtain ⟨-, h7, rfl⟩ := hl'.only (List.mem_of_getElem? h5) (List.mem_of_getElem? h6)
    obtain rfl : arg2 = arg' := by injection h7
    rw [← hw']
    cases ht : T.tag u' i' with
    | none => exact h4 ht he
    | some z =>
      have hzx : z = x := by
        rcases hcame with h | ⟨h, -⟩
        · rw [ht] at h; cases h; rfl
        · have := Track.tag_lt_len ht; omega
      subst hzx
      refine (hl2.sh he).resolve_right fun ⟨j, o, h8, h9⟩ => ?_
      rcases h3 ht h0 with h3 | ⟨-, _, _, h3⟩
      · obtain ⟨o', h10, h11, -⟩ := h3 j; rw [h8] at h10; cases h10; exact h9 h11
      · rw [he] at h3; cases h3
end
end Lachesis.GemmListener
