import Kernels.Llama4RoutingNext.Access
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.LaneStep

/-! # No thread waits for ever -/

namespace Lachesis.Llama4RoutingNext
open Front

/-! ## Rounds and meetings in a trace -/

def barsIn (P : List (Nat × Bool)) : Nat := (P.filter (·.2)).length

theorem barsIn_append (P Q : List (Nat × Bool)) : barsIn (P ++ Q) = barsIn P + barsIn Q := by simp [barsIn]

theorem site_bars' (i : Item) : barsIn i.site.toList = i.bars := (Item.site_bars i).symm

theorem Counts.ph_eq : ∀ {F : List Entry} {p m : Nat}, Counts p m F → ∀ x ∈ F, x.ph = p + barsIn ((sitesOf F).take (x.mt - m))
  | [], _, _, _, x, hx => by simp at hx
  | z :: F, p, m, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h.1, h.2.1, Nat.sub_self]; rfl
    · have ih := h.2.2.ph_eq x hx
      have hl := (h.2.2.le x hx).2
      have e : (sitesOf (z :: F)).take (x.mt - m) = z.item.site.toList ++ (sitesOf F).take (x.mt - (m + z.item.meets)) := by
        rw [sitesOf_cons, List.take_append, List.take_of_length_le (by rw [← Item.site_meets]; omega), ← Item.site_meets, Nat.sub_sub]
      rw [e, barsIn_append, site_bars', ih]; omega

theorem plan_bars (k : KLaunch) (c w w' : Nat) : barsIn (plan k (active k) c w) = barsIn (plan k (active k) c w') := by
  unfold plan
  simp only [barsIn_append]
  have (w : Nat) : barsIn (if c = 0 ∧ w % 2 ^ 32 = 3 then [(118, false)] else []) = 0 := by split <;> rfl
  rw [this, this]

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry} {n : Thread k → Nat} {s : Thread k → TState Reg}

theorem trace_sites (t : Thread k) (B : Nat → List Nat) : sitesOf (trace k (active k) t B) = plan k (active k) t.1 ((B 0).headD 0) := thread_meets 0 0

/-- Thread `t` waits for good, at entry `x`, its record `i`, by event `b`: for its warp, or for its CTA. -/
structure Stuck (runs : Thread k → List (StepOut Loc)) (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (t : Thread k) (x : Entry) (i : Nat) (b : E) (cta : Bool) : Prop where
  mem : x ∈ trace k (active k) t (A t)
  site : ∃ a as z, x.item = .act a as ∧ a.site = some z
  waits : G.WaitsAt D b
  at_ : ∃ k' y, G.ev b = .own t (t, i) k' y
  tag : ∃ tg, (ts t)[i]? = some tg ∧ tg.label? = some x.label
  come : ∃ a v, D a ∧ G.ev a = .own t (t, i) 0 (.acc ⟨[.meet t.1 (t.2.val / 32) full x.mt], .rmw .weak .rendezvousArrive none v⟩)
  warp : cta = false → ∃ v, G.ev b = .own t (t, i) 1 (.acc ⟨[.meet t.1 (t.2.val / 32) full x.mt], .read .weak (.wait (.reached 32)) v⟩)
  bar : cta = true → x.item.bars = 1 ∧ ∃ a, D a ∧ G.Arrives (.bar t.1 0) 0 128 1 t a ∧ G.WaitsOn (.bar t.1 0) (G.rv a).phase t b ∧ G.po a b ∧ round runs G a = x.ph

def AllDone (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (t : Thread k) : Prop := ∀ e r k' y, G.ev e = .own t r k' y → D e

section
variable (a : Ctx k d runs runs G D) (hh : G.HangAt D) (L : ∀ t, Lane k d runs G D t (active k) (A t) (ts t) (F' t) (n t) (s t))
include a hh L

theorem stuck_or_done (t : Thread k) : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c := by
  by_cases hall : AllDone G D t
  · exact .inl hall
  right
  unfold AllDone at hall; push Not at hall
  obtain ⟨e, r, k0, y0, he, hne⟩ := hall
  have hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, _, _, _, h, _⟩ := id a.he; exact h
  obtain ⟨b, hb, hpo⟩ := hh.held e ⟨_, _, _, _, he⟩ hne
  obtain ⟨t', r', k', y, hy⟩ := hb.thread
  obtain ⟨i, j, r, rfl, hr, hj⟩ := a.he.upTo.own_at hy
  obtain rfl : t' = t := by
    rcases hpo with rfl | hpo
    · rw [he] at hy; cases hy; rfl
    · obtain ⟨u, r1, r2, k1, k2, y1, y2, h1, h2, -⟩ := hpo
      rw [hy] at h1; rw [he] at h2; cases h1; cases h2; rfl
  have hl : Live G D t' i := fun e j k' x he hj _ => hb.2.2 e (Prog.po_own hro he hy (.inl hj))
  have hn := reached a L hl (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨tg, htg⟩ := (L t').tag hn
  obtain ⟨r1, hr1, -, hs⟩ := (L t').tells htg
  obtain rfl := Option.some.inj (hr.symm.trans hr1)
  have hbl : G.blocks b = true := hb.2.1
  have before {k1 j1 : Nat} {y1 : Ev Loc} (hk : k1 < k') (h : (r.own[k1]?).bind (·[j1]?) = some y1) : ∃ a, D a ∧ G.ev a = .own t' (t', i) k1 y1 ∧ G.po a b := by
    obtain ⟨a', ha'⟩ := a.he.own_event ((at_runs a L hr).2 h)
    have := Prog.po_own hro ha' hy (.inr ⟨rfl, hk⟩)
    exact ⟨a', hb.2.2 _ this, ha', this⟩
  have meet {x : Entry} {site arg} {told : Told} (hx : x ∈ trace k (active k) t' (A t')) (hz : ∃ a as z, x.item = .act a as ∧ a.site = some z) (hlab : tg.label? = some x.label) (h : r = meetRec (env k d t') x.mt site arg told ∨ r = (meetRec (env k d t') x.mt site arg told).fail) :
      ∃ x i b c, Stuck runs G D A ts t' x i b c := by
    have h1 : k' = 1 := by
      rcases h with rfl | rfl <;> rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hj <;> subst hj <;> first | rfl | (simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl)
    subst h1
    obtain ⟨a', h1, h2, -⟩ := before (k1 := 0) (j1 := 1) (y1 := .acc ⟨[(env k d t').meet full x.mt], .rmw .weak .rendezvousArrive none (told.own 0)⟩) Nat.one_pos (by rcases h with rfl | rfl <;> rfl)
    replace hj : ((meetRec (env k d t') x.mt site arg told).own[1]?).bind (·[j]?) = some y := by rcases h with rfl | rfl <;> exact hj
    rcases j with _ | j
    · simp only [meetRec, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hj
      subst hj
      rw [Warp.env_meet] at h2 hy
      rw [a.set.peers] at hy
      exact ⟨x, i, b, false, hx, hz, hb, ⟨_, _, hy⟩, ⟨_, htg, hlab⟩, ⟨a', _, h1, h2⟩, fun _ => ⟨_, hy⟩, fun h => by cases h⟩
    · simp [meetRec] at hj
  cases tg with
  | quiet =>
    obtain ⟨-, h | ⟨xs, h, hq⟩⟩ := hs
    · simp [h] at hj
    · rw [h] at hj
      rcases k' with _ | k'
      · have := hq y (List.mem_of_getElem? hj)
        cases y with
        | acc a =>
          obtain ⟨fp, o⟩ := a
          unfold QuietEv at this
          split at this
          · rename_i heq; cases heq; simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
          · rename_i heq; cases heq; simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
          · rename_i heq; cases heq
          · rename_i heq; cases heq
          · exact this.elim
        | _ => simp [Exec.blocks, Exec.acc?, hy] at hbl
      · simp at hj
  | free σ =>
    obtain ⟨x, hx', R, D', rfl, hR, hph, -, xs, ho, hst⟩ := hs
    rw [ho] at hj
    rcases k' with _ | k'
    · obtain ⟨fp, n, rfl, hf⟩ := hst y (List.mem_of_getElem? hj)
      simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
    · simp at hj
  | failed σ =>
    obtain ⟨x, hx, b', as, rfl, hi, hph, hd, -⟩ := hs
    cases hd with
    | off hs hq ho ha =>
      rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hj <;> subst hj <;> simp [Exec.blocks, Exec.acc?, hy] at hbl
    | lone h => exact meet hx ⟨_, _, _, hi, rfl⟩ rfl (.inr rfl)
  | did σ =>
    obtain ⟨x, hx, b', as, rfl, hi, hph, hd⟩ := hs
    cases hd with
    | ld hlen hc =>
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
        obtain ⟨_, _, rfl⟩ := hj
        simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
      · simp at hj
    | st =>
      rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
      subst hj
      simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
    | atom hv =>
      rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
      subst hj
      simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl
    | shfl ho => exact meet hx ⟨_, _, _, hi, rfl⟩ rfl (.inl rfl)
    | elect => exact meet hx ⟨_, _, _, hi, rfl⟩ rfl (.inl rfl)
    | @bar site ins u0 w0 u w =>
      have h1 : (k' = 1 ∨ k' = 3) ∧ j = 0 := by
        rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hj <;> subst hj <;> first | exact ⟨.inl rfl, rfl⟩ | exact ⟨.inr rfl, rfl⟩ | (simp [Exec.blocks, Exec.acc?, hy, Op.blocks] at hbl)
      obtain ⟨h1, rfl⟩ := h1
      obtain ⟨a', g1, g2, -⟩ := before (k1 := 0) (j1 := 1) (by omega) rfl
      rw [Warp.env_meet] at g2
      rcases h1 with rfl | rfl
      · simp only [barRec, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hj
        subst hj
        rw [Warp.env_meet, a.set.peers] at hy
        exact ⟨x, i, b, false, hx, ⟨_, _, _, hi, rfl⟩, hb, ⟨_, _, hy⟩, ⟨_, htg, rfl⟩, ⟨a', _, g1, g2⟩, fun _ => ⟨_, hy⟩, fun h => by cases h⟩
      · obtain ⟨a2, g3, g4, g5⟩ := before (k1 := 2) (j1 := 0) (by omega) rfl
        simp only [barRec, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hj
        subst hj
        rw [Warp.env_bar] at hy g4
        rw [weight_one a.set, cta_size a.set] at g4
        have hrv : G.rv a2 = u := by simp [Exec.rv, g4, Exec.acc?, Op.rv?]
        exact ⟨x, i, b, true, hx, ⟨_, _, _, hi, rfl⟩, hb, ⟨_, _, hy⟩, ⟨_, htg, rfl⟩, ⟨a', _, g1, g2⟩, (fun h => by cases h),
          fun _ => ⟨by rw [hi]; rfl, a2, g3, ⟨_, _, _, g4⟩, ⟨_, _, _, by rw [hrv]; exact hy⟩, g5, by rw [hph]; simp [round, g4]⟩⟩

/-- What comes before an entry where a thread waits, or all where it does not, has its record, and all of that is done. -/
theorem rec_at {t : Thread k} {y : Entry} (hy : y ∈ trace k (active k) t (A t)) {b as} (hi : y.item = .act b as) (hF : AllDone G D t → F' t = [] ∧ ∀ σ, .failed σ ∉ ts t)
    (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ y.label < x.label) : ∃ (j : Nat) (r : Rec), (ts t)[j]? = some (.did y.label) ∧ (runs t)[j]? = some r ∧ Did (env k d t) y.mt b as r ∧ rnd (runs t) j = y.ph ∧
      Live G D t (j + 1) ∧ ∀ e k' z, G.ev e = .own t (t, j) k' z → D e := by
  suffices ∃ j : Nat, (ts t)[j]? = some (.did y.label) ∧ Live G D t (j + 1) ∧ ∀ e k' z, G.ev e = .own t (t, j) k' z → D e by
    obtain ⟨j, h1, h2, h3⟩ := this
    obtain ⟨r, hr, -, y', hy', b', as', hl, hi', hph, hd⟩ := (L t).tells h1
    obtain rfl := trace_up.eq hy' hy hl
    cases hi.symm.trans hi'
    exact ⟨j, r, h1, hr, hd, hph.symm, h2, h3⟩
  rcases h with h | ⟨x, i, b, c, hs, hlt⟩
  · obtain ⟨h1, h2⟩ := hF h
    obtain ⟨j, hj⟩ := (L t).path.all h1 h2 hy hi
    exact ⟨j, hj, fun e _ _ _ he _ _ => h _ _ _ _ he, fun e _ _ he => h _ _ _ _ he⟩
  · have hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, _, _, _, h, _⟩ := id a.he; exact h
    obtain ⟨tg, htg, hl⟩ := hs.tag
    obtain ⟨j, hji, hj⟩ := (L t).path.past trace_up htg hl hy hi hlt
    obtain ⟨_, _, hb⟩ := hs.at_
    exact ⟨j, hj, fun e j' _ _ he hj' _ => hs.waits.2.2 e (Prog.po_own hro he hb (.inl (by omega))), fun e _ _ he => hs.waits.2.2 e (Prog.po_own hro he hb (.inl hji))⟩

section
variable (hF : ∀ t, AllDone G D t → F' t = [] ∧ ∀ σ, .failed σ ∉ ts t) {t u : Thread k} {x y : Entry} {i : Nat} {b : E} {c : Bool}
include hF

omit a hh L hF in
theorem first_in (t : Thread k) (B : Nat → List Nat) : (⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (B 0)⟩ : Entry) ∈ trace k (active k) t B := List.mem_cons_self

/-- A thread that is past its first meeting knows its warp. -/
theorem told_past (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ 0 < x.label) : A t 0 = [t.2.val / 32] := by
  obtain ⟨j, r, h1, -, -, -, h2, -⟩ := rec_at a hh L (first_in t (A t)) rfl (hF t) h
  exact told_warp a L h1 h2 (closed_self _ _ _)

/-- **A thread that is past a meeting has come to it.** -/
theorem has_come (hy : y ∈ trace k (active k) t (A t)) {b as z} (hi : y.item = .act b as) (hz : b.site = some z) (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ y.mt ≤ x.mt) :
    Warp.Early G D t (.meet t.1 (t.2.val / 32) full y.mt) := by
  have past (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ y.label < x.label) : Warp.Early G D t (.meet t.1 (t.2.val / 32) full y.mt) := by
    obtain ⟨j, r, -, hr, hd, -, -, hD⟩ := rec_at a hh L hy hi (hF t) h
    have : ∃ v, (r.own[0]?).bind (·[1]?) = some (.acc ⟨[(env k d t).meet full y.mt], .rmw .weak .rendezvousArrive none v⟩) := by
      cases hd <;> first | (cases hz; done) | exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := this
    obtain ⟨e, he⟩ := a.he.own_event ((at_runs a L hr).2 hv)
    rw [Warp.env_meet] at he
    exact ⟨e, _, 0, _, _, hD _ _ _ he, by omega, he⟩
  rcases h with h | ⟨x, i, e, c, hs, hle⟩
  · exact past (.inl h)
  rcases Nat.lt_trichotomy y.label x.label with hl | hl | hl
  · exact past (.inr ⟨x, i, e, c, hs, hl⟩)
  · obtain rfl := trace_up.eq hy hs.mem hl
    obtain ⟨a', v, h1, h2⟩ := hs.come
    exact ⟨a', _, 0, _, _, h1, by omega, h2⟩
  · obtain ⟨b', as', z', h1, h2⟩ := hs.site
    have := (trace_counts.lt trace_up hs.mem hy hl).2
    rw [h1, Item.meets, Act.site_meets, h2] at this
    simp at this; omega

/-- **A thread that is past a barrier has come to it.** -/
theorem has_barred (hy : y ∈ trace k (active k) t (A t)) (hb : y.item.bars = 1) (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ (y.ph < x.ph ∨ y.ph = x.ph ∧ c = true)) :
    ∃ a', G.Arrives (.bar t.1 0) 0 128 1 t a' ∧ round runs G a' = y.ph ∧ D a' := by
  have past (h : AllDone G D t ∨ ∃ x i b c, Stuck runs G D A ts t x i b c ∧ y.label < x.label) : ∃ a', G.Arrives (.bar t.1 0) 0 128 1 t a' ∧ round runs G a' = y.ph ∧ D a' := by
    obtain ⟨b, as, hi⟩ : ∃ b as, y.item = .act b as := by
      cases hyi : y.item with
      | act b as => exact ⟨_, _, rfl⟩
      | free => rw [hyi] at hb; cases hb
    obtain ⟨j, r, -, hr, hd, hrd, -, hD⟩ := rec_at a hh L hy hi (hF t) h
    have hbar : r.isBar = true := by rw [hd.isBar (congrFun (Warp.env_bar t) 0)]; rw [hi] at hb; simpa [Item.bars] using hb
    obtain ⟨a', _, _, _, h1, -, h2, h3, -⟩ := barrier_at a.set a.run a.he hr hbar
    exact ⟨a', h1, h2.trans hrd, hD _ _ _ h3⟩
  rcases h with h | ⟨x, i, e, c, hs, hle⟩
  · exact past (.inl h)
  rcases Nat.lt_trichotomy y.label x.label with hl | hl | hl
  · exact past (.inr ⟨x, i, e, c, hs, hl⟩)
  · obtain rfl := trace_up.eq hy hs.mem hl
    obtain ⟨-, a', h1, h2, -, -, h3⟩ := hs.bar (hle.elim (fun h => (Nat.lt_irrefl _ h).elim) (·.2))
    exact ⟨a', h2, h3, h1⟩
  · have := (trace_counts.lt trace_up hs.mem hy hl).1
    rcases hle with h | ⟨h, rfl⟩
    · omega
    · have := (hs.bar rfl).1; omega

theorem label_pos (hx : x ∈ trace k (active k) t (A t)) (h : 0 < x.mt ∨ x.item.bars = 1) : 0 < x.label := by
  by_contra h0
  obtain rfl := trace_up.eq hx (first_in t (A t)) (by simp only; omega)
  simp [Item.bars, Act.bars] at h

omit a hh L hF in
theorem sites_before {P : List (Nat × Bool)} {p q : Nat} {z : Nat × Bool} (hz : P[p]? = some z) (h : p < q) : barsIn (P.take p) + (if z.2 then 1 else 0) ≤ barsIn (P.take q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨hp, hz⟩ := List.getElem?_eq_some_iff.1 hz
  rw [Nat.add_right_comm, List.take_add, List.take_succ_eq_append_getElem hp, barsIn_append, barsIn_append, hz]
  have : barsIn [z] = if z.2 then 1 else 0 := by unfold barsIn; cases h : z.2 <;> simp [h]
  omega

/-- **No thread waits for ever.** -/
theorem none_stuck (hr : (k.prog d).Runs runs) : ∀ p : Nat, (∀ m (t : Thread k) (x : Entry) i b, x.ph = p → x.mt = m → ¬Stuck runs G D A ts t x i b false) ∧ ∀ (t : Thread k) (x : Entry) i b, x.ph = p → ¬Stuck runs G D A ts t x i b true := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ihp =>
  have W : ∀ m (t : Thread k) (x : Entry) i b, x.ph = p → x.mt = m → ¬Stuck runs G D A ts t x i b false := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    rintro t x i b hp hm hs
    obtain ⟨v, hv⟩ := hs.warp rfl
    refine hh.no_answer hs.waits fun H hH haH => Warp.answer (.unpaired a.set.dec.paired) hr a.he hh hH haH hv (fun u hu hw _ => ?_) (.inl (a.set.peers t).symm)
    obtain ⟨bx, asx, zx, hxi, hxz⟩ := hs.site
    -- the same meeting in the other lane's trace
    have same : AllDone G D u ∨ (∃ x' i' b' c', Stuck runs G D A ts u x' i' b' c' ∧ x.mt ≤ x'.mt) := by
      rcases stuck_or_done a hh L u with h | ⟨x', i', b', c', hs'⟩
      · exact .inl h
      refine .inr ⟨x', i', b', c', hs', ?_⟩
      by_contra hlt
      rw [Nat.not_le] at hlt
      have hle : x'.ph + x'.item.bars ≤ x.ph := by
        have ht : A t 0 = [t.2.val / 32] := told_past a hh L hF (.inr ⟨_, _, _, _, hs, label_pos a hh L hF hs.mem (.inl (by omega))⟩)
        have e1 := trace_counts.ph_eq x hs.mem
        obtain ⟨b1, as1, z1, h1, h2⟩ := hs'.site
        rcases Nat.eq_zero_or_pos x'.mt with h0 | h0
        · obtain ⟨-, rfl, -⟩ := trace_first hs'.mem h0 h1 (by simp [h2])
          have := trace_counts.ph_eq x' hs'.mem
          rw [h0] at this
          rw [this, h1]; simp [barsIn, Item.bars, Act.bars]
        · have hu' : A u 0 = [u.2.val / 32] := told_past a hh L hF (.inr ⟨_, _, _, _, hs', label_pos a hh L hF hs'.mem (.inl h0)⟩)
          have e2 := trace_counts.ph_eq x' hs'.mem
          obtain ⟨q, hq, hsq⟩ := trace_counts.site hs'.mem (s := z1) (by rw [h1]; exact h2)
          rw [Nat.zero_add] at hq; subst hq
          have hP : sitesOf (trace k (active k) u (A u)) = sitesOf (trace k (active k) t (A t)) := by rw [trace_sites, trace_sites, ht, hu', hu, hw]
          rw [hP] at hsq e2
          have := sites_before hsq hlt
          have hb : x'.item.bars = if z1.2 then 1 else 0 := by rw [h1, Item.bars, Act.site_bars, h2]; rfl
          rw [hb, e2, e1]; simpa using this
      cases c' with
      | false =>
        rcases (show x'.ph ≤ p by omega).lt_or_eq with h | h
        · exact (ihp _ h).1 _ u x' i' b' rfl rfl hs'
        · exact ihm _ (by omega) u x' i' b' h rfl hs'
      | true => exact (ihp x'.ph (by have := (hs'.bar rfl).1; omega)).2 u x' i' b' rfl hs'
    obtain ⟨y, hy, by_, asy, zy, hyi, hyz, hym⟩ : ∃ y ∈ trace k (active k) u (A u), ∃ b as z, y.item = .act b as ∧ b.site = some z ∧ y.mt = x.mt := by
      have fin {y : Entry} (hy : y ∈ trace k (active k) u (A u)) (h : y.item.meets = 1) (hm : y.mt = x.mt) : ∃ y ∈ trace k (active k) u (A u), ∃ b as z, y.item = .act b as ∧ b.site = some z ∧ y.mt = x.mt := by
        cases hyi : y.item with
        | free => rw [hyi] at h; cases h
        | act b as =>
          rw [hyi, Item.meets, Act.site_meets] at h
          cases hz : b.site with
          | none => rw [hz] at h; cases h
          | some z => exact ⟨y, hy, b, as, z, hyi, hz, hm⟩
      have total {F : List Entry} : after F Item.meets = (sitesOf F).length := (sites_length F).symm
      rcases same with h | ⟨x', i', b', c', hs', hle⟩
      · have hu' := told_past a hh L hF (.inl h)
        rcases Nat.eq_zero_or_pos x.mt with h0 | h0
        · exact fin (first_in u (A u)) rfl h0.symm
        have ht := told_past a hh L hF (.inr ⟨_, _, _, _, hs, label_pos a hh L hF hs.mem (.inl h0)⟩)
        have hx := (trace_counts.top hs.mem).2
        rw [hxi, Item.meets, Act.site_meets, hxz] at hx
        obtain ⟨y, hy, h1, h2⟩ := trace_counts.meet (F := trace k (active k) u (A u)) trace_up (q := x.mt) (Nat.zero_le _) (by
          rw [total, trace_sites, hu', hu, hw, ← ht, ← trace_sites, ← total]; simp at hx ⊢; omega)
        exact fin hy h1 h2
      · obtain ⟨b1, as1, z1, h1, h2⟩ := hs'.site
        rcases hle.lt_or_eq with hlt | heq
        · have hx := (trace_counts.top hs'.mem).2
          obtain ⟨y, hy, h1, h2⟩ := trace_counts.meet (F := trace k (active k) u (A u)) trace_up (q := x.mt) (Nat.zero_le _) (by omega)
          exact fin hy h1 h2
        · exact ⟨x', hs'.mem, b1, as1, z1, h1, h2, heq.symm⟩
    have := has_come a hh L hF hy hyi hyz (by rw [hym]; exact same)
    rwa [hu, hw, hym] at this
  refine ⟨W, ?_⟩
  rintro t x i b hp hs
  obtain ⟨hxb, a0, -, h1, h2, h3, h4⟩ := hs.bar rfl
  refine hh.no_answer hs.waits fun H hH haH => ?_
  obtain ⟨w, hi⟩ := a.he.initial (.bar t.1 0)
  refine Exec.BarWord.answer hh (fun _ _ _ => a.he.upTo.po_trans) hH haH (bar_word a.set a.run a.he t.1) ⟨_, _, hi⟩ (by simp [Exec.In, Exec.fp, hi]) hs.waits h1 h2 h3 fun u hu => ?_
  have hct : u.1 = t.1 := by obtain ⟨_, _, _, _, _, hcta, -⟩ := id a.he; rw [hcta] at hu; exact Fin.ext hu
  have same : AllDone G D u ∨ (∃ x' i' b' c', Stuck runs G D A ts u x' i' b' c' ∧ (x.ph < x'.ph ∨ x.ph = x'.ph ∧ c' = true)) := by
    rcases stuck_or_done a hh L u with h | ⟨x', i', b', c', hs'⟩
    · exact .inl h
    refine .inr ⟨x', i', b', c', hs', ?_⟩
    by_contra hn
    cases c' with
    | false =>
      rcases (show x'.ph ≤ p by omega).lt_or_eq with h | h
      · exact (ihp _ h).1 _ u x' i' b' rfl rfl hs'
      · exact W _ u x' i' b' h rfl hs'
    | true =>
      have : x'.ph < p := by
        rcases Nat.lt_trichotomy x'.ph p with h | h | h
        · exact h
        · exact (hn (.inr ⟨by omega, rfl⟩)).elim
        · exact (hn (.inl (by omega))).elim
      exact (ihp _ this).2 u x' i' b' rfl hs'
  obtain ⟨y, hy, hyb, hyp⟩ : ∃ y ∈ trace k (active k) u (A u), y.item.bars = 1 ∧ y.ph = x.ph := by
    rcases same with h | ⟨x', i', b', c', hs', hle⟩
    · have hu' := told_past a hh L hF (.inl h)
      have hx := (trace_counts.top hs.mem).1
      have total {F : List Entry} : after F Item.bars = barsIn (sitesOf F) := (sites_bars F).symm
      refine trace_counts.bar (F := trace k (active k) u (A u)) trace_up (q := x.ph) (Nat.zero_le _) ?_
      rw [total, trace_sites, hct, plan_bars k t.1 _ ((A t 0).headD 0), ← trace_sites, ← total]; omega
    · rcases hle with h | ⟨h, rfl⟩
      · have hx := (trace_counts.top hs'.mem).1
        exact trace_counts.bar (F := trace k (active k) u (A u)) trace_up (q := x.ph) (Nat.zero_le _) (by omega)
      · exact ⟨x', hs'.mem, (hs'.bar rfl).1, h.symm⟩
  obtain ⟨a', g1, g2, g3⟩ := has_barred a hh L hF hy hyb (by rw [hyp]; exact same)
  exact ⟨a', by rw [← hct]; exact g1, by rw [g2, hyp, h4], g3⟩
end
end

/-- **The kernel does not hang.** -/
theorem no_hang (h : Setup k d) : ¬(k.prog d).Hangs := by
  rintro ⟨runs, hsched, E, G, D, _, he, hh, hfail, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  have pass t (i : Nat) r (hi : (runs t)[i]? = some r) (hl : Live G D t (i + 1)) : r.fails = false := by
    by_contra hf
    obtain ⟨st, hs, hm⟩ := StepOut.fails_iff.1 (Bool.not_eq_false _ ▸ hf)
    obtain ⟨k', hk⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, hev⟩ := he.own_event (show ownAt runs t i k' j = some .fail by simp [ownAt, hi, hk, hj])
    exact hfail e _ _ _ (hl.isDone he hh hev (.inl (Nat.lt_succ_self i))) hev
  have a : Ctx k d runs runs G D := ⟨h, hr.1, fun _ => List.prefix_refl _, hr.later, hr.2.1, he, .inr hh, fun t i r hi _ => pass t i r hi⟩
  choose z hz hzend using hend
  choose A ts F' n s L hs using fun t => a.lane t (hz t)
  have hF : ∀ t, AllDone G D t → F' t = [] ∧ ∀ σ, .failed σ ∉ ts t := by
    intro t hall
    have hn : n t = (runs t).length := by
      by_contra hn
      exact (L t).most (by have := (L t).le; omega) fun e _ _ _ he _ _ => hall _ _ _ _ he
    have hdone : ∀ e, G.thOf e = some t → D e := hh.done_if_no_wait fun b hb hbt => by
      obtain ⟨t', r', k', y, hy⟩ := hb.thread
      have : t' = t := by simpa [Exec.thOf, hy] using hbt
      subst this
      exact hb.1 (hall _ _ _ _ hy)
    have hx := (hzend t hdone).resolve_right fun ⟨e, u, q, r, _, hc, _⟩ => he.noCancel (noCancel h) hr.1 e u q r hc
    rcases (L t).stop with ⟨h1, ⟨r, y, h2⟩ | h2⟩ | ⟨σ, ts', h2⟩
    · exact (hx r y (hs t hn ▸ h2)).elim
    · exact ⟨h2.2, h1⟩
    · obtain ⟨r, hr, -, _, -, _, _, -, -, -, hd, -⟩ := (L t).tells (i := ts'.length) (tg := .failed σ) (by rw [h2, List.getElem?_append_right le_rfl]; simp)
      cases hd.fails.symm.trans (pass t _ r hr fun e _ _ _ he _ _ => hall _ _ _ _ he)
  have none : ∀ t, AllDone G D t := fun t => by
    rcases stuck_or_done a hh L t with h | ⟨x, i, b, c, hs⟩
    · exact h
    · cases c with
      | false => exact ((none_stuck a hh L hF hr x.ph).1 _ t x i b rfl rfl hs).elim
      | true => exact ((none_stuck a hh L hF hr x.ph).2 t x i b rfl hs).elim
  obtain ⟨e, ⟨t, r, k', y, hev⟩, hne⟩ := hh.2.2.2.1
  exact hne (none t _ _ _ _ hev)
#print axioms no_hang
end Lachesis.Llama4RoutingNext
