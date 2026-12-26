import Kernels.MegaMoeEightGpus.Ranks.Ranks

/-!
# What ranks write into one another's memory for one call

Beside the words to which all ranks add there are words that one rank stores in another's memory once a call: how many rows it sends to an expert, and which they are. The owner reads such a word until it is no longer 0, and clears it before it leaves the call; several of its threads may store the same 0. No release goes with it, so it carries a number and no more. `Letters.Good.read`: what the owner reads in a call is 0 or the number written for that call; `Letters.Good.apart`: every two uses of the word, one of which writes, are in causality order. -/

namespace Lachesis.Exec

open Classical Finset

variable {I : Ids} {E Q P S : Type} {G : Exec I E} {R : ℕ}

/-- `a` stores `n` in the word `l`, relaxed, for all. -/
def Puts (G : Exec I E) (l : List I.Loc) (n : ℕ) (a : E) : Prop := ∃ t r k fp, G.ev a = .own t r k (.acc ⟨fp, .write (.strong .relaxed .sys) n⟩) ∧ G.fp a = l

/-- **The words**: `κ` is written by rank `from_ κ` for rank `to_ κ`, in the calls `used κ` says. -/
structure Letters (E : Type) (I : Ids) (R : ℕ) (S : Type) where
  fp : S → List I.Loc
  from_ : S → Fin R
  to_ : S → Fin R
  used : S → ℕ → Prop
  put : S → ℕ → E → Prop
  read : S → ℕ → E → Prop
  clear : S → ℕ → E → Prop

/-- **What each launch shows of them alone**, beside `Ranks.Alone`. -/
structure Letters.Good (V : Letters E I R S) (T : Ranks G R Q P) : Prop where
  ne : ∀ κ, V.fp κ ≠ []
  bytes : ∀ κ, ∀ l ∈ V.fp κ, (G.space l).bits = 8
  puts : ∀ {κ j a}, V.put κ j a → (∃ n, Puts G (V.fp κ) n a ∧ n < 2 ^ (8 * (V.fp κ).length)) ∧ V.used κ j ∧ ∀ a', V.put κ j a' → a' = a
  reads : ∀ {κ j r}, V.read κ j r → Looks G .sys (V.fp κ) r ∧ V.used κ j
  clears : ∀ {κ j z}, V.clear κ j z → Clears G (V.fp κ) 0 z ∧ V.used κ j
  writes : ∀ {κ w l}, l ∈ V.fp κ → G.Writes w → G.In w l → G.IsInit w ∧ G.wv w = .num 0 ∨ (∃ j, V.put κ j w) ∨ ∃ j, V.clear κ j w
  address : ∀ {κ j j' a r}, V.put κ j a → V.read κ j' r → G.SameThread a r → G.address a = G.address r
  /-- They keep to the calls. -/
  acts : ∀ {κ j x}, (V.put κ j x → T.act j (V.from_ κ) x) ∧ (V.read κ j x ∨ V.clear κ j x → T.act j (V.to_ κ) x)
  /-- The owner leaves a call once it has cleared the words used in it. -/
  cleared : ∀ {κ j d a}, V.used κ j → T.leave j (V.to_ κ) d a → (∃ z, V.clear κ j z) ∧ ∀ z, V.clear κ j z → G.Ahead z a
  /-- It clears a word once somebody has read it, and nobody of its launch looks at it again. -/
  seen : ∀ {κ j z}, V.clear κ j z → (∃ r, V.read κ j r ∧ G.rv r ≠ .num 0) ∧ ∀ r, V.read κ j r → G.ComesTo r z

namespace Letters.Good

variable {V : Letters E I R S} {T : Ranks G R Q P} (L : V.Good T) (K : T.board.Kept) {fin : Set.Finite {e | ¬G.IsInit e}} (A : T.Alone) (h : G.Admitted)
  (g : (T.board.tally fin).Good T.board.full)
include L

/-- `x` uses `κ` in call `j`. -/
def _root_.Lachesis.Exec.Letters.Uses (V : Letters E I R S) (κ : S) (j : ℕ) (x : E) : Prop := V.put κ j x ∨ V.read κ j x ∨ V.clear κ j x

theorem generic {κ : S} {j : ℕ} {x : E} (hx : V.Uses κ j x) : G.proxy x = .generic ∧ G.fp x = V.fp κ ∧ ¬G.IsInit x := by
  rcases hx with hx | hx | hx
  · obtain ⟨⟨_, ⟨_, _, _, _, hv, hf⟩, -⟩, -⟩ := L.puts hx; exact ⟨proxy_own hv, hf, not_init_own hv⟩
  · obtain ⟨⟨_, _, _, _, _, _, _, hv, hf⟩, -⟩ := L.reads hx; exact ⟨proxy_own hv, hf, not_init_own hv⟩
  · obtain ⟨⟨_, _, _, _, hv, hf⟩, -⟩ := L.clears hx; exact ⟨proxy_own hv, hf, not_init_own hv⟩

theorem used {κ : S} {j : ℕ} {x : E} (hx : V.Uses κ j x) : V.used κ j := by
  rcases hx with hx | hx | hx
  exacts [(L.puts hx).2.1, (L.reads hx).2, (L.clears hx).2]

theorem strong {κ : S} {j j' : ℕ} {a r : E} (ha : V.put κ j a) (hr : V.read κ j' r) : G.MorallyStrong a r := by
  obtain ⟨⟨_, ⟨_, _, _, _, ea, fa⟩, -⟩, -⟩ := L.puts ha
  obtain ⟨⟨_, _, _, _, _, _, _, er, fr⟩, -⟩ := L.reads hr
  have sa : G.scope? a = some .sys := by simp [scope?, ea, acc?, Op.scope?]
  have sr : G.scope? r = some .sys := by simp [scope?, er, acc?, Op.scope?]
  refine ⟨.inr ⟨by simp [ScopeIncludes, sa], by simp [ScopeIncludes, sr]⟩, by rw [proxy_own ea, proxy_own er], fun _ _ => ⟨fun l => by simp only [In, fa, fr], ?_⟩⟩
  by_cases hs : G.thOf a = G.thOf r
  · simp only [thOf, ea, er, Option.some.injEq] at hs
    subst hs; exact .inl (L.address ha hr ⟨_, _, _, _, _, _, _, ea, er⟩)
  · exact .inr ⟨hs, sa, sr⟩

include K A h g

/-- **What a call did to a word is over before a later call uses it**: the call's clearing lies between. -/
theorem past {κ : S} {e j : ℕ} {y : E} (hu : V.used κ e) (hy : V.Uses κ j y) (hlt : e < j) :
    (∃ z, V.clear κ e z) ∧ ∀ z, V.clear κ e z → G.ComesTo z y := by
  have of_ : ∃ r, T.act j r y := by
    exact hy.elim (fun hy => ⟨_, L.acts.1 hy⟩) fun hy => ⟨_, L.acts.2 hy⟩
  obtain ⟨r, hr⟩ := of_
  obtain ⟨a, ha, hc⟩ := Ranks.past K A hr hlt (fun ω e r hw _ => g.told h fin hw) (V.to_ κ)
  exact (L.cleared hu ha).imp_right fun h z hz => (h z hz).crosses hc

/-- **What the owner reads in a call** is what the word held before, 0, or what was written for this call. -/
theorem read {κ : S} {j : ℕ} {r : E} (hr : V.read κ j r) :
    G.rv r = .num 0 ∨ ∃ a, V.put κ j a ∧ G.Obs a r ∧ G.rv r = G.wv a := by
  induction j using Nat.strong_induction_on generalizing r with
  | _ j ih =>
  have pr := (L.generic (.inr (.inl hr))).1
  obtain ⟨⟨_, _, _, _, _, u, _, er, hf⟩, hu⟩ := L.reads hr
  have hrd : G.Reads r := by simp [Reads, acc?, er, Op.reads]
  have hnw : ¬G.Writes r := by simp [Writes, acc?, er, Op.writes]
  have writes {κ e x} (hx : V.put κ e x ∨ V.clear κ e x) : G.Writes x := by
    rcases hx with hx | hx
    · obtain ⟨⟨_, ⟨_, _, _, _, hv, -⟩, -⟩, -⟩ := L.puts hx; simp [Writes, acc?, hv, Op.writes]
    · obtain ⟨⟨_, _, _, _, hv, -⟩, -⟩ := L.clears hx; simp [Writes, acc?, hv, Op.writes]
  have at_ {e x l} (hx : V.Uses κ e x) (hl : l ∈ V.fp κ) : G.In x l := show l ∈ G.fp x by rwa [(L.generic hx).2.1]
  -- the owner reads nothing of a later call, whose uses come after its own clearing
  have later {e x l} (hx : V.Uses κ e x) (hlt : j < e) (hrf : G.rf x l r) : False := by
    obtain ⟨⟨z, hz⟩, hzx⟩ := past L K A h g hu hx hlt
    exact h.not_cause_rf hrf ((((L.seen hz).2 r hr).trans (hzx z hz)).1.cause h pr (L.generic hx).1)
  -- nor what an earlier call wrote, which that call cleared
  have source {w l} (hrf : G.rf w l r) : G.wv w = .num 0 ∧ (G.IsInit w ∨ ∃ e < j, V.clear κ e w) ∨ V.put κ j w := by
    obtain ⟨hww, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
    have hl : l ∈ V.fp κ := by simpa only [In, hf] using hrl
    rcases L.writes hl hww hwl with ⟨hi, hv⟩ | ⟨e, hx⟩ | ⟨e, hx⟩
    · exact .inl ⟨hv, .inl hi⟩
    · rcases lt_trichotomy e j with hlt | rfl | hlt
      · obtain ⟨⟨z, hz⟩, hzr⟩ := past L K A h g (L.puts hx).2.1 (.inr (.inl hr)) hlt
        replace hzr := hzr z hz
        obtain ⟨⟨r0, hr0, hv0⟩, h0z⟩ := L.seen hz
        replace h0z := h0z r0 hr0
        obtain ⟨a, ha, ho, -⟩ := (ih e hlt hr0).resolve_left hv0
        obtain rfl := (L.puts hx).2.2 a ha
        have hc : G.Cause a z := ho.cause h h0z.1 (L.generic (.inr (.inl hr0))).1 (L.generic (.inr (.inr hz))).1
        have hzw := writes (.inr hz)
        have hne : a ≠ z := fun q => by
          subst q
          obtain ⟨⟨_, ⟨_, _, _, _, e1, -⟩, -⟩, -⟩ := L.puts hx
          obtain ⟨⟨_, _, _, _, e2, -⟩, -⟩ := L.clears hz
          rw [e1] at e2; cases (Event.own.inj e2).2.2.2
        exact (h.no_read_overwritten hrf hzw (at_ (.inr (.inr hz)) hl) hne.symm (fun q => hnw (q ▸ hzw))
          (hzr.1.cause h (L.generic (.inr (.inr hz))).1 pr) (h.co_of_cause hww hzw ⟨l, hwl, at_ (.inr (.inr hz)) hl⟩ hne hc)).elim
      · exact .inr hx
      · exact (later (.inl hx) hlt hrf).elim
    · rcases lt_trichotomy e j with hlt | rfl | hlt
      · obtain ⟨⟨_, _, _, _, hv, -⟩, -⟩ := L.clears hx
        exact .inl ⟨by simp [wv, acc?, hv], .inr ⟨e, hlt, hx⟩⟩
      · exact (h.not_cause_rf hrf (((L.seen hx).2 r hr).1.cause h pr (L.generic (.inr (.inr hx))).1)).elim
      · exact (later (.inr (.inr hx)) hlt hrf).elim
  have bytes : ∀ l ∈ G.fp r, (G.space l).bits = 8 := by rw [hf]; exact L.bytes κ
  by_cases hA : ∃ a l, G.rf a l r ∧ V.put κ j a
  · obtain ⟨a, l0, ha0, ha⟩ := hA
    obtain ⟨⟨n, ⟨_, _, _, _, ea, hfa⟩, hlt⟩, -, hone⟩ := L.puts ha
    have ms := L.strong ha hr
    have all : ∀ l, G.In r l → G.rf a l r := fun l hl => by
      obtain ⟨c, hc⟩ := h.wf.rf_total r l hrd hl
      obtain ⟨hcw, -, hcl, -⟩ := h.wf.rf_wf c l r hc
      have hal : G.In a l := at_ (.inl ha) (by simpa only [In, hf] using hl)
      rcases source hc with ⟨-, hold⟩ | hc'
      · refine (h.atomic hc (.inl ms.symm) (.inr ⟨l0, ha0⟩) ?_).elim
        rcases hold with hi | ⟨e, hlt, hz⟩
        · exact h.wf.co_init c a hi (writes (.inl ha)) ⟨l, hcl, hal⟩ fun q => (L.generic (.inl ha)).2.2 (q ▸ hi)
        · have hza := (past L K A h g (L.clears hz).2 (.inl ha) hlt).2 c hz
          refine h.co_of_cause hcw (writes (.inl ha)) ⟨l, hcl, hal⟩ (fun q => ?_) (hza.1.cause h (L.generic (.inr (.inr hz))).1 (L.generic (.inl ha)).1)
          subst q
          obtain ⟨⟨_, _, _, _, e2, -⟩, -⟩ := L.clears hz
          rw [ea] at e2; cases (Event.own.inj e2).2.2.2
      · exact hone c hc' ▸ hc
    refine .inr ⟨a, ha, .inl (.single ⟨⟨⟨l0, ha0⟩, all⟩, ms⟩), ?_⟩
    have hv : G.wv a = .num n := by simp [wv, acc?, ea]
    rw [h.rv_eq hrd all (hfa.trans hf.symm) (.inr ⟨_, 8, hv, bytes, by rwa [hf]⟩)]
  · left
    have zero {w l} (hrf : G.rf w l r) : G.wv w = .num 0 := ((source hrf).resolve_right fun q => hA ⟨w, l, hrf, q⟩).1
    rcases h.wf.rv_wf r hrd with ⟨ho, w, l, hrf, hv⟩ | ⟨⟨n, hn, hlt⟩, parts⟩
    · rw [hv, zero hrf] at ho; cases ho
    rw [hn]; congr 1
    rw [width_sum bytes] at hlt
    refine num_eq_of_parts (k := 8) hlt (Nat.two_pow_pos _) fun i hi => ?_
    have hl : (G.fp r)[i]? = some (G.fp r)[i] := List.getElem?_eq_getElem hi
    have hm := List.getElem_mem hi
    obtain ⟨w, hrf⟩ := h.wf.rf_total r _ hrd hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (h.wf.rf_wf w _ r hrf).2.2.1
    have := (parts w _ hrf).2 i k 0 hl hk (by rw [zero hrf, bytes _ hm]; simp [Val.part, bits])
    rw [bytes _ hm, hn, Val.part, Option.some.injEq] at this
    rw [this]; simp [bits]

/-- A use of a word comes before the clearing that ends its call, and what that comes before. -/
theorem before {κ : S} {j : ℕ} {x y z : E} (hx : V.Uses κ j x) (hz : V.clear κ j z) (hzy : z = y ∧ ¬V.clear κ j x ∨ ∀ z, V.clear κ j z → G.ComesTo z y)
    (py : G.proxy y = .generic) : G.Cause x y := by
  obtain ⟨⟨r, hr, hv⟩, hall⟩ := L.seen hz
  have go {r} (hr : V.read κ j r) : G.Reaches r y := hzy.elim (·.1 ▸ (hall r hr).1) fun hc => ((hall r hr).trans (hc z hz)).1
  rcases hx with hx | hx | hx
  · obtain ⟨a, ha, ho, -⟩ := (read L K A h g hr).resolve_left hv
    obtain rfl := (L.puts hx).2.2 a ha
    exact ho.cause h (go hr) (L.generic (.inr (.inl hr))).1 py
  · exact (go hx).cause h (L.generic (.inr (.inl hx))).1 py
  · exact (hzy.resolve_left fun q => q.2 hx) x hx |>.1.cause h (L.generic (.inr (.inr hx))).1 py

/-- **Every two uses of a word, one of which writes, are in causality order**, or are the letter and a read of it, or both clear it. -/
theorem apart {κ : S} {j j' : ℕ} {x y : E} (hx : V.Uses κ j x) (hy : V.Uses κ j' y) (hw : G.Writes x ∨ G.Writes y) (hne : x ≠ y) :
    G.Cause x y ∨ G.Cause y x ∨ G.AtomicWith x y ∨ G.SameWrite x y := by
  have later {j j' x y} (hx : V.Uses κ j x) (hy : V.Uses κ j' y) (hlt : j < j') : G.Cause x y := by
    obtain ⟨⟨z, hz⟩, hzy⟩ := past L K A h g (L.used hx) hy hlt
    exact before L K A h g hx hz (.inr hzy) (L.generic hy).1
  have reads {j x} (hx : V.read κ j x) : ¬G.Writes x := by obtain ⟨⟨_, _, _, _, _, _, _, hv, -⟩, -⟩ := L.reads hx; simp [Writes, acc?, hv, Op.writes]
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact .inl (later hx hy hlt)
  · by_cases hzy : V.clear κ j y <;> by_cases hzx : V.clear κ j x
    · obtain ⟨⟨_, _, _, _, e1, f1⟩, -⟩ := L.clears hzx
      obtain ⟨⟨_, _, _, _, e2, f2⟩, -⟩ := L.clears hzy
      exact .inr (.inr (.inr ⟨by simp [WriteOnly, Writes, Reads, acc?, e1, Op.writes, Op.reads], by simp [WriteOnly, Writes, Reads, acc?, e2, Op.writes, Op.reads],
        f1.trans f2.symm, by simp [wv, acc?, e1, e2], by simp [wv, acc?, e1]⟩))
    · exact .inl (before L K A h g hx hzy (.inl ⟨rfl, hzx⟩) (L.generic hy).1)
    · exact .inr (.inl (before L K A h g hy hzx (.inl ⟨rfl, hzy⟩) (L.generic hx).1))
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · exact (hne ((L.puts hy).2.2 x hx)).elim
    · exact .inr (.inr (.inl (.inl (L.strong hx hy))))
    · exact (hzy hy).elim
    · exact .inr (.inr (.inl (.inl (L.strong hy hx).symm)))
    · exact (hw.elim (reads hx) (reads hy)).elim
    · exact (hzy hy).elim
    all_goals exact (hzx hx).elim
  · exact .inr (.inl (later hy hx hlt))

/-- **While the owner is in the call and has not cleared the word, its last writes hold the letter**, once that is there: whoever waits for it is answered. -/
theorem settled {κ : S} {j : ℕ} {a : E} (ha : V.put κ j a) (here : ∀ r b, ¬T.leave j (V.to_ κ) r b) (clean : ∀ z, ¬V.clear κ j z) {v : Val}
    (hv : G.Returns (fun w l => l ∈ V.fp κ ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') (V.fp κ) v) : v = G.wv a := by
  obtain ⟨⟨n, ⟨_, _, _, _, ea, hfa⟩, hlt⟩, -, hone⟩ := L.puts ha
  have hva : G.wv a = .num n := by simp [wv, acc?, ea]
  have haw : G.Writes a := by simp [Writes, acc?, ea, Op.writes]
  have at_ {l} (hl : l ∈ V.fp κ) : G.In a l := show l ∈ G.fp a by rwa [hfa]
  have old {w l} (hl : l ∈ V.fp κ) (hw : G.Writes w) (hwl : G.In w l) (hne : w ≠ a) : G.co w a := by
    have ov : G.Overlap w a := ⟨l, hwl, at_ hl⟩
    have go {i} (hu : V.Uses κ i w) (hi : i ≠ j) : G.co w a := by
      rcases Nat.lt_or_gt_of_ne hi with hi | hi
      · obtain ⟨⟨z, hz⟩, hzy⟩ := past L K A h g (L.used hu) (.inl ha) hi
        exact h.co_of_cause hw haw ov hne (before L K A h g hu hz (.inr hzy) (L.generic (.inl ha)).1)
      · obtain ⟨r, hr⟩ : ∃ r, T.act i r w := hu.elim (fun q => ⟨_, L.acts.1 q⟩) fun q => ⟨_, L.acts.2 q⟩
        obtain ⟨b, hb, -⟩ := Ranks.past K A hr hi (fun ω e r hw _ => g.told h fin hw) (V.to_ κ)
        exact (here _ _ hb).elim
    rcases L.writes hl hw hwl with ⟨hi, -⟩ | ⟨i, hx⟩ | ⟨i, hx⟩
    · exact h.wf.co_init w a hi haw ov hne
    · exact go (.inl hx) fun q => hne (hone w (q ▸ hx))
    · exact go (.inr (.inr hx)) fun q => clean w (q ▸ hx)
  have src {l} (hl : l ∈ V.fp κ) : l ∈ V.fp κ ∧ G.Writes a ∧ G.In a l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co a w' :=
    ⟨hl, haw, at_ hl, fun w' hw' hl' q => by
      by_cases hwa : w' = a
      · exact h.wf.co_irrefl a (hwa ▸ q)
      · exact h.co_cycle q (old hl hw' hl' hwa)⟩
  rcases hv with ⟨ho, w, l, ⟨hl, hw, hwl, hmax⟩, rfl⟩ | ⟨⟨m, rfl, hm⟩, parts⟩
  · by_cases hwa : w = a
    · rw [hwa]
    · exact (hmax a haw (at_ hl) (old hl hw hwl hwa)).elim
  · rw [hva]; congr 1
    rw [width_sum (L.bytes κ)] at hm
    refine num_eq_of_parts (k := 8) hm hlt fun i hi => ?_
    have hl : (V.fp κ)[i]? = some (V.fp κ)[i] := List.getElem?_eq_getElem hi
    have hb := L.bytes κ _ (List.getElem_mem hi)
    have := (parts a _ (src (List.getElem_mem hi))).2 i i _ hl (by rw [hfa]; exact hl) (by rw [hva, hb, Val.part])
    rw [hb, Val.part, Option.some.injEq] at this
    exact this

end Letters.Good

end Lachesis.Exec
