import Kernels.MegaMoeEightGpus.BetweenData

/-!
# All of memory is safe in a run of all launches

By places. What only one launch names is that launch's to show (`own_safe`). At a byte of global memory all uses are of data and leave numbers (`BetweenData`), so what is left is that no two race (`no_race_at`): two uses by one launch are in order by its `Rooms`; at a private byte of a rank two launches are two calls of that rank; the words between ranks are told in `RanksTold`; at the tokens and the results `BetweenPairs` says which comes first. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {κ : Fin S.launches.length} {i j n q r m o : Nat} {a b e p x y : X.E} {l : Loc}

/-- **Two launches at a private byte** are two calls of its rank. -/
theorem private_order (U : X.Each Uses) (h : Setup ⟨S, κ⟩ C) {κ' : Fin S.launches.length} (h' : Setup ⟨S, κ'⟩ C) {i j r : Nat} (hr : r < 8) (hk : κ.val = kernel i r) (hk' : κ'.val = kernel j r) (lt : i < j) (ha : X.Of κ.val a) (hb : X.Of κ'.val b) (mb : X.H.IsMemOp b)
    {m : Nat} (lb : X.H.In b (none, .heap m o)) : X.H.Cause a b := by
  have mb' := (mine_iff (h := h')).2 hb
  obtain ⟨pb, tb, -⟩ := (U κ' h' ⟨b, mb'⟩).plain mb' mb lb
  exact Run.cause ha hb (by rw [hk, hk']; exact earlier hr lt) (no_start lb) pb tb

/-- What a launch only reads of a rank's buffer, as each kernel tells it: a writer reads none. -/
theorem only_reads {P : Nat → Fin 8 → X.E → Prop} (tell : ∀ {κ : Fin S.launches.length} (h : Setup ⟨S, κ⟩ C), Begun (X.at (k := ⟨S, κ⟩) h) → ∀ {e : X.E}, (X.at (k := ⟨S, κ⟩) h).Mine e → X.H.In e (none, .heap m o) → X.H.Reads e → ¬X.H.Writes e → ∀ r : Fin 8, r.val = (⟨S, κ⟩ : Job).r → P (⟨S, κ⟩ : Job).j r e)
    (hm : m < 8) (hn : X.Of n x) (rx : X.H.Reads x) (nx : ¬X.H.Writes x) (hl : X.H.In x (none, .heap m o)) : ∃ j, ∃ r : Fin 8, n = kernel j r ∧ P j r x := by
  obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
  · rcases (writer_use r.isLt hn (.inl rx)).2.2.2.2.2 _ hl with ⟨w, -⟩ | ⟨-, ⟨o', e, -⟩ | ⟨-, e, -⟩⟩
    · exact (nx w).elim
    · have e : m = source j r := by injection e with _ e; injection e
      unfold source MegaMoeEightGpus.own at e; omega
    · cases e
  · have me := (mine_iff (h := X.ksetup hκ r.isLt)).2 (hκ ▸ hn)
    obtain ⟨h1, h2⟩ := job_kernel hκ r.isLt
    exact ⟨j, r, rfl, h1 ▸ tell _ ⟨x, me⟩ me hl rx nx r h2.symm⟩

theorem words_read (R : X.Each Rooms) : Lone.Reads X := fun {n x ω l} hn rx nx hl hx => by
  obtain ⟨d, o, rfl⟩ : ∃ (d : Fin 8) (o : Nat), l = (none, .heap d o) := by
    cases ω <;> (obtain ⟨b, -, rfl⟩ := mem_word.1 hl; exact ⟨_, _, rfl⟩)
  exact only_reads (P := fun j r e => X.ranks.Used j r ω e) (fun h b _ me hi re ne r hr => (R _ h b).reads me re ne hl hi r hr) d.isLt hn rx nx hx

theorem counts_read (R : X.Each Rooms) : Posted.Reads X (counts C) := fun {n x w l} hn rx nx hl hx => by
  obtain ⟨b, -, rfl⟩ := mem_word.1 (show l ∈ wordAt w.1 _ _ from hl)
  exact only_reads (P := fun j r e => r = w.1 ∧ (X.letters (counts C)).read w j e) (fun h b _ me hi re ne r hr => ((R _ h b).readsCounts me re ne hl hi).imp_left fun e => Fin.ext (hr.trans e.symm)) w.1.isLt hn rx nx hx

theorem slots_read (R : X.Each Rooms) : Posted.Reads X (slots C) := fun {n x w l} hn rx nx hl hx => by
  obtain ⟨b, -, rfl⟩ := mem_word.1 (show l ∈ wordAt w.1 _ _ from hl)
  exact only_reads (P := fun j r e => r = w.1 ∧ (X.letters (slots C)).read w j e) (fun h b _ me hi re ne r hr => ((R _ h b).readsSlots me re ne hl hi).imp_left fun e => Fin.ext (hr.trans e.symm)) w.1.isLt hn rx nx hx

/-- **No two uses of a global byte race.** -/
theorem no_race_at (L : X.Lone) (F : X.Fenced) (V : X.Posted (counts C)) (V' : X.Posted (slots C)) (U : X.Each Uses) (R : X.Each Rooms) (m o : Nat) : ¬X.H.RaceAt (none, .heap m o) := by
  by_cases hw : ∃ d : Fin 8, d.val = m ∧ ((∃ ω, (none, .heap d.val o) ∈ words ω) ∨ (∃ w, (none, .heap d.val o) ∈ (X.letters (counts C)).fp w) ∨ ∃ w, (none, .heap d.val o) ∈ (X.letters (slots C)).fp w)
  · obtain ⟨d, rfl, ⟨ω, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩⟩ := hw
    exacts [L.no_race (words_read R) hw, V.no_race (counts_fit X) (counts_read R) L hw, V'.no_race (slots_fit X) (slots_read R) L hw]
  rintro ⟨a, b, wa, mb, ia, ib, la, lb, su, na, nc, nc', ns⟩
  have ne : a ≠ b := ne_of_conflict wa ia su na
  have done (h : X.H.AtomicWith a b ∨ X.H.Cause a b ∨ X.H.Cause b a ∨ X.H.SameWrite a b) : False := by
    rcases h with h | h | h | h
    exacts [na h, nc h, nc' h, ns h]
  obtain ⟨na', oa⟩ := of_some ia
  obtain ⟨nb', ob⟩ := of_some ib
  obtain ⟨κa, hκa, i, ra, rfl | rfl⟩ := of_cases oa <;> obtain ⟨κb, hκb, j, rb, rfl | rfl⟩ := of_cases ob
  · -- two writers
    obtain ⟨rfl, h1, h2⟩ := writer_region ra.isLt oa wa la
    obtain ⟨-, -, -, -, f, g⟩ := writer_use rb.isLt ob mb
    rcases g _ lb with ⟨wb, o', e, -⟩ | ⟨-, ⟨o', e, -⟩ | ⟨-, e, -⟩⟩
    · obtain rfl : ra = rb := Fin.ext (by injection e with _ e; injection e)
      have ha := writer_call (j := i) ra.isLt
      have hb := writer_call (j := j) ra.isLt
      have pl {e : X.E} {i} (he : X.Of (writer i ra) e) (w : X.H.Writes e) : X.H.Plain e := by
        obtain ⟨κ, hκ⟩ := he.fin
        obtain ⟨t, n, hs⟩ := writer_write hκ ra.isLt (hκ ▸ he) w
        exact (stores_facts hκ ra.isLt t hs).2.2.2.1
      rcases Nat.lt_trichotomy i j with lt | rfl | lt
      · exact nc (Run.cause oa ob ⟨by omega, by omega⟩ (no_start lb) (pl ob wb) wb.proxy_ne)
      · exact ne (writer_once hκa ra.isLt (hκa ▸ oa) (hκa ▸ ob) wa wb la lb)
      · exact nc' (Run.cause ob oa ⟨by omega, by omega⟩ (no_start la) (pl oa wa) wa.proxy_ne)
    · have := ra.isLt
      have e : ra.val = source j rb := by injection e with _ e; injection e
      unfold source MegaMoeEightGpus.own at e; omega
    · cases e
  · -- a writer's store and a kernel's use
    obtain ⟨rfl, h1, h2⟩ := writer_region ra.isLt oa wa la
    have h := X.ksetup hκb rb.isLt
    have bg : Begun (X.at (k := ⟨S, κb⟩) h) := ⟨b, mine_iff.2 (hκb ▸ ob)⟩
    obtain ⟨c1, c2⟩ := tokens_order L F hκb rb.isLt (U κb h bg) (R κb h bg) (hκb ▸ ob) mb ra.isLt oa wa la lb
    rcases Nat.lt_or_ge j i with lt | ge
    exacts [nc' (c2 lt), nc (c1 ge)]
  · -- a kernel stores no tokens, and nothing that a writer copies
    have h := X.ksetup hκa ra.isLt
    have bg : Begun (X.at (k := ⟨S, κa⟩) h) := ⟨a, mine_iff.2 (hκa ▸ oa)⟩
    obtain ⟨-, -, -, -, f, g⟩ := writer_use rb.isLt ob mb
    rcases g _ lb with ⟨wb, o', e, h1, h2⟩ | ⟨-, ⟨o', e, -⟩ | ⟨-, e, -⟩⟩
    · cases e
      exact (token_use hκa ra.isLt (R κa h bg) (hκa ▸ oa) (.inr wa) rb.isLt h1 h2 la).1 wa
    · cases e
      have := source_alone rb.isLt oa (.inr wa) la
      have := ra.isLt; have := rb.isLt; unfold kernel writer at *; omega
    · cases e
  · -- two kernels
    have h := X.ksetup hκa ra.isLt
    have h' := X.ksetup hκb rb.isLt
    have ka : X.Of κa.val a := by rw [hκa]; exact oa
    have kb : X.Of κb.val b := by rw [hκb]; exact ob
    have ma := (mine_iff (h := h)).2 ka
    have mb' := (mine_iff (h := h')).2 kb
    have Ra := R κa h ⟨a, ma⟩
    have Rb := R κb h' ⟨b, mb'⟩
    have su' : ¬X.H.SameUnit a b := (U κa h ⟨a, ma⟩).apart ma ne wa mb la lb
    have same (e : κa = κb) {l : Loc} (N : Neat (X.at (k := ⟨S, κa⟩) h) l) (la : X.H.In a l) (lb : X.H.In b l) : False := by
      subst e; exact done (N.order ma ((mine_iff (h := h)).2 kb) ne wa mb la lb su')
    rcases kernel_byte h ka (.inr wa) la with h8 | ⟨x, rfl, -⟩
    · obtain ⟨lt, hs⟩ := Ra.abroad ma (.inr wa) h8 la
      obtain ⟨-, hs'⟩ := Rb.abroad mb' mb h8 lb
      rw [(job_kernel hκa ra.isLt).2] at hs
      rw [(job_kernel hκb rb.isLt).2] at hs'
      by_cases sh : Shared o
      · rcases shared_cases X ⟨m, h8⟩ sh with w | w | w | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hw ⟨⟨m, h8⟩, rfl, .inl w⟩
        · exact hw ⟨⟨m, h8⟩, rfl, .inr (.inl w)⟩
        · exact hw ⟨⟨m, h8⟩, rfl, .inr (.inr w)⟩
        · exact (token_use hκa ra.isLt Ra ka (.inr wa) h8 h1 h2 la).1 wa
        · by_cases ek : κa = κb
          · exact same ek (Ra.results m h8 o h1 h2) la lb
          · by_cases wb : X.H.Writes b
            · rcases Nat.lt_trichotomy i j with lt | rfl | lt
              · exact nc ((results_stores L (q := ⟨m, h8⟩) hκa ra.isLt hκb rb.isLt Ra Rb ka wa kb wb h1 la lb).1 lt)
              · have := (results_stores L (q := ⟨m, h8⟩) hκa ra.isLt hκb rb.isLt Ra Rb ka wa kb wb h1 la lb).2 rfl
                exact ek (Fin.ext (by rw [hκa, hκb, this]))
              · exact nc' ((results_stores L (q := ⟨m, h8⟩) hκb rb.isLt hκa ra.isLt Rb Ra kb wb ka wa h1 lb la).1 lt)
            · obtain rfl := result_own hκb rb.isLt Rb kb wb mb h8 h1 lb
              obtain ⟨c1, c2⟩ := results_order L hκa ra.isLt hκb rb.isLt Ra Rb (U κb h' ⟨b, mb'⟩) ka wa kb wb mb h1 la lb ek
              rcases Nat.lt_or_ge j i with lt | ge
              exacts [nc' (c2 lt), nc (c1 ge)]
      · have e1 := hs.resolve_right sh
        obtain rfl : ra = rb := Fin.ext (e1.symm.trans (hs'.resolve_right sh))
        subst e1
        rcases Nat.lt_trichotomy i j with lt | rfl | lt
        · exact nc (private_order U h h' ra.isLt hκa hκb lt ka kb mb lb)
        · have e : buf ⟨S, κa⟩ o = (none, .heap ra.val o) := by unfold buf bufOf; rw [(job_kernel hκa ra.isLt).2]
          exact same (Fin.ext (hκa.trans hκb.symm)) (Ra.private_ ma (.inr wa) (by rw [e]; exact la) sh) (by rw [e]; exact la) (by rw [e]; exact lb)
        · exact nc' (private_order U h' h ra.isLt hκb hκa lt kb ka (.inr wa) la)
    · have xn : ∀ x : Arr, x.nth < 9 := by intro x; cases x <;> decide
      have ek : κa = κb := by
        have n1 := xn x
        rcases kernel_byte h' kb mb lb with h9 | ⟨x', e, -⟩
        · unfold MegaMoeEightGpus.own at h9; omega
        · have n2 := xn x'
          unfold MegaMoeEightGpus.own at e; exact Fin.ext (by omega)
      have e : tenOf ⟨S, κa⟩ x o = (none, .heap (MegaMoeEightGpus.own κa.val x.nth) o) := by unfold tenOf; rw [← h.number]
      by_cases hx : x = .output
      · subst hx; exact same ek (Ra.output o) (by rw [e]; exact la) (by rw [e]; exact lb)
      · exact (Ra.matrices x hx o ma (by rw [e]; exact la)).2 wa

/-- An argument's byte, which nobody writes, is safe. -/
theorem argument_safe {done : Prop} (hv : ∃ n, S.prog.init l = .num n) (hs : X.H.space l = .param) (uses : ∀ {e : X.E}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e l → X.H.Data e ∧ ¬X.H.Writes e) : X.H.Protected l done where
  order _ hw _ hi _ hl _ _ := ((uses hi (.inr hw) hl).2 hw).elim
  feed {r w} _ _ _ _ hw hl := by
    have hi : X.H.IsInit w := by by_contra h; exact (uses h (.inr hw) hl).2 hw
    obtain ⟨l', v, ev⟩ := hi
    have : l' = l := by simpa [Exec.In, Exec.fp, ev, eq_comm] using hl
    subst this
    obtain ⟨n, hn⟩ := hv
    exact .inl ⟨n, by simp only [Exec.wv, ev]; rw [X.init_ev ev, hn]⟩
  defined hf {e} hi hm hl op ho := by
    obtain ⟨hobj, -, hd⟩ := (uses hi hm hl).1
    exact hd _ ho fun hr => hf.value X.ha hr hobj
  overwrite _ _ _ hw hi _ hl := (uses hi (.inr hw.1) hl).2 hw.1
  nonlocal _ {e} hi hm hl h := ((uses hi hm hl).1.2.1 h).elim
  lifetime _ {e} hr := by have := hr.2.2.1; rw [hs] at this; rcases this with h | h <;> cases h
  owed _ _ {a} hw hi hl _ := ((uses hi (.inr hw) hl).2 hw).elim

/-- **A place that only one launch names is safe.** -/
theorem own_safe (hx : S.prog.Executes X.all X.H) (fine : ¬X.H.Failed) (U : X.Each Uses) (R : X.Each Rooms) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e l) (hg : ∀ m o, l ≠ (none, .heap m o)) : X.H.Protected l (S.prog.Complete X.all) := by
  obtain ⟨n, hn⟩ := of_some hi
  obtain ⟨κ, hκ, j, r, h⟩ := of_cases hn
  obtain ⟨p, rfl, -⟩ : ∃ p, l = (some κ.val, p) ∧ ∀ j b, p ≠ .heap j b := (touch (hκ ▸ hn) hm hl).resolve_right fun ⟨_, _, e, _⟩ => hg _ _ e
  rcases h with rfl | rfl
  · obtain ⟨-, -, -, -, -, g⟩ := writer_use r.isLt hn hm
    rcases g _ hl with ⟨-, _, e, -⟩ | ⟨-, ⟨_, e, -⟩ | ⟨h1, -, h2⟩⟩
    · cases e
    · cases e
    refine argument_safe h1 (by rw [hx.space]; exact h2) fun {e} hi hm hl => ?_
    obtain ⟨n, hn⟩ := of_some hi
    obtain rfl := (own_alone hn hm hl).trans hκ
    obtain ⟨-, D, -, -, -, g⟩ := writer_use r.isLt hn hm
    rcases g _ hl with ⟨-, _, e, -⟩ | ⟨nw, -⟩
    · cases e
    · exact ⟨D, nw⟩
  · have h := X.ksetup hκ r.isLt
    have me := (mine_iff (h := h)).2 (hκ ▸ hn)
    have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, me⟩
    have R := R κ h b
    rcases (U κ h b).own hx fine me hm hl with hR | hs
    · rcases hR with ⟨c, o, ho, e⟩ | ⟨c, hc, x, h1, y, h2, e⟩ | ⟨c, hc, e | e⟩ <;> change ((some κ.val, p) : Loc) = _ at e <;> rw [e]
      · by_cases h1 : o < 114688; · exact R.front c o (Nat.zero_le _) h1
        by_cases h2 : o < 120832; · exact R.stageTokens c o (by omega) h2
        by_cases h3 : o < 219136; · exact R.stageWeights c o (by omega) h3
        by_cases h4 : o < 225280; · exact R.stageScales c o (by omega) h4
        by_cases h5 : o < 228352; · exact R.weightScales c o (by omega) h5
        by_cases h6 : o < 229376; · exact R.largest c o (by omega) h6
        by_cases h7 : o < 229440; · exact R.slots c o (by omega) h7
        by_cases h8 : o < 229472; · exact R.pulls.1 c o (by omega) h8
        by_cases h9 : o < 229600; · exact R.stages.1 c o (by omega) h9
        by_cases h10 : o < 229728; · exact R.copies.1 c o (by omega) h10
        by_cases h11 : o < 229760; · exact R.tasks.1 c o (by omega) h11
        exact R.column c o (by omega) ho
      · exact R.cells c hc x h1 y h2
      · exact R.allocator c hc
      · exact R.hand c hc
    · exact hs

theorem no_cancels (e : X.E) (l : Loc) : ¬X.H.CancelIn e l := by
  rintro ⟨-, i, r, -, ha⟩
  unfold Exec.asyncOp at ha
  split at ha
  · next t q j c he =>
    cases ha
    obtain ⟨m, n, rfl, hx⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rec, hr, st, h1, h2⟩ := hx
    obtain ⟨z, hz⟩ := X.issues t
    obtain ⟨_, _, -, h3, -⟩ := issues_at hz hr
    exact h3.noCancel (X.no_cancel t) st (List.mem_of_getElem? h1) _ (List.mem_of_getElem? h2)
  · cases ha

/-- No place holds memory or a warpgroup's round when the program starts. -/
theorem initial_clear (S : Launches) (l : Loc) : (S.prog.init l).owed = false := by
  have key (g : Launched) (l : Front.Loc) : (g.ℓ.init g.d l).owed = false := by
    cases l with
    | byte _ c _ =>
      cases c with
      | some => rfl
      | none => simp only [KLaunch.init, Loc.init]; split <;> first | rfl | split <;> rfl
    | heap => simp only [KLaunch.init, Loc.init]; split <;> rfl
    | alloc _ n => simp [KLaunch.init, Loc.init, Val.owed, TmemState.init]
    | _ => rfl
  obtain ⟨o, l⟩ := l
  by_cases h : ∃ m b, o = none ∧ l = .heap m b
  · obtain ⟨m, b, rfl, rfl⟩ := h
    change (match S.init m b with | some n => Val.num n.val | none => .leftover).owed = false
    split <;> rfl
  · have : S.prog.init (o, l) = (o.bind (S.launches[·]?)).elim .leftover fun g => g.ℓ.init g.d l := by
      cases o with
      | some => rfl
      | none => cases l <;> first | rfl | exact (h ⟨_, _, rfl, rfl⟩).elim
    rw [this]
    cases o.bind (S.launches[·]?) with
    | none => rfl
    | some g => exact key g l

/-- **All memory is safe in a run of all launches**, and at its end nothing is left open. -/
theorem right (hx : S.prog.Executes X.all X.H) (fine : ¬X.H.Failed) (L : X.Lone) (F : X.Fenced) (V : X.Posted (counts C)) (V' : X.Posted (slots C)) (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) (U : X.Each Uses) (R : X.Each Rooms) :
    (¬X.H.Race ∧ X.H.Fed ∧ ¬X.H.Invalid ∧ ¬X.H.UnwaitedPhase) ∧ (S.prog.Complete X.all → ¬X.H.OutsideLifetime ∧ ¬X.H.Leak) := by
  have own {e : X.E} {l : Loc} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e l) (hg : ∀ m o, l ≠ (none, .heap m o)) := own_safe hx fine U R hi hm hl hg
  have num {e : X.E} {m o : Nat} (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) (hl : X.H.In e (none, .heap m o)) : ∃ n, X.H.wv e = .num n := numbers T N U R (fun hi hm hl hg => (own hi hm hl hg).feed) hi hw hl
  have good {e : X.E} {m o} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (none, .heap m o)) : Numeric X e := by
    obtain ⟨n, hn⟩ := of_some hi
    obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
    · exact (writer_use r.isLt hn hm).1
    · have h := X.ksetup hκ r.isLt
      have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, mine_iff.2 (hκ ▸ hn)⟩
      exact kernel_good h (U κ h b) (R κ h b) (hκ ▸ hn) hm hl
  have race : ¬X.H.Race := by
    rintro ⟨l, h⟩
    by_cases hg : ∀ m o, l ≠ (none, .heap m o)
    · obtain ⟨a, b, wa, mb, ia, ib, la, lb, su, na, nc, nc', ns⟩ := h
      rcases (own ia (.inr wa) la hg).order (ne_of_conflict wa ia su na) wa mb ia ib la lb su with h | h | h | h
      exacts [na h, nc h, nc' h, ns h]
    · push Not at hg
      obtain ⟨m, o, rfl⟩ := hg
      exact no_race_at L F V V' U R m o h
  have fed : X.H.Fed := by
    intro l e w hr hi ho hl hw hwl
    by_cases hg : ∀ m o, l ≠ (none, .heap m o)
    · exact (own hi (.inl hr) hl hg).feed hr hi ho hl hw hwl
    · push Not at hg
      obtain ⟨m, o, rfl⟩ := hg
      left
      by_cases iw : X.H.IsInit w
      · obtain ⟨l', v, ev⟩ := iw
        have : l' = (none, .heap m o) := by simpa [Exec.In, Exec.fp, ev, eq_comm] using hwl
        subst this
        obtain ⟨n, hn⟩ := filled T N U R hi hr hl
        exact ⟨n, by simp only [Exec.wv, ev]; rw [X.init_ev ev, hn]⟩
      · exact num iw hw hwl
  have waits : ¬X.H.UnwaitedPhase := by
    rintro ⟨a, hmb, hpos, hn⟩
    have ⟨ia, ma⟩ : ¬X.H.IsInit a ∧ X.H.IsMemOp a := by
      have : (X.H.acc? a).isSome := by
        rcases hmb with ⟨_, _, h⟩ | h <;> · unfold Exec.upd? at h; cases e : X.H.acc? a <;> rw [e] at h <;> first | cases h | rfl
      obtain ⟨op, h⟩ := Option.isSome_iff_exists.1 this
      exact acc_mem h
    obtain ⟨n, ho⟩ := of_some ia
    obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases ho
    · exact (writer_use r.isLt ho ma).2.2.2.1 hmb
    · have h := X.ksetup hκ r.isLt
      have me := (mine_iff (h := h)).2 (hκ ▸ ho)
      have R := R κ h ⟨a, me⟩
      obtain ⟨c, o, h5, h6, h7⟩ := (U κ h ⟨a, me⟩).update me hmb
      suffices h : Waited (X.at (k := ⟨S, κ⟩) h) a from hn (h hpos)
      by_cases g1 : o < 229472; · exact R.pulls.2 c o a h5 g1 hmb h7
      by_cases g2 : o < 229600; · exact R.stages.2 c o a (by omega) g2 hmb h7
      by_cases g3 : o < 229728; · exact R.copies.2 c o a (by omega) g3 hmb h7
      exact R.tasks.2 c o a (by omega) h6 hmb h7
  have none_ {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hf : X.H.fp e = []) : X.H.Data e ∧ (X.H.Writes e → (X.H.wv e).owed = false) := by
    obtain ⟨n, hn⟩ := of_some hi
    obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
    · exact ((writer_use r.isLt hn hm).2.2.1 hf).elim
    · have h := X.ksetup hκ r.isLt
      have me := (mine_iff (h := h)).2 (hκ ▸ hn)
      exact (U κ h ⟨e, me⟩).nowhere fed me hm hf
  have valid : ¬X.H.Invalid := by
    rintro (⟨e, op, hacc, hn⟩ | ⟨a, b, hco, hn, ho, hw⟩ | ⟨e, l, hs, hl, hlocal⟩)
    · obtain ⟨hi, hm⟩ := acc_mem hacc
      suffices op.2.defined by exact Bool.false_ne_true (hn.symm.trans this)
      by_cases h : X.H.fp e = []
      · obtain ⟨⟨ho, _, hd⟩, -⟩ := none_ hi hm h
        exact hd _ hacc fun hr => fed.value X.ha hr ho
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
      by_cases hg : ∀ m o, l ≠ (none, .heap m o)
      · exact (own hi hm hl hg).defined fed hi hm hl op hacc
      · push Not at hg
        obtain ⟨m, o, rfl⟩ := hg
        have g := good hi hm hl
        exact g.2.1 op hacc fun hr => fed.value X.ha hr g.1
    · obtain ⟨hwa, hwb, l, hl, hl'⟩ := X.ha.wf.co_wf a b hco
      have hne : a ≠ b := by rintro rfl; exact X.ha.wf.co_irrefl a hco
      have hi : ¬X.H.IsInit b := fun h => X.ha.co_cycle hco (X.ha.wf.co_init b a h hwa ⟨l, hl', hl⟩ hne.symm)
      by_cases hg : ∀ m o, l ≠ (none, .heap m o)
      · exact (own hi (.inr hwb) hl' hg).overwrite hco hn ho ⟨hwb, hw⟩ hi hl hl'
      · push Not at hg
        obtain ⟨m, o, rfl⟩ := hg
        by_cases ia : X.H.IsInit a
        · obtain ⟨l', v, ev⟩ := ia
          have : l' = (none, .heap m o) := by simpa [Exec.In, Exec.fp, ev, eq_comm] using hl
          subst this
          simp only [Exec.wv, ev] at ho
          rw [X.init_ev ev] at ho
          change (match S.init m o with | some n => Val.num n.val | none => .leftover).obj = true at ho
          split at ho <;> cases ho
        · obtain ⟨n, h⟩ := num ia hwa hl
          rw [h] at ho; cases ho
    · have ⟨hi, hm⟩ : ¬X.H.IsInit e ∧ X.H.IsMemOp e := by
        suffices ∃ op, op ∈ X.H.acc? e by obtain ⟨op, h⟩ := this; exact acc_mem h
        cases he : X.H.ev e with
        | init => simp [Exec.strong, scope?, acc?, he] at hs
        | unit => simp [acc?, he]
        | own t r k x => cases x <;> simp [Exec.In, fp_own he, Ev.fp, Exec.strong, scope?, acc?, he] at hl hs ⊢
      by_cases hg : ∀ m o, l ≠ (none, .heap m o)
      · exact (own hi hm hl hg).nonlocal fed hi hm hl hs hlocal
      · push Not at hg
        obtain ⟨m, o, rfl⟩ := hg
        rw [space_global] at hlocal; cases hlocal
  refine ⟨⟨race, fed, valid, waits⟩, fun done => ⟨?_, ?_⟩⟩
  · rintro ⟨e, l, hr, hn⟩
    rcases hr with hr | hr
    · refine hn ((own hr.not_init hr.1 hr.2.1 fun m o e => ?_).lifetime done hr)
      subst e
      have := hr.2.2.1
      rw [space_global] at this; rcases this with h | h <;> cases h
    · exact no_cancels _ _ hr
  · rintro ⟨a, ho, hlast⟩
    have hw := Exec.writes_of_owed ho
    suffices (X.H.wv a).owed = false by exact Bool.false_ne_true (this.symm.trans ho)
    by_cases hi : X.H.IsInit a
    · obtain ⟨l, v, hev⟩ := hi
      simp only [Exec.wv, hev]
      rw [X.init_ev hev]; exact initial_clear S l
    by_cases h : X.H.fp a = []
    · exact (none_ hi (.inr hw) h).2 hw
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
    by_cases hg : ∀ m o, l ≠ (none, .heap m o)
    · exact (own hi (.inr hw) hl hg).owed fed done hw hi hl hlast
    · push Not at hg
      obtain ⟨m, o, rfl⟩ := hg
      obtain ⟨n, h⟩ := num hi hw hl
      rw [h]; rfl

end Run
end Lachesis.MegaMoeEightGpus
