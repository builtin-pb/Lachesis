import Kernels.MegaMoeEightGpus.WriterRun

/-!
# A writer's events, one by one, and that it can always go on -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- The number that the `x`th eight bytes of what writer `j r` copies hold. -/
def SourceWord (S : Launches) (j r x n : Nat) : Prop := n < 256 ^ 8 ∧ ∀ b < 8, (S.init (source j r) (8 * x + b)).map Fin.val = some (n / 256 ^ b % 256)

/-- What a writer's record `i` can be, the number that it loads left open. -/
def WRec (k : Job) (C : Calls) (j r : Nat) (t : Thread k) (all : List (StepOut Loc)) (i : Nat) (q : StepOut Loc) : Prop :=
  (q = ⟨[], []⟩ ∧ i ≠ lead j + 13) ∨ (i = 0 ∧ 0 < j ∧ q = ⟨[[.asyncWait .start]], []⟩) ∨ (i = lead j + 4 ∧ ∃ u, q = ldRec (wpar k "words" 4) u) ∨
    (wnum t < wordsN ∧ ((i = lead j + 7 ∧ ∃ u, q = ldRec (wpar k "dst" 8) u) ∨ (i = lead j + 8 ∧ ∃ u, q = ldRec (wpar k "src" 8) u) ∨
      (i = lead j + 12 ∧ ∃ u, q = ldRec (word8 k 1 (8 * wnum t)) u) ∨
      (i = lead j + 13 ∧ ∃ u v, all[i - 1]? = some (ldRec (word8 k 1 (8 * wnum t)) u) ∧ Loaded 8 u v ∧ q = stRec (word8 k 0 (At.token + 8 * wnum t)) (v % 2 ^ 64)))) ∨
    (i = lead j + (if wordsN ≤ wnum t then 7 else 14) ∧ q = ⟨[[.exit]], []⟩)

/-- What a writer's event at its record `i` can be. -/
def WEvent (k : Job) (C : Calls) (j r : Nat) (t : Thread k) (i : Nat) (x : Ev Loc) : Prop :=
  (i = 0 ∧ 0 < j ∧ x = .asyncWait .start) ∨ (i = lead j + 4 ∧ x = .acc ⟨wpar k "words" 4, .read .weak .ret (.num wordsN)⟩) ∨
    (wnum t < wordsN ∧ ((i = lead j + 7 ∧ x = .acc ⟨wpar k "dst" 8, .read .weak .ret (.num (wdst C r))⟩) ∨ (i = lead j + 8 ∧ x = .acc ⟨wpar k "src" 8, .read .weak .ret (.num (wsrc k))⟩) ∨
      (i = lead j + 12 ∧ ∃ n, SourceWord k.S j r (wnum t) n ∧ x = .acc ⟨word8 k 1 (8 * wnum t), .read .weak .ret (.num n)⟩) ∨
      (i = lead j + 13 ∧ ∃ n, SourceWord k.S j r (wnum t) n ∧ x = .acc ⟨word8 k 0 (At.token + 8 * wnum t), .write .weak n⟩))) ∨
    (i = lead j + (if wordsN ≤ wnum t then 7 else 14) ∧ x = .exit)

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {j r : Nat} {κ : Fin S.launches.length} (hk : κ.val = writer j r) (hr : r < 8) (t : Thread ⟨S, κ⟩)
include hk hr

/-- **A writer's records**, as far as what it did before is there. -/
theorem writer_record {i : Nat} {q : StepOut Loc} (hq : (X.all ⟨κ, t⟩)[i]? = some q) (hb : Before X ⟨κ, t⟩ i) : WRec ⟨S, κ⟩ C j r t (X.all ⟨κ, t⟩) i q := by
  have h := X.wsetup hk hr
  obtain ⟨z, hz⟩ := X.issues ⟨κ, t⟩
  obtain ⟨st, -, hs, hw⟩ := walk hk hr t hz
  obtain ⟨w1, w2⟩ := hw i (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hq).1) hb
  have nx := hs i q hq
  by_cases hl : i < lead j
  · obtain ⟨-, g2⟩ := w1 hl
    have hj : j ≠ 0 := by rintro rfl; simp [lead] at hl
    rw [show lead j = 2 from ite_eq_right hj] at hl
    obtain ⟨l1, l2⟩ := h.wait_line t hj
    rcases i with _ | _ | i
    · obtain ⟨⟨_, _, a⟩, b⟩ := has_start (e := env ⟨S, κ⟩ t) (s := st 0) (by rw [g2]; exact l1)
      exact .inr (.inl ⟨rfl, by omega, (b _ _ (nx.valid a)).1⟩)
    · obtain ⟨⟨_, _, a⟩, b⟩ := has_bra (e := env ⟨S, κ⟩ t) (s := st 1) (g := none) (b := true) (p := 0) (by rw [g2]; exact l2) rfl
      exact .inl ⟨(b _ _ (nx.valid a)).1, by unfold lead; split <;> omega⟩
    · omega
  · obtain ⟨n, rfl⟩ : ∃ n, i = lead j + n := ⟨i - lead j, by omega⟩
    rcases w2 n rfl with ⟨-, hp⟩ | ⟨v, at_, h13⟩
    · exfalso
      have hx : (env ⟨S, κ⟩ t).code[(st (lead j + n)).pc]? = none := by rw [hp]; simp
      generalize st (lead j + n + 1) = s' at nx
      rcases nx with nx | nx
      · simp [Valid, hx] at nx
      · cases nx <;> simp_all
    · obtain ⟨⟨_, _, a⟩, b⟩ := WData.next (h.data t) at_
      have w := b _ _ (nx.valid a)
      have hle := at_.le
      have hbe := at_.below
      have nm : (wdata ⟨S, κ⟩ C r t).x = wnum t ∧ (wdata ⟨S, κ⟩ C r t).N = wordsN := ⟨rfl, rfl⟩
      rw [nm.1, nm.2] at hbe
      clear b a nx at_
      by_cases big : 7 ≤ n ∧ wordsN ≤ wnum t
      · have la : lineAt (wnum t) n = n + 7 := by rw [lineAt, ite_eq_left big]
        obtain rfl : n = 7 := by omega
        rw [la] at w
        have w : _ ∧ _ := w
        exact .inr (.inr (.inr (.inr ⟨by rw [ite_eq_left big.2], w.1⟩)))
      · have la : lineAt (wnum t) n = n := by rw [lineAt, ite_eq_right big]
        rw [la] at w hle hbe h13
        interval_cases n
        case «4» =>
          obtain ⟨u, m, hq', -⟩ : ∃ u m, _ ∧ _ ∧ _ := w
          exact .inr (.inr (.inl ⟨rfl, u, hq'⟩))
        case «6» => have w : _ ∧ _ := w; exact .inl ⟨w.1, by omega⟩
        case «7» =>
          obtain ⟨u, m, hq', -⟩ : ∃ u m, _ ∧ _ ∧ _ := w
          exact .inr (.inr (.inr (.inl ⟨hbe (by decide) (by decide), .inl ⟨rfl, u, hq'⟩⟩)))
        case «8» =>
          obtain ⟨u, m, hq', -⟩ : ∃ u m, _ ∧ _ ∧ _ := w
          exact .inr (.inr (.inr (.inl ⟨hbe (by decide) (by decide), .inr (.inl ⟨rfl, u, hq'⟩)⟩)))
        case «12» =>
          obtain ⟨u, m, hq', -⟩ : ∃ u m, _ ∧ _ ∧ _ := w
          exact .inr (.inr (.inr (.inl ⟨hbe (by decide) (by decide), .inr (.inr (.inl ⟨rfl, u, hq'⟩))⟩)))
        case «13» =>
          have w : _ ∧ _ := w
          obtain ⟨u, hu, lo⟩ := h13 rfl
          exact .inr (.inr (.inr (.inl ⟨hbe (by decide) (by decide), .inr (.inr (.inr ⟨rfl, u, v, hu, lo, w.1⟩))⟩)))
        case «14» =>
          have w : _ ∧ _ := w
          exact .inr (.inr (.inr (.inr ⟨by rw [ite_eq_right (by omega)], w.1⟩)))
        all_goals
          have w : _ ∧ _ := w
          exact .inl ⟨w.1, by omega⟩

/-- An event's record, and that all before it is there. -/
theorem record_at {e : X.E} {i k : Nat} {x : Ev Loc} (he : X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k x) :
    ∃ (q : StepOut Loc) (j' : Nat), (X.all ⟨κ, t⟩)[i]? = some q ∧ (q.own[k]?).bind (·[j']?) = some x ∧ Before X ⟨κ, t⟩ i ∧ WRec ⟨S, κ⟩ C j r t (X.all ⟨κ, t⟩) i q := by
  obtain ⟨m, j', hm, hx⟩ := X.own_at he
  obtain rfl : i = m := by simpa using hm
  obtain ⟨q, hq, hx⟩ := Option.bind_eq_some_iff.1 hx
  have hb : Before X ⟨κ, t⟩ i := fun i' lt _ _ _ hz => X.back he (.inl lt) hz
  exact ⟨q, j', hq, hx, hb, writer_record hk hr t hq hb⟩

omit hk hr in
theorem one_ev {y x : Ev Loc} {k j' : Nat} (h : (([[y]] : List (List (Ev Loc)))[k]?).bind (·[j']?) = some x) : k = 0 ∧ x = y := by
  rcases k with _ | k <;> simp at h
  rcases j' with _ | j' <;> simp at h
  exact ⟨rfl, h.symm⟩

/-- **A writer stores nothing but its word**, in memory `r`. -/
theorem writer_store_only {w : X.E} (ho : X.Of κ.val w) (hw : X.H.Writes w) {m b : Nat} (hl : X.H.In w (none, .heap m b)) : m = r := by
  have h := X.wsetup hk hr
  obtain ⟨⟨κ', t⟩, ht, -, ⟨i, q, x, he⟩ | ⟨i, a, q, x, he, hi⟩⟩ := ho.cases
  · obtain rfl : κ' = κ := Fin.ext ht
    obtain ⟨rec, j', -, hx, -, hrec⟩ := record_at hk hr t he
    have nw : ∀ {l u}, x ≠ .acc ⟨l, .read .weak .ret u⟩ := fun {l u} e => by
      subst e; unfold Exec.Writes at hw; rw [he] at hw; simp [acc?, he, Op.writes, Op.mapR] at hw
    rcases hrec with ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, ⟨-, u, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, u, v, -, -, rfl⟩⟩ | ⟨-, rfl⟩
    · simp at hx
    · obtain ⟨-, rfl⟩ := one_ev hx; unfold Exec.Writes at hw; rw [he] at hw; simp [acc?, he] at hw
    · exact (nw (one_ev hx).2).elim
    · exact (nw (one_ev hx).2).elim
    · exact (nw (one_ev hx).2).elim
    · exact (nw (one_ev hx).2).elim
    · obtain ⟨-, rfl⟩ := one_ev hx
      rw [Exec.In, fp_own he] at hl
      obtain ⟨l0, h0, h1⟩ := List.mem_map.1 hl
      obtain ⟨b', -, rfl⟩ := List.mem_map.1 h0
      have h1 := (byteOf_heap κ' 0 _).symm.trans h1
      have m0 : S.launches[κ'].memory 0 = r := h.host.memories.1
      rw [m0] at h1; cases h1; rfl
    · obtain ⟨-, rfl⟩ := one_ev hx; unfold Exec.Writes at hw; rw [he] at hw; simp [acc?, he] at hw
  · exfalso
    obtain ⟨m', b', hb'⟩ := writer_heap hk hr ho hw _ hl
    obtain ⟨t', m, u, j', rec, b0, _, _, hrec, hb, hi', -, hbb⟩ := X.unit_at he
    obtain rfl : κ' = κ := Fin.ext ht
    rw [hi] at hi'
    obtain ⟨rfl, -⟩ := Event.own.inj hi'
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hrec
    rw [(tame_rec (h.tame_code t) h2).1] at hb
    simp at hb

/-- All that writers do is their threads'. -/
theorem writer_own {e : X.E} (ho : X.Of κ.val e) : ∃ (t : Thread ⟨S, κ⟩) (i k : Nat) (x : Ev Loc), X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k x := by
  have h := X.wsetup hk hr
  obtain ⟨⟨κ', t⟩, ht, -, ⟨i, q, x, he⟩ | ⟨i, a, q, x, he, hi⟩⟩ := ho.cases
  · obtain rfl : κ' = κ := Fin.ext ht
    exact ⟨t, i, q, x, he⟩
  · exfalso
    obtain ⟨t', m, u, j', rec, b0, _, _, hrec, hb, hi', -, hbb⟩ := X.unit_at he
    obtain rfl : κ' = κ := Fin.ext ht
    rw [hi] at hi'
    obtain ⟨rfl, -⟩ := Event.own.inj hi'
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hrec
    rw [(tame_rec (h.tame_code t) h2).1] at hb
    simp at hb

/-- The bytes of its two words. -/
theorem word_fp {e : X.E} {q q' : _} {i o m : Nat} {op : Op Empty .thread} (hm : S.launches[κ].memory i = m) (he : X.H.ev e = .own ⟨κ, t⟩ q q' (.acc ⟨word8 ⟨S, κ⟩ i o, op⟩)) : X.H.fp e = (List.range 8).map fun b => (none, .heap m (o + b)) := by
  rw [fp_own he]
  show (word8 ⟨S, κ⟩ i o).map (byteOf S) = _
  rw [word8, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rw [← hm]; exact byteOf_heap κ i (o + b)

/-- **The load returns the source's number.** -/
theorem writer_load {e : X.E} {i k : Nat} {u : Val} (hx : wnum t < wordsN) (he : X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k (.acc ⟨word8 ⟨S, κ⟩ 1 (8 * wnum t), .read .weak .ret u⟩)) :
    ∃ n, SourceWord S j r (wnum t) n ∧ u = .num n := by
  have h := X.wsetup hk hr
  have hf := word_fp hk hr t (m := source j r) h.host.memories.2 he
  have hj : j < C.rows.length := by have := (X.launches κ).1; rwa [hk, (writer_call hr).1] at this
  have some_ : ∀ b < 8, (S.init (source j r) (8 * wnum t + b)).isSome := fun b hb => by
    obtain ⟨ds, hc, -, -⟩ := X.hosted
    exact hc.sources j hj r hr _ (by
      have := wordsN_eq
      have h : At.sharedInner - At.token = 8 * 19992960 := by decide
      rw [h]; omega)
  obtain ⟨x, h1, h2, h3⟩ := read_init (X := X) (e := e) (fun b => ((S.init (source j r) (8 * wnum t + b)).getD 0).val) (by simp [Exec.Reads, acc?, he, Op.reads, Op.mapR])
    (fun l hl => by
      rw [Exec.In, hf] at hl
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
      rw [space_global]; rfl)
    (fun b l hb => by
      rw [hf, List.getElem?_map, Option.map_eq_some_iff] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hb'
      rw [List.getElem_range] at e; subst e
      rw [List.length_range] at lt
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (some_ b lt)
      refine ⟨?_, Fin.isLt _, fun w hw hl => ?_⟩
      · show (match S.init (source j r) (8 * wnum t + b) with | some n => Val.num n.val | none => .leftover) = _
        rw [hn]; rfl
      · by_contra hi
        have : ∃ m, X.Of m w := by
          have : ∃ t, X.H.thOf w = some t := by
            cases hw' : X.H.ev w with
            | init l v => exact (hi ⟨l, v, hw'⟩).elim
            | own t _ _ _ => exact ⟨t, by simp [thOf, hw']⟩
            | unit i b => obtain ⟨t, _, _, _, _, _, _, _, -, -, h, -⟩ := X.unit_at hw'; exact ⟨t, by simp [thOf, hw', h]⟩
          obtain ⟨t, ht⟩ := this; exact ⟨_, t, ht, rfl⟩
        obtain ⟨m, hm⟩ := this
        obtain rfl := (source_alone hr hm (.inr hw) hl).trans hk.symm
        have := writer_store_only hk hr hm hw hl
        unfold source own at this; omega)
  have hrv : X.H.rv e = u := by simp [Exec.rv, acc?, he, Op.mapR]
  have hlen : (X.H.fp e).length = 8 := by rw [hf]; simp
  rw [hrv] at h1; rw [hlen] at h2 h3
  refine ⟨x, ⟨h2, fun b hb => ?_⟩, h1⟩
  rw [h3 b hb]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (some_ b hb)
  rw [hn]; rfl

/-- **A writer's events, one by one**, each at stage 0 of its record. -/
theorem writer_event {e : X.E} {i k : Nat} {x : Ev Loc} (he : X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k x) : k = 0 ∧ WEvent ⟨S, κ⟩ C j r t i x := by
  obtain ⟨a0, a1, a2⟩ := (X.wsetup hk hr).args
  obtain ⟨q, j', hq, hx, hb, hrec⟩ := record_at hk hr t he
  rcases hrec with ⟨rfl, -⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, u, rfl⟩ | ⟨lt, ⟨h1, u, rfl⟩ | ⟨h1, u, rfl⟩ | ⟨h1, u, rfl⟩ | ⟨h1, u, v, h2, lo, rfl⟩⟩ | ⟨h1, rfl⟩
  · simp at hx
  all_goals obtain ⟨rfl, rfl⟩ := one_ev hx; refine ⟨rfl, ?_⟩
  · exact .inl ⟨h1, h2, rfl⟩
  · have := (par_val hk hr t (i := 2) (v := ⟨"words", .param, 3 * 2 ^ 18, 4, 4, []⟩) rfl rfl he).1
    rw [this, a2]; exact .inr (.inl ⟨h1, rfl⟩)
  · have := (par_val hk hr t (i := 0) (v := ⟨"dst", .param, 2 ^ 18, 8, 8, []⟩) rfl rfl he).1
    rw [this, a0]; exact .inr (.inr (.inl ⟨lt, .inl ⟨h1, rfl⟩⟩))
  · have := (par_val hk hr t (i := 1) (v := ⟨"src", .param, 2 ^ 19, 8, 8, []⟩) rfl rfl he).1
    rw [this, a1]; exact .inr (.inr (.inl ⟨lt, .inr (.inl ⟨h1, rfl⟩)⟩))
  · obtain ⟨n, hn, rfl⟩ := writer_load hk hr t lt he
    exact .inr (.inr (.inl ⟨lt, .inr (.inr (.inl ⟨h1, n, hn, rfl⟩))⟩))
  · obtain ⟨f, hf⟩ := hb (i - 1) (by omega) (k' := 0) (j := 0) (z := .acc ⟨word8 ⟨S, κ⟩ 1 (8 * wnum t), .read .weak .ret u⟩) (by simp [ownAt, h2, ldRec])
    obtain ⟨n, hn, rfl⟩ := writer_load hk hr t lt hf
    refine .inr (.inr (.inl ⟨lt, .inr (.inr (.inr ⟨h1, n, hn, ?_⟩))⟩))
    have lo : v = n % 2 ^ (8 * 8) := lo
    have p : n < 2 ^ 64 := hn.1
    rw [lo, show 8 * 8 = 64 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt p]
  · exact .inr (.inr (.inr ⟨h1, rfl⟩))

/-- **It can go on until it has exited**, and it has at most seventeen records. -/
theorem writer_goes {z : TState Reg} (hz : Issues (S.prog.env ⟨κ, t⟩) (S.prog.env ⟨κ, t⟩).start (X.all ⟨κ, t⟩) z) (hb : Before X ⟨κ, t⟩ (X.all ⟨κ, t⟩).length) :
    (Exited (S.prog.env ⟨κ, t⟩) z ∨ ∃ q b, Valid (S.prog.env ⟨κ, t⟩) z q b) ∧ (X.all ⟨κ, t⟩).length ≤ lead j + 15 := by
  have h := X.wsetup hk hr
  obtain ⟨st, hl, hs, hw⟩ := walk hk hr t hz
  obtain ⟨w1, w2⟩ := hw _ le_rfl hb
  generalize (X.all ⟨κ, t⟩).length = i at *
  rw [hl] at w1 w2
  by_cases hl : i < lead j
  · obtain ⟨-, g2⟩ := w1 hl
    have hj : j ≠ 0 := by rintro rfl; simp [lead] at hl
    refine ⟨.inr ?_, by omega⟩
    rw [show lead j = 2 from ite_eq_right hj] at hl
    obtain ⟨l1, l2⟩ := h.wait_line t hj
    rcases i with _ | _ | i
    · exact (has_start (e := env ⟨S, κ⟩ t) (s := z) (by rw [g2]; exact l1)).1
    · exact (has_bra (e := env ⟨S, κ⟩ t) (s := z) (g := none) (b := true) (p := 0) (by rw [g2]; exact l2) rfl).1
    · omega
  · obtain ⟨n, rfl⟩ : ∃ n, i = lead j + n := ⟨i - lead j, by omega⟩
    rcases w2 n rfl with ⟨h15, hp⟩ | ⟨v, at_, -⟩
    · refine ⟨.inl ?_, ?_⟩
      · show (env ⟨S, κ⟩ t).code[z.pc]? = none; rw [hp]; simp
      · unfold lineAt at h15; split at h15 <;> omega
    · refine ⟨.inr (WData.next (h.data t) at_).1, ?_⟩
      have := at_.le
      unfold lineAt at this; split at this <;> omega

/-! ## What the writer has stored -/

omit hk hr in
/-- An event at a place of a thread's records, where the stage holds one, is the only one there. -/
theorem own_unique {e e' : X.E} {t : Threads S} {i k : Nat} {x x' : Ev Loc} (he : X.H.ev e = .own t (t, i) k x) (he' : X.H.ev e' = .own t (t, i) k x') (one : ∀ j y, ownAt X.all t i k j = some y → j = 0) : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := X.he
  obtain ⟨n, a, hq, h1, h2⟩ := Prog.own_name hn he
  obtain ⟨n', a', hq', h1', h2'⟩ := Prog.own_name hn he'
  obtain rfl : i = n := by simpa using hq
  obtain rfl : i = n' := by simpa using hq'
  rw [one a _ h2] at h1; rw [one a' _ h2'] at h1'
  exact inj (h1.trans h1'.symm)

/-- The store of thread `t`. -/
def _root_.Lachesis.MegaMoeEightGpus.Stores (X : Run S C) (j r : Nat) (t : Thread ⟨S, κ⟩) (s : X.E) (n : Nat) : Prop :=
  X.H.ev s = .own ⟨κ, t⟩ (⟨κ, t⟩, lead j + 13) 0 (.acc ⟨word8 ⟨S, κ⟩ 0 (At.token + 8 * wnum t), .write .weak n⟩) ∧ wnum t < wordsN ∧ SourceWord S j r (wnum t) n

/-- **A write of the writer's is one of its stores.** -/
theorem writer_write {w : X.E} (ho : X.Of κ.val w) (hw : X.H.Writes w) : ∃ t n, Stores (κ := κ) X j r t w n := by
  obtain ⟨t, i, k, x, he⟩ := writer_own hk hr ho
  obtain ⟨rfl, hx⟩ := writer_event hk hr t he
  have nw : x.fp = x.fp → (∀ l u, x ≠ .acc ⟨l, .read .weak .ret u⟩) ∧ x ≠ .exit ∧ x ≠ .asyncWait .start := fun _ => by
    refine ⟨fun l u e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> unfold Exec.Writes at hw <;> rw [he] at hw <;> simp [acc?, he, Op.writes, Op.mapR] at hw
  obtain ⟨n1, n2, n3⟩ := nw rfl
  rcases hx with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨lt, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, n, -, rfl⟩ | ⟨rfl, n, hn, rfl⟩⟩ | ⟨-, rfl⟩
  exacts [(n3 rfl).elim, (n1 _ _ rfl).elim, (n1 _ _ rfl).elim, (n1 _ _ rfl).elim, (n1 _ _ rfl).elim, ⟨t, n, he, lt, hn⟩, (n2 rfl).elim]

/-- **A store**: a plain access through the generic proxy, at the address that the writer's process gives the buffer, of the eight bytes from `At.token + 8 x` on in memory `r`, each of which it leaves as the source's. -/
theorem stores_facts {s : X.E} {n : Nat} (h : Stores (κ := κ) X j r t s n) : X.Of κ.val s ∧ X.H.Writes s ∧ ¬X.H.Reads s ∧ X.H.Plain s ∧ X.H.proxy s = .generic ∧ X.H.address s = some (C.buffer r r) ∧
    (X.H.fp s = (List.range 8).map fun b => (none, .heap r (At.token + 8 * wnum t + b))) ∧
    ∀ b < 8, ∃ v, (S.init (source j r) (8 * wnum t + b)).map Fin.val = some v ∧ LeavesAt X s (none, .heap r (At.token + 8 * wnum t + b)) v := by
  obtain ⟨he, lt, hn⟩ := h
  have hs := X.wsetup hk hr
  have hf := word_fp hk hr t (m := r) hs.host.memories.1 he
  have hw : X.H.Writes s := by unfold Exec.Writes; rw [he]; simp [acc?, he, Op.writes, Op.mapR]
  refine ⟨⟨⟨κ, t⟩, by simp [thOf, he], rfl⟩, hw, by simp [Exec.Reads, acc?, he, Op.reads, Op.mapR], ⟨by simp [tcgen05, he], fun i hi => by simp [issueOf, he] at hi⟩, by simp [proxy, he], ?_, hf, fun b hb => ⟨n / 256 ^ b % 256, hn.2 b hb, hw, ?_, fun i hi => ?_⟩⟩
  · obtain ⟨A, B, hl, a1, -⟩ := hs.allocs
    have : X.H.address s = some (((S.launches[κ.val]?.elim ((none : Option Nat), 0) fun g => (none, (g.ℓ.allocs[0]?).elim ((g.multi[0 - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base))) : Option Nat × Nat).2) := by
      simp only [address, he, HostProgram.address]
      show some _ = some _
      congr 1
      show ((match (some κ.val).bind (S.launches[·]?) with | some g => ((none, .heap (g.memory 0) (At.token + 8 * wnum t + 0)), (g.ℓ.allocs[0]?).elim ((g.multi[0 - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => _ : Loc × Nat)).2 = _
      rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt, List.getElem?_eq_getElem κ.isLt]
      rfl
    rw [this, List.getElem?_eq_getElem κ.isLt]
    show some ((S.launches[κ].ℓ.allocs[0]?).elim ((S.launches[κ].multi[0 - S.launches[κ].ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) = _
    rw [show S.launches[κ].ℓ.allocs = [A, B] from hl]
    exact congrArg some a1
  · rw [Exec.In, hf]; exact List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩
  · rw [hf, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨b', hb', e⟩ := hi
    obtain ⟨_, e'⟩ := List.getElem?_eq_some_iff.1 hb'
    rw [List.getElem_range] at e'
    have : i = b := by
      have e : At.token + 8 * wnum t + b' = At.token + 8 * wnum t + b := by injection e with _ e; injection e
      omega
    subst this
    have : X.H.wv s = .num n := by simp [Exec.wv, he, acc?, Op.mapR]
    rw [this, part_eight]

/-- **No byte is stored twice** by a writer. -/
theorem writer_once {s s' : X.E} (h : X.Of κ.val s) (h' : X.Of κ.val s') (w : X.H.Writes s) (w' : X.H.Writes s') {l : Loc} (hl : X.H.In s l) (hl' : X.H.In s' l) : s = s' := by
  obtain ⟨t, n, h⟩ := writer_write hk hr h w
  obtain ⟨t', n', h'⟩ := writer_write hk hr h' w'
  have f := (stores_facts hk hr t h).2.2.2.2.2.2.1
  have f' := (stores_facts hk hr t' h').2.2.2.2.2.2.1
  rw [Exec.In, f] at hl; rw [Exec.In, f'] at hl'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
  obtain ⟨b', hb', e⟩ := List.mem_map.1 hl'
  rw [List.mem_range] at hb hb'
  have e : At.token + 8 * wnum t' + b' = At.token + 8 * wnum t + b := by injection e with _ e; injection e
  have hs := X.wsetup hk hr
  have e : wnum t = wnum t' := by omega
  have := hs.tid t; have := hs.tid t'
  unfold wnum at e
  obtain rfl : t = t' := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  refine own_unique h.1 h'.1 fun a y hy => ?_
  obtain ⟨q, _, hq, _, _, hrec⟩ := record_at hk hr t h.1
  obtain ⟨q', hq', hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  have : ∀ {z : Ev Loc}, (([[z]] : List (List (Ev Loc)))[0]?).bind (·[a]?) = some y → a = 0 := fun h => by
    rcases a with _ | a <;> simp at h
    rfl
  rcases hrec with ⟨rfl, h⟩ | ⟨-, -, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, ⟨-, u, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, u, rfl⟩ | ⟨-, u, v, -, -, rfl⟩⟩ | ⟨-, rfl⟩
  · exact (h rfl).elim
  all_goals exact this hy

/-- **Once a thread has exited its store is there.** -/
theorem writer_stored {e : X.E} {i k : Nat} (he : X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k .exit) (hx : wnum t < wordsN) : ∃ s n, Stores (κ := κ) X j r t s n := by
  obtain ⟨hl, own, -⟩ := X.all_there he
  obtain ⟨-, h⟩ := writer_event hk hr t he
  have hi : i = lead j + 14 := by
    rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, _, -, h⟩ | ⟨-, _, -, h⟩⟩ | ⟨h, -⟩
    iterate 6 cases h
    rwa [ite_eq_right (by omega)] at h
  have hq := List.getElem?_eq_getElem (show lead j + 13 < (X.all ⟨κ, t⟩).length by omega)
  have hrec := writer_record hk hr t hq fun i' _ _ _ _ hz => own hz
  have key : ∃ n, (X.all ⟨κ, t⟩)[lead j + 13]? = some (stRec (word8 ⟨S, κ⟩ 0 (At.token + 8 * wnum t)) n) := by
    rcases hrec with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, u, v, -, -, h⟩⟩ | ⟨h, -⟩
    · exact (h rfl).elim
    iterate 5 omega
    · exact ⟨_, by rw [hq, h]⟩
    · split at h <;> omega
  obtain ⟨n, hn⟩ := key
  obtain ⟨s, hs⟩ := own (i := lead j + 13) (k' := 0) (j := 0) (z := .acc ⟨word8 ⟨S, κ⟩ 0 (At.token + 8 * wnum t), .write .weak n⟩) (by simp [ownAt, hn, stRec])
  have hw : X.H.Writes s := by unfold Exec.Writes; rw [hs]; simp [acc?, hs, Op.writes, Op.mapR]
  obtain ⟨t', n', h⟩ := writer_write hk hr (.own hs) hw
  have e := h.1
  rw [hs] at e
  obtain ⟨h1, -, -, h2⟩ := Event.own.inj e
  obtain ⟨-, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  exact ⟨s, n', h⟩

/-- **All bytes from `At.token` to `At.sharedInner` are written once the writer has ended**, each with what its source holds, by its one store. -/
theorem writer_covers (hend : ∀ t : Thread ⟨S, κ⟩, ∃ e n k, X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, n) k .exit) {o : Nat} (ho : o < At.sharedInner - At.token) :
    ∃ s v, X.Of κ.val s ∧ (S.init (source j r) o).map Fin.val = some v ∧ LeavesAt X s (none, .heap r (At.token + o)) v ∧ ∃ t n, Stores (κ := κ) X j r t s n := by
  have hs := X.wsetup hk hr
  have hN : At.sharedInner - At.token = 8 * wordsN := by rw [wordsN_eq]; decide
  rw [hN] at ho
  have lt : o / 8 < wordsN := by omega
  have lt' : o / 8 < 78098 * 256 := by rw [wordsN_eq] at lt; omega
  have h1 : (⟨S, κ⟩ : Job).ℓ.nctas = 78098 := hs.nctas
  have h2 : (⟨S, κ⟩ : Job).ℓ.nthreads = 256 := hs.nthreads
  let t : Thread ⟨S, κ⟩ := (⟨o / 8 / 256, by rw [h1]; omega⟩, ⟨o / 8 % 256, by rw [h2]; omega⟩)
  have ht : wnum t = o / 8 := by show 256 * (o / 8 / 256) + o / 8 % 256 = _; omega
  obtain ⟨e, i, k, he⟩ := hend t
  obtain ⟨s, n, h⟩ := writer_stored hk hr t he (by rw [ht]; exact lt)
  have f := stores_facts hk hr t h
  obtain ⟨v, hv, hl⟩ := f.2.2.2.2.2.2.2 (o % 8) (by omega)
  rw [ht] at hv hl
  rw [show 8 * (o / 8) + o % 8 = o by omega] at hv
  rw [show At.token + 8 * (o / 8) + o % 8 = At.token + o by omega] at hl
  exact ⟨s, v, f.1, hv, hl, t, n, h⟩

end Run
end Lachesis.MegaMoeEightGpus
