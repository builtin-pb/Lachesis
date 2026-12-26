import Kernels.MegaMoeEightGpus.Ranks.Ways
import Kernels.MegaMoeEightGpus.Ranks.Word

/-!
# Words to which each of some parties adds its part

`Board`: words used round after round, in one execution of any host's launches; in a round each party adds its amount once, by a releasing atomic, at any address of the word; whoever listens reads it with acquiring loads; and plain stores may set the word anew. `Board.Kept` is what is asked of the events one by one; `Board.Kept.good` turns it and the order of the rounds into `Tally.Good`, so every wait has been told (`Tally.Good.told`). -/

namespace Lachesis.Exec

open Classical Finset

variable {I : Ids} {E Ω : Type} {G : Exec I E} {A : Ω → Type} [∀ ω, Fintype (A ω)]

/-- `a` adds `n` to the word `l`, for all in scope `sc`. -/
def Adds (G : Exec I E) (sc : Scope) (l : List I.Loc) (n : ℕ) (a : E) : Prop := ∃ t r k fp o u v, G.ev a = .own t r k (.acc ⟨fp,
  .rmw (.strong o sc) (.atom (.alu (.add (8 * l.length))) [n] l.length) u v⟩) ∧ (u = none ∨ u = some .ret) ∧ G.fp a = l

/-- What an add leaves. -/
theorem Adds.leaves {sc : Scope} {l : List I.Loc} {n m : ℕ} {a : E} (ha : Adds G sc l n a) (hm : G.rv a = .num m) : G.wv a = .num ((m + n) % 2 ^ (8 * l.length)) := by
  obtain ⟨_, _, _, _, _, _, v, hv, -⟩ := ha
  obtain rfl : v = .num m := by simpa [rv, acc?, hv] using hm
  simp only [wv, hv, acc?, Op.rmw_mapR, Upd.eval, AtomOp.apply, AluOp.apply, Option.getD_some]
  simp [Nat.add_mod]

/-- `r`, acquiring for all in scope `sc`, has read `n` in the word `l`, and is no lone query of an mbarrier. -/
def Hears (G : Exec I E) (sc : Scope) (l : List I.Loc) (n : ℕ) (r : E) : Prop := ∃ t i k fp u, G.ev r = .own t i k (.acc ⟨fp,
  .read (.strong .acquire sc) u (.num n)⟩) ∧ (∀ odd, u ≠ .test (.parity odd)) ∧ G.fp r = l

/-- `r` has read the word `l`, for all in scope `sc`, whatever it found. -/
def Looks (G : Exec I E) (sc : Scope) (l : List I.Loc) (r : E) : Prop := ∃ t i k fp o u v, G.ev r = .own t i k (.acc ⟨fp, .read (.strong o sc) u v⟩) ∧ G.fp r = l

theorem Hears.looks {sc : Scope} {l : List I.Loc} {n : ℕ} {r : E} (h : Hears G sc l n r) : Looks G sc l r := by
  obtain ⟨_, _, _, _, _, h, -, hf⟩ := h; exact ⟨_, _, _, _, _, _, _, h, hf⟩

/-- `z` stores `n` in the word `l`. -/
def Clears (G : Exec I E) (l : List I.Loc) (n : ℕ) (z : E) : Prop := ∃ t i k fp, G.ev z = .own t i k (.acc ⟨fp, .write .weak n⟩) ∧ G.fp z = l

/-- **The words and their uses**: `part ω e s a`, `a` adds party `s`'s `amount` in round `e`; `ear ω e r`, `r` has seen round `e` whole; `look ω e r`, `r` has read the word in round `e`, whatever it found; `wipe ω e z`,
`z` sets the word to what the next round starts from, at the end of round `e`. Whoever has seen a round is known to come after the parts of those who are `sure`. -/
structure Board (G : Exec I E) (Ω : Type) (A : Ω → Type) where
  fp : Ω → List I.Loc
  part (ω : Ω) : ℕ → A ω → E → Prop
  amount (ω : Ω) : ℕ → A ω → ℕ
  sure (ω : Ω) : A ω → Prop
  ear : Ω → ℕ → E → Prop
  look : Ω → ℕ → E → Prop
  wipe : Ω → ℕ → E → Prop
  base : Ω → ℕ → ℕ
  /-- The scope of its adds and waits. -/
  scope : Ω → Scope

namespace Board

variable (B : Board G Ω A)

/-- What a word holds once the parties `S` have added. -/
def sum (ω : Ω) (e : ℕ) (S : Finset (A ω)) : ℕ := (B.base ω e + ∑ s ∈ S, B.amount ω e s) % 2 ^ (8 * (B.fp ω).length)

/-- An add, a wait or a look of round `e`. -/
def Uses (ω : Ω) (e : ℕ) (x : E) : Prop := (∃ s, B.part ω e s x) ∨ B.ear ω e x ∨ B.look ω e x

/-- What is asked of the events, one by one. -/
structure Kept : Prop where
  ne : ∀ ω, B.fp ω ≠ []
  bytes : ∀ ω, ∀ l ∈ B.fp ω, (G.space l).bits = 8
  adds : ∀ {ω e s a}, B.part ω e s a → Adds G (B.scope ω) (B.fp ω) (B.amount ω e s) a ∧ G.rel a
  /-- What it has read is the sum of all, and of no fewer with the sure ones among them. -/
  hears : ∀ {ω e r}, B.ear ω e r → ∃ n, Hears G (B.scope ω) (B.fp ω) n r ∧ ∀ S, (∀ s, B.sure ω s → s ∈ S) → n = B.sum ω e S → S = univ
  looks : ∀ {ω e r}, B.look ω e r → Looks G (B.scope ω) (B.fp ω) r
  surely : ∀ {ω e r}, B.ear ω e r → ∀ s, B.sure ω s → ∃ a, B.part ω e s a ∧ G.Cause a r ∧ ∀ u, G.Prior u a → G.Prior u r
  clears : ∀ {ω e z}, B.wipe ω e z → Clears G (B.fp ω) (B.base ω (e + 1)) z ∧ B.base ω (e + 1) < 2 ^ (8 * (B.fp ω).length)
  /-- Each party adds once a round. -/
  one : ∀ {ω e s a a'}, B.part ω e s a → B.part ω e s a' → a = a'
  own : ∀ {ω e e' s s' a}, B.part ω e s a → B.part ω e' s' a → e = e' ∧ s = s'
  ear_once : ∀ {ω e e' r}, B.ear ω e r ∨ B.look ω e r → B.ear ω e' r ∨ B.look ω e' r → e = e'
  wipe_once : ∀ {ω e e' r}, B.wipe ω e r → B.wipe ω e' r → e = e'
  /-- Nobody else writes the words. -/
  writes : ∀ {ω w l}, l ∈ B.fp ω → G.Writes w → G.In w l → G.IsInit w ∨ (∃ e s, B.part ω e s w) ∨ ∃ e, B.wipe ω e w
  init : ∀ {ω x}, B.Uses ω 0 x → ∀ {w l i}, G.IsInit w → (B.fp ω)[i]? = some l → G.In w l → G.wv w = .num (bits (B.base ω 0) (8 * i) 8)
  /-- Its uses are for all devices, or at one address for the device they are on (`strong_of`). -/
  strong : ∀ {ω e e' x y}, B.Uses ω e x → B.Uses ω e' y → G.MorallyStrong x y

/-- **Two accesses of the same bytes by `.sys` atomics are morally strong at any addresses**, but one thread's own at one; by others, at one address, where each reaches the other. -/
theorem _root_.Lachesis.Exec.strong_of {x y : E} {t t' : I.Th} {r r' : I.Rec} {k k' : ℕ} {l l' : List I.Loc} {o o' : Op Empty .thread} {sc sc' : Scope}
    (ex : G.ev x = .own t r k (.acc ⟨l, o⟩)) (ey : G.ev y = .own t' r' k' (.acc ⟨l', o'⟩)) (hx : o.scope? = some sc) (hy : o'.scope? = some sc') (hf : G.fp x = G.fp y)
    (h : sc = .sys ∧ sc' = .sys ∧ (t = t' → G.address x = G.address y) ∨ G.ScopeIncludes x y ∧ G.ScopeIncludes y x ∧ G.address x = G.address y) :
    G.MorallyStrong x y := by
  have sx : G.scope? x = some sc := by simp [scope?, ex, acc?, hx]
  have sy : G.scope? y = some sc' := by simp [scope?, ey, acc?, hy]
  refine ⟨.inr ?_, by rw [proxy_own ex (by rintro _ _ ⟨⟩; cases hx), proxy_own ey (by rintro _ _ ⟨⟩; cases hy)], fun _ _ => ⟨fun l => by simp only [In, hf], ?_⟩⟩
  · rcases h with ⟨rfl, rfl, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨by simp [ScopeIncludes, sx], by simp [ScopeIncludes, sy]⟩
    · exact ⟨h1, h2⟩
  · rcases h with ⟨rfl, rfl, ha⟩ | ⟨-, -, ha⟩
    · by_cases ht : t = t'
      · exact .inl (ha ht)
      · exact .inr ⟨by simpa [thOf, ex, ey] using ht, sx, sy⟩
    · exact .inl ha

/-- The amount an event adds, by its instruction. -/
def _root_.Lachesis.Exec.adding (G : Exec I E) (a : E) : ℕ := match G.ev a with
  | .own _ _ _ (.acc ⟨_, .rmw _ (.atom _ [n] _) _ _⟩) => n
  | _ => 0

variable (fin : Set.Finite {e | ¬G.IsInit e})

noncomputable def tally : Tally G Ω where
  fp := B.fp
  add ω e := fin.toFinset.filter fun a => ∃ s, B.part ω e s a
  wipe := B.wipe
  wait := B.ear
  look := B.look
  weight := G.adding
  base := B.base
  time := G.InTime
  prior := G.Prior

/-- The add of every party is among `A`. -/
def full (ω : Ω) (e : ℕ) (A : Finset E) : Prop := ∀ s, ∃ a ∈ A, B.part ω e s a

variable {B} (K : B.Kept) {ω : Ω} {e : ℕ}
include K

theorem Kept.not_init {s : A ω} {a : E} (h : B.part ω e s a) : ¬G.IsInit a := by
  obtain ⟨⟨_, _, _, _, _, _, _, hv, -⟩, -⟩ := K.adds h; exact not_init_own hv

theorem Kept.mem_add {a : E} : a ∈ (B.tally fin).add ω e ↔ ∃ s, B.part ω e s a :=
  ⟨fun h => (mem_filter.1 h).2, fun ⟨s, h⟩ => mem_filter.2 ⟨fin.mem_toFinset.2 (K.not_init h), s, h⟩⟩

theorem Kept.wrap_eq : (B.tally fin).wrap ω = 2 ^ (8 * (B.fp ω).length) := by
  rw [Tally.wrap]; exact congrArg _ (width_sum (K.bytes ω))

/-- The parties whose adds are in `A`. -/
theorem Kept.sum_eq {A : Finset E} (hA : A ⊆ (B.tally fin).add ω e) :
    (B.tally fin).sum ω e A = B.sum ω e (univ.filter fun s => ∃ a ∈ A, B.part ω e s a) := by
  have at_ {a} (ha : a ∈ A) := (K.mem_add fin).1 (hA ha)
  rw [Tally.sum, K.wrap_eq fin, Board.sum]
  congr 2
  symm
  refine sum_bij (fun s hs => (mem_filter.1 hs).2.choose) (fun s hs => (mem_filter.1 hs).2.choose_spec.1) (fun s hs s' hs' he => ?_) (fun a ha => ?_) (fun s hs => ?_)
  · have h1 := (mem_filter.1 hs).2.choose_spec.2
    have h2 := (mem_filter.1 hs').2.choose_spec.2
    rw [he] at h1; exact (K.own h1 h2).2
  · obtain ⟨s, hs⟩ := at_ ha
    have hm : s ∈ univ.filter fun s => ∃ a ∈ A, B.part ω e s a := mem_filter.2 ⟨mem_univ _, a, ha, hs⟩
    exact ⟨s, hm, K.one (mem_filter.1 hm).2.choose_spec.2 hs⟩
  · obtain ⟨⟨_, _, _, _, _, _, _, hv, -⟩, -⟩ := K.adds (mem_filter.1 hs).2.choose_spec.2
    simp [tally, adding, hv]

theorem Kept.whole_sum (hf : B.full ω e ((B.tally fin).add ω e)) : (B.tally fin).sum ω e ((B.tally fin).add ω e) = B.sum ω e univ := by
  rw [K.sum_eq fin subset_rfl]
  congr 1; ext s
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => hf s⟩

theorem Kept.read_ev {x : E} (h : B.ear ω e x ∨ B.look ω e x) : Looks G (B.scope ω) (B.fp ω) x := h.elim (fun h => let ⟨_, h, _⟩ := K.hears h; h.looks) K.looks

theorem Kept.uses_ev {x : E} (h : B.Uses ω e x) : G.fp x = B.fp ω ∧ G.proxy x = .generic ∧ ∃ t r k fp o, G.ev x = .own t r k (.acc ⟨fp, o⟩) ∧ o.reads := by
  rcases h with ⟨s, h⟩ | h
  · obtain ⟨⟨_, _, _, _, _, u, _, hv, hu, hf⟩, -⟩ := K.adds h
    exact ⟨hf, proxy_own hv, _, _, _, _, _, hv, by rcases hu with rfl | rfl <;> rfl⟩
  · obtain ⟨_, _, _, _, _, u, _, hv, hf⟩ := K.read_ev h
    exact ⟨hf, proxy_own hv, _, _, _, _, _, hv, rfl⟩

/-- What a wait has been told of, it has seen, and what came before the add comes before it. -/
theorem Kept.edge {s : A ω} {a r : E} (ha : B.part ω e s a) (hr : B.ear ω e r) (h : Relayed G a r) : G.Obs a r ∧ G.BaseEdge a r := by
  have ms := K.strong (e' := e) (.inl ⟨s, ha⟩) (.inr (.inl hr))
  have ho : G.Obs a r := .inr ⟨h, ms⟩
  obtain ⟨⟨_, _, _, _, _, _, _, ea, -⟩, hq⟩ := K.adds ha
  obtain ⟨_, ⟨_, _, _, _, u, er, hu, -⟩, -⟩ := K.hears hr
  refine ⟨ho, told_edge ho (hq) ⟨_, by simp only [acc?, er]; rfl, rfl, fun hq => by cases u with | ret => cases hq | wait => rfl | test c => cases c <;> first | exact (hu _ rfl).elim | cases hq⟩ (by simp [acq, er, acc?, Op.acq]) ms ?_
    (not_restrictedFence_acc ea) (not_restrictedFence_acc er)⟩
  rintro rfl
  rw [ea] at er; cases (Event.own.inj er).2.2.2

/-- What a wait that has been told knows of each party. -/
theorem Kept.of_told {R : Tally G Ω} {r : E} (hr : B.ear ω e r) (ht : R.Told B.full ω e r) (s : A ω) :
    ∃ a, B.part ω e s a ∧ G.Obs a r ∧ G.BaseEdge a r ∧ G.InTime a r := by
  obtain ⟨a, haA, ha⟩ := ht.1 s
  have h := ht.2 a haA
  exact ⟨a, ha, (K.edge ha hr h).1, (K.edge ha hr h).2, Relation.TransGen.mono (fun _ _ q => .inr (.inl (.inr q.1.1))) _ _ h⟩

omit K in
/-- A read whose bytes all come from initial values that make up `b` returns `b`. -/
theorem _root_.Lachesis.Exec.Admitted.reads_initial (h : G.Admitted) {x : E} {b : ℕ} (hr : G.Reads x) (bytes : ∀ l ∈ G.fp x, (G.space l).bits = 8)
    (from_ : ∀ l ∈ G.fp x, ∃ w, G.IsInit w ∧ G.rf w l x) (val : ∀ i l w, (G.fp x)[i]? = some l → G.IsInit w → G.In w l → G.wv w = .num (bits b (8 * i) 8)) :
    G.rv x = .num (b % 2 ^ (8 * (G.fp x).length)) := by
  have src {w l} (hrf : G.rf w l x) : ∃ i, (G.fp x)[i]? = some l ∧ G.IsInit w ∧ G.fp w = [l] ∧ G.wv w = .num (bits b (8 * i) 8) := by
    obtain ⟨-, -, hwl, hxl⟩ := h.wf.rf_wf w l x hrf
    obtain ⟨w', hi, hrf'⟩ := from_ l hxl
    obtain rfl := h.wf.rf_unique _ _ _ _ hrf hrf'
    obtain ⟨i, hi', hli⟩ := List.getElem_of_mem hxl
    have hl : (G.fp x)[i]? = some l := by rw [List.getElem?_eq_getElem hi', hli]
    refine ⟨i, hl, hi, ?_, val i l w hl hi hwl⟩
    obtain ⟨l', v, hv⟩ := hi
    obtain rfl : l = l' := by simpa [In, Exec.fp, hv] using hwl
    simp [Exec.fp, hv]
  rcases h.wf.rv_wf x hr with ⟨ho, w, l, hrf, hv⟩ | ⟨⟨n, hn, hlt⟩, parts⟩
  · obtain ⟨i, -, -, -, hw⟩ := src hrf
    rw [hv, hw] at ho; cases ho
  rw [hn]; congr 1
  rw [width_sum bytes] at hlt
  refine num_eq_of_parts (k := 8) hlt (Nat.mod_lt _ (Nat.two_pow_pos _)) fun i hi => ?_
  have hl : (G.fp x)[i]? = some (G.fp x)[i] := List.getElem?_eq_getElem hi
  have hm : (G.fp x)[i] ∈ G.fp x := List.getElem_mem hi
  obtain ⟨w, -, hrf⟩ := from_ _ hm
  obtain ⟨i', hl', hini, hwf, hw⟩ := src hrf
  have := (parts w _ hrf).2 i 0 (bits b (8 * i') 8) hl (by rw [hwf]; rfl) (by rw [hw, bytes _ hm]; simp [Val.part, bits])
  rw [bytes _ hm, hn, Val.part, Option.some.injEq] at this
  rw [this, bits_mod_eq hi]
  have hwl : G.In w (G.fp x)[i] := by simp [In, hwf]
  have h1 := val i _ w hl hini hwl
  rw [hw] at h1; exact Val.num.inj h1
where
  bits_mod_eq {n k i : ℕ} (hi : i < k) : bits (n % 2 ^ (8 * k)) (8 * i) 8 = bits n (8 * i) 8 := by
    simp only [bits]
    rw [show 8 * k = 8 * i + 8 * (k - i) by omega, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- **The rounds of the words**, from what the events are and from the order of the rounds. -/
theorem Kept.good (h : G.Admitted) (irrefl : ∀ x, ¬G.InTime x x)
    (order : ∀ ω n m x y, (B.tally fin).Use ω n x → (B.tally fin).Use ω m y → n < m → (B.tally fin).Heard B.full y →
      (B.tally fin).Heard B.full x ∧ (G.Cause x y ∨ ¬G.Writes x ∧ G.InTime x y))
    (next : ∀ ω e x, B.Uses ω (e + 1) x → (B.tally fin).Heard B.full x → (∃ z, B.wipe ω e z) ∨
      B.full ω e ((B.tally fin).add ω e) ∧ Nonempty (A ω) ∧ B.base ω (e + 1) % 2 ^ (8 * (B.fp ω).length) = B.sum ω e univ) :
    (B.tally fin).Good B.full where
  trans := .trans
  irrefl := irrefl
  reads_from hr := .single (.inr (.inl (.inr ⟨_, hr⟩)))
  prior_time := Prior.later
  ne := K.ne
  bits ω := ⟨8, K.bytes ω⟩
  writes ω w l hl hw hwl := (K.writes hl hw hwl).imp_right (.imp_left fun ⟨e, s, hs⟩ => ⟨e, (K.mem_add fin).2 ⟨s, hs⟩⟩)
  adds ω e a ha := by
    obtain ⟨s, ha⟩ := (K.mem_add fin).1 ha
    have hx := (K.adds ha).1
    obtain ⟨_, _, _, _, _, _, _, hv, -, hf⟩ := id hx
    refine ⟨by simp [Writes, acc?, hv, Op.writes], hf, not_init_own hv, fun n hn => ?_⟩
    rw [K.wrap_eq fin, hx.leaves hn]
    simp [tally, adding, hv]
  reads ω e x hx := by
    obtain ⟨hf, -, _, _, _, _, o, hv, hr⟩ := K.uses_ev (x := x) (ω := ω) (e := e) (hx.imp_left (K.mem_add fin).1)
    exact ⟨by simpa [Reads, acc?, hv] using hr, hf⟩
  atomic ω e e' x y hx hy := .inl (K.strong (hx.imp_left (K.mem_add fin).1) (hy.imp_left (K.mem_add fin).1))
  wipes ω e z hz := by
    obtain ⟨⟨_, _, _, _, hv, hf⟩, hb⟩ := K.clears hz
    refine ⟨by simp [Writes, acc?, hv, Op.writes], by simp [Reads, acc?, hv, Op.reads], hf, not_init_own hv, ?_⟩
    rw [K.wrap_eq fin]
    show G.wv z = .num (B.base ω (e + 1) % 2 ^ (8 * (B.fp ω).length))
    rw [Nat.mod_eq_of_lt hb]; simp [wv, acc?, hv]
  first ω x hx hs := by
    obtain ⟨hf, -, _, _, _, _, o, hv, hr⟩ := K.uses_ev (x := x) (ω := ω) (e := 0) (hx.imp_left (K.mem_add fin).1)
    rw [K.wrap_eq fin]
    have := h.reads_initial (x := x) (b := B.base ω 0) (by simpa [Reads, acc?, hv] using hr) (by rw [hf]; exact K.bytes ω) (by rw [hf]; exact hs)
      (fun i l w hl hw hwl => K.init (hx.imp_left (K.mem_add fin).1) hw (by rwa [← hf]) hwl)
    rwa [hf] at this
  waits ω e r hr := by
    obtain ⟨_, _, _, _, _, _, _, hv, -⟩ := K.read_ev hr
    simp [Writes, acc?, hv, Op.writes]
  tight ω e r hr hh A hA known hv := by
    obtain ⟨n, ⟨_, _, _, _, _, hv', -⟩, whole⟩ := K.hears hr
    have hn : n = B.sum ω e (univ.filter fun s => ∃ a ∈ A, B.part ω e s a) := by
      rw [← K.sum_eq fin hA]
      simpa [rv, acc?, hv'] using hv
    have hsure : ∀ s, B.sure ω s → s ∈ univ.filter fun s => ∃ a ∈ A, B.part ω e s a := fun s hs => by
      obtain ⟨a, ha, hc, hl⟩ := K.surely hr s hs
      exact mem_filter.2 ⟨mem_univ _, a, known a ((K.mem_add fin).2 ⟨s, ha⟩) hc fun ω' e' r' hr' hl' => hh ω' e' r' hr' (hl r' hl'), ha⟩
    have all := fun s => (mem_filter.1 ((whole _ hsure hn).symm ▸ mem_univ s : s ∈ univ.filter fun s => ∃ a ∈ A, B.part ω e s a)).2
    refine ⟨fun s => ?_, hA.antisymm fun a ha => ?_⟩
    · obtain ⟨a, ha, hs⟩ := all s; exact ⟨a, hA ha, hs⟩
    · obtain ⟨s, hs⟩ := (K.mem_add fin).1 ha
      obtain ⟨a', ha', hs'⟩ := all s
      exact K.one hs hs' ▸ ha'
  once ω n m x hn hm := by
    have cases_ {n} (h : (B.tally fin).Use ω n x) : (∃ e s, n = 2 * e ∧ B.part ω e s x) ∨ (∃ e, n = 2 * e ∧ (B.ear ω e x ∨ B.look ω e x)) ∨ ∃ e, n = 2 * e + 1 ∧ B.wipe ω e x := by
      rcases h with ⟨e, rfl, ha | hr⟩ | ⟨e, rfl, hz⟩
      · obtain ⟨s, hs⟩ := (K.mem_add fin).1 ha; exact .inl ⟨e, s, rfl, hs⟩
      · exact .inr (.inl ⟨e, rfl, hr⟩)
      · exact .inr (.inr ⟨e, rfl, hz⟩)
    have pe {e s e'} (h1 : B.part ω e s x) (h2 : B.ear ω e' x ∨ B.look ω e' x) : False := by
      obtain ⟨⟨_, _, _, _, _, _, _, e1, -⟩, -⟩ := K.adds h1
      obtain ⟨_, _, _, _, _, _, _, e2, -⟩ := K.read_ev h2
      rw [e1] at e2; cases (Event.own.inj e2).2.2.2
    have pw {e s e'} (h1 : B.part ω e s x) (h2 : B.wipe ω e' x) : False := by
      obtain ⟨⟨_, _, _, _, _, _, _, e1, -⟩, -⟩ := K.adds h1
      obtain ⟨⟨_, _, _, _, e2, -⟩, -⟩ := K.clears h2
      rw [e1] at e2; cases (Event.own.inj e2).2.2.2
    have ew {e e'} (h1 : B.ear ω e x ∨ B.look ω e x) (h2 : B.wipe ω e' x) : False := by
      obtain ⟨_, _, _, _, _, _, _, e1, -⟩ := K.read_ev h1
      obtain ⟨⟨_, _, _, _, e2, -⟩, -⟩ := K.clears h2
      rw [e1] at e2; cases (Event.own.inj e2).2.2.2
    rcases cases_ hn with ⟨e, s, rfl, h1⟩ | ⟨e, rfl, h1⟩ | ⟨e, rfl, h1⟩ <;> rcases cases_ hm with ⟨e', s', rfl, h2⟩ | ⟨e', rfl, h2⟩ | ⟨e', rfl, h2⟩
    · rw [(K.own h1 h2).1]
    · exact (pe h1 h2).elim
    · exact (pw h1 h2).elim
    · exact (pe h2 h1).elim
    · rw [K.ear_once h1 h2]
    · exact (ew h1 h2).elim
    · exact (pw h2 h1).elim
    · exact (ew h2 h1).elim
    · rw [K.wipe_once h1 h2]
  order := order
  next ω e x hx hh := by
    refine (next ω e x (hx.imp_left (K.mem_add fin).1) hh).imp_right fun ⟨hf, ⟨s⟩, hb⟩ => ?_
    obtain ⟨a, ha, -⟩ := hf s
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [K.wrap_eq fin, K.whole_sum fin hf]; exact hb

/-- **Once all of a round's parties have added, the word's last writes hold their sum**, if nobody has come later: whoever waits for the round is answered. -/
theorem Kept.settled (h : G.Admitted) (g : (B.tally fin).Good B.full) (all : ∀ s, ∃ a, B.part ω e s a) (some_ : Nonempty (A ω))
    (none : ∀ n x, (B.tally fin).Use ω n x → G.Writes x → n ≤ 2 * e) {v : Val}
    (hv : G.Returns (fun w l => l ∈ B.fp ω ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') (B.fp ω) v) : v = .num (B.sum ω e univ) := by
  have there {s a} (ha : B.part ω e s a) := (K.mem_add fin).2 ⟨s, ha⟩
  obtain ⟨s⟩ := some_
  obtain ⟨a, ha⟩ := all s
  rw [g.final h fin ⟨a, there ha⟩ none hv, K.whole_sum fin fun s => ?_]
  obtain ⟨a, ha⟩ := all s
  exact ⟨a, there ha, ha⟩

end Board

end Lachesis.Exec
