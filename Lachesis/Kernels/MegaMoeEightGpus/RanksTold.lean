import Kernels.MegaMoeEightGpus.RanksIs

/-!
# What eight ranks are told

What follows from `Run.Lone`, in every call: who has seen a sum knows the true number of rows for that expert (`Lone.total`), who has seen a rank's word at 0 comes after all that the rank did for it (`Lone.back`), and what a rank's writer stored is seen by whoever has heard the rank announce (`Lone.tokens`, `Lone.tokens_copy`). With what a launch shows of the counts and of the slots (`Posted`): what is read there is what the sender wrote for this call (`Posted.count`, `Posted.slot`). And no two uses of any of these words race, across calls either (`Lone.no_race`, `Posted.no_race`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec Finset

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C}

/-- **Whoever has seen eight announcements at 491, 512, 2721 or 2743 has read how many rows all ranks send to that expert**, and after every rank's announcement. -/
theorem Lone.total (L : X.Lone) {j : Nat} {d : Fin 8} {e : Fin 48} {p : X.E} (hp : X.ranks.poll j d e p) :
    X.H.rv p = .num (2 ^ 35 + ∑ s : Fin 8, C.sent j s d e) ∧ ∀ s, ∃ a, X.ranks.announce j s d e a ∧ X.H.Obs a p ∧ X.H.BaseEdge a p := by
  obtain ⟨h1, h2⟩ := Ranks.told L.kept X.ha L.good hp
  refine ⟨h1.trans ?_, h2⟩
  have h3 : ∑ s : Fin 8, C.sent j s d e ≤ 8 * 12288 := by simpa using sum_le_card_nsmul univ (fun s : Fin 8 => C.sent j s d e) 12288 fun s _ => X.sent_le j s d e
  show Val.num ((∑ s : Fin 8, (2 ^ 32 + C.sent j s d e)) % 2 ^ (8 * (words (.total d e)).length)) = _
  rw [show (words (.total d e)).length = 8 from word_length, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine congrArg Val.num ?_
  generalize ∑ s : Fin 8, C.sent j s d e = F at *
  omega

/-- **Whoever has read 0 at 5857 comes after the rank's 5799.** -/
theorem Lone.back (L : X.Lone) {j : Nat} {d s : Fin 8} {r : X.E} (hr : X.ranks.fetch j d s r) : ∃ b, X.ranks.done j s d b ∧ X.H.Obs b r ∧ X.H.BaseEdge b r :=
  Ranks.fetched L.kept X.ha L.good hr

/-- **Whoever has passed the ranks' barrier comes after every rank's signal.** -/
theorem Lone.passed (L : X.Lone) {j : Nat} {d s : Fin 8} {r : X.E} (hr : X.ranks.wait j d r) : ∃ b, X.ranks.leave j s d b ∧ X.H.Obs b r ∧ X.H.BaseEdge b r := by
  have h := call_turn (C := C) j
  have := Ranks.passed L.kept X.ha L.good (p := C.turn j) (e := j / 2) (d := d) (s := s) (r := r)
  rw [show X.ranks.call (C.turn j) (j / 2) = j from h] at this
  exact this hr

/-! ## What comes before a fence and a signal is before what hears it -/

/-- What reaches a `fence.proxy.alias` comes before every generic access that this reaches, at any address. -/
theorem past_alias {x f y : X.E} (h : X.H.BaseCause x f) (hf : ∃ t r k, X.H.ev f = .own t r k (.fence .aliased)) (p : X.H.BasePath f y) (px : X.H.proxy x = .generic) (py : X.H.proxy y = .generic) (ne : x ≠ y) : X.H.Cause x y :=
  .inl ⟨ne, .inr ⟨f, h, .inl px, .inl ⟨py, .inr ⟨f, .inl hf, .refl, p.along x⟩⟩⟩⟩

/-- And before a copy's accesses past a `fence.proxy.async` of the block that the copy acts for. -/
theorem past_alias_copy {x f g y : X.E} (h : X.H.BaseCause x f) (hf : ∃ t r k, X.H.ev f = .own t r k (.fence .aliased)) (p : X.H.BasePath f g) (hg : X.H.ProxyFence g g y) (q : X.H.BasePath g y) (px : X.H.proxy x = .generic) (ne : x ≠ y) : X.H.Cause x y :=
  .inl ⟨ne, .inr ⟨f, h, .inl px, .inr ⟨g, g, hg, .inr ⟨f, .inl hf, .refl, p.along x⟩, .refl, q.along x⟩⟩⟩

/-- **An announcement comes after its thread's `griddepcontrol.wait` and, behind that, a `fence.proxy.alias`**: 279, and 356, 393 or 430. -/
def Fenced (X : Run S C) : Prop := ∀ {j} {s d : Fin 8} {e a}, X.ranks.announce j s d e a → ∃ w f, ∃ t : Threads S, ∃ q k q' k', X.H.ev w = .own t q k (.asyncWait .grid) ∧ X.H.ev f = .own t q' k' (.fence .aliased) ∧ X.H.po w f ∧ X.H.po f a

theorem Fenced.heard (F : X.Fenced) {j : Nat} {s d : Fin 8} {e : Fin 48} {x a : X.E} (ha : X.ranks.announce j s d e a) (hx : X.Of (writer j s) x) :
    ∃ f, X.H.BaseCause x f ∧ (∃ t r k, X.H.ev f = .own t r k (.fence .aliased)) ∧ X.H.BasePath f a := by
  obtain ⟨w, f, t, q, k, q', k', hw, hf, h1, h2⟩ := F ha
  obtain ⟨t', ht', ⟨q2, k2, b, ea⟩, tc⟩ := ha.1
  have ht : t = t' := by
    obtain ⟨_, _, _, _, _, _, _, e1, e2, -⟩ := h2
    rw [hf] at e1; rw [ea] at e2
    obtain ⟨rfl, -⟩ := Event.own.inj e1
    exact (Event.own.inj e2).1.symm
  subst ht
  have p1 : X.H.tcgen05 w = false := by simp [tcgen05, hw]
  have p2 : X.H.tcgen05 f = false := by simp [tcgen05, hf]
  exact ⟨f, (after_grid hw ht' s.isLt hx).reach (CausalPo.ordinary h1 p1 p2).base.to_reflTransGen, ⟨_, _, _, hf⟩, (CausalPo.ordinary h2 p2 tc).base⟩

/-- **What a rank's writer stored for this call is seen by whoever has read a sum in which the rank's part is**: past 491, 512, 2721 or 2743, by every generic access, -/
theorem Lone.tokens (L : X.Lone) (F : X.Fenced) {j : Nat} {s d : Fin 8} {e : Fin 48} {x p y : X.E} (hx : X.Of (writer j s) x) (gx : X.H.proxy x = .generic) (hp : X.ranks.poll j d e p) (h : X.H.BasePath p y) (gy : X.H.proxy y = .generic) (ne : x ≠ y) : X.H.Cause x y := by
  obtain ⟨a, ha, -, he⟩ := (L.total hp).2 s
  obtain ⟨f, h1, h2, h3⟩ := F.heard ha hx
  exact past_alias h1 h2 (h3.trans (.head he h)) gx gy ne

/-- and by every copy past the block's `fence.proxy.async` (531). -/
theorem Lone.tokens_copy (L : X.Lone) (F : X.Fenced) {j : Nat} {s d : Fin 8} {e : Fin 48} {x p g y : X.E} (hx : X.Of (writer j s) x) (gx : X.H.proxy x = .generic) (hp : X.ranks.poll j d e p) (h : X.H.BasePath p g) (hg : X.H.ProxyFence g g y) (q : X.H.BasePath g y) (ne : x ≠ y) : X.H.Cause x y := by
  obtain ⟨a, ha, -, he⟩ := (L.total hp).2 s
  obtain ⟨f, h1, h2, h3⟩ := F.heard ha hx
  exact past_alias_copy h1 h2 (h3.trans (.head he h)) hg q gx ne

/-- **What rank `s` stored into rank `d`'s results, up to a `fence.proxy.alias` before its 5799 (5789), is seen by whoever has read 0 at 5857**: by every generic access past it, -/
theorem Lone.results (L : X.Lone) {j : Nat} {s d : Fin 8} {x f r y : X.E} (hx : X.H.BaseCause x f) (hf : ∃ t r k, X.H.ev f = .own t r k (.fence .aliased)) (hb : ∀ {b}, X.ranks.done j s d b → X.H.BasePath f b) (gx : X.H.proxy x = .generic)
    (hr : X.ranks.fetch j d s r) (h : X.H.BasePath r y) (gy : X.H.proxy y = .generic) (ne : x ≠ y) : X.H.Cause x y := by
  obtain ⟨b, h1, -, he⟩ := L.back hr
  exact past_alias hx hf ((hb h1).trans (.head he h)) gx gy ne

/-- **What reaches a rank's signal to rank `r` at the barrier (1072), a copy's work too, is seen by all that rank `r` does in later calls**, its writer's stores into the rows that others have fetched among them. -/
theorem Lone.over (L : X.Lone) {i j n : Nat} {s r : Fin 8} {x a y : X.E} (ha : X.ranks.leave j s r a) (hx : X.H.BaseCause x a) (tx : X.H.proxy x ≠ .texture)
    (hy : X.Of n y) (hn : callOf n = i ∧ rankOf n = r) (h : j < i) (ns : ¬X.H.IsStart y) (py : X.H.Plain y) (ty : X.H.proxy y ≠ .tensormap) (ne : x ≠ y) : X.H.ProxyPreserved x y := by
  have hj := kernel_call (j := j) r.isLt
  have he : Earlier (kernel j r) n := ⟨by omega, by omega⟩
  obtain ⟨b, hb⟩ := L.ended (j := j) (r := r) (hy.there he) fun t ht => Run.ended (t := t) hy (by rw [ht]; exact he)
  obtain ⟨a', ha', -, e⟩ := L.passed (s := s) hb
  obtain rfl := L.left ha ha'
  obtain ⟨w, t, hw, ht, l⟩ := past_start hy (by omega) ns
  obtain ⟨f, h1, h2, h3⟩ := (X.come hb.1.of _ rfl hw (by rw [ht]; exact he.1) (by rw [ht]; exact he.2)).1.first
  have hs : X.H.IsStart w := ⟨t, _, _, hw⟩
  have p : X.H.BaseCause x f := (hx.trans (.single (e x))).trans (.single (h2.edge h1 x))
  refine ⟨ne, .inr ⟨f, p, .inr (.inr (.inl ?_)), .inr ⟨w, w, ⟨l.origin, by rw [hw]; exact ⟨rfl, ty⟩⟩, .inr ⟨w, .inr hs, along_of h3 x, .refl⟩, .refl, (l.path hs.awaits.plain py).along x⟩⟩⟩
  rw [ite_eq_right tx]; exact h1

/-! ## Nobody waits for what is there

At a stall `X.H` is the execution of what is done, and a waiting read fails on the last writes of its bytes (`Exec.Blocked`). These say that a wait for one of the ranks' words does not, once the others have done their part. -/

/-- What the last writes of the bytes `fp` hold. -/
def Holding (X : Run S C) (fp : List Loc) (v : Val) : Prop := X.H.Returns (fun w l => l ∈ fp ∧ X.H.Writes w ∧ X.H.In w l ∧ ∀ w', X.H.Writes w' → X.H.In w' l → ¬X.H.co w w') fp v

/-- **While a rank has not left a call nobody is in a later one.** -/
theorem Lone.nobody_ahead (L : X.Lone) {i j : Nat} {d r : Fin 8} {y : X.E} (here : ∀ s a, ¬X.ranks.leave j d s a) (h : j < i) : ¬X.Act i r y := fun hy => by
  obtain ⟨a, ha, -⟩ := Ranks.past L.kept L.alone hy h (Ranks.heard L.kept X.ha L.good y) d
  exact here _ _ ha

/-- All eight announcements are there: 491, 512, 2721 and 2743 are answered. -/
theorem Lone.sum_there (L : X.Lone) {j : Nat} {d : Fin 8} {e : Fin 48} (all : ∀ s, ∃ a, X.ranks.announce j s d e a) (here : ∀ s a, ¬X.ranks.leave j d s a) (clean : ∀ z, ¬X.ranks.clear j d e z) {v : Val} (hv : X.Holding (words (.total d e)) v) :
    ∃ n, v = .num n ∧ n / 2 ^ 32 = 8 := by
  have := L.kept.settled X.fin X.ha L.good (ω := .total d e) (e := j) all ⟨(0 : Fin 8)⟩ (fun n x hx _ => ?_) hv
  · refine ⟨_, this, ?_⟩
    have h3 : ∑ s : Fin 8, C.sent j s d e ≤ 8 * 12288 := by simpa using sum_le_card_nsmul univ (fun s : Fin 8 => C.sent j s d e) 12288 fun s _ => X.sent_le j s d e
    show (0 + ∑ s : Fin 8, (2 ^ 32 + C.sent j s d e)) % 2 ^ (8 * (words (.total d e)).length) / 2 ^ 32 = 8
    rw [show (words (.total d e)).length = 8 from word_length, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    generalize ∑ s : Fin 8, C.sent j s d e = F at *
    omega
  · by_contra hn
    rcases hx with ⟨i, rfl, hx⟩ | ⟨i, rfl, hx⟩
    · obtain ⟨r, hr⟩ : ∃ r : Fin 8, X.Act i r x := by
        rcases hx with hx | hx | hx
        · obtain ⟨s, hs⟩ := (L.kept.mem_add X.fin).1 hx; exact ⟨s, hs.1⟩
        exacts [⟨d, hx.1⟩, ⟨d, hx.1⟩]
      exact L.nobody_ahead here (by omega) hr
    · rcases Nat.lt_or_ge j i with h | h
      · exact L.nobody_ahead here h (r := d) hx.1
      · obtain rfl : i = j := by omega
        exact clean _ hx

/-- All eight signals are there, and the rank is not in the next call: 1082 is answered. -/
theorem Lone.barrier_there (L : X.Lone) {j : Nat} {d : Fin 8} (all : ∀ s, ∃ a, X.ranks.leave j s d a) (still : ∀ y, ¬X.Act (j + 1) d y) {v : Val} (hv : X.Holding (words (.signal d (C.turn j))) v) : v = .num (if C.up j then 8 else 0) := by
  have hj := call_turn (C := C) j
  refine (L.kept.settled X.fin X.ha L.good (ω := .signal d (C.turn j)) (e := j / 2) (fun s => by obtain ⟨a, ha⟩ := all s; exact ⟨a, by show X.ranks.leave (2 * (j / 2) + ((C.turn j).val + C.before) % 2) s d a; rwa [hj]⟩) ⟨(0 : Fin 8)⟩ (fun n x hx _ => ?_) hv).trans ?_
  · by_contra hn
    rcases hx with ⟨i, rfl, hx⟩ | ⟨i, rfl, hx⟩
    · have hi : j + 1 < 2 * i + ((C.turn j).val + C.before) % 2 := by omega
      obtain ⟨r, hr⟩ : ∃ r : Fin 8, X.Act (2 * i + ((C.turn j).val + C.before) % 2) r x := by
        rcases hx with hx | hx | hx
        · obtain ⟨s, hs⟩ := (L.kept.mem_add X.fin).1 hx; exact ⟨s, hs.1⟩
        exacts [⟨d, hx.1⟩, ⟨d, hx.1⟩]
      exact L.nobody_ahead (j := j + 1) (d := d) (fun s a h => still _ h.1) hi hr
    · exact hx.elim
  · show Val.num (((if C.up (2 * (j / 2) + ((C.turn j).val + C.before) % 2) then 0 else 8) + ∑ _s : Fin 8, if C.up (2 * (j / 2) + ((C.turn j).val + C.before) % 2) then 1 else 2 ^ 32 - 1) % 2 ^ (8 * (words (.signal d (C.turn j))).length)) = _
    rw [show (words (.signal d (C.turn j))).length = 4 from word_length, hj, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    by_cases h : C.up j <;> simp [h]

/-! ## No race -/

/-- An event does not race with itself. -/
theorem no_race_of {l : Loc} (h : ∀ {x y : X.E}, ¬X.H.IsInit x → ¬X.H.IsInit y → X.H.IsMemOp x → X.H.IsMemOp y → X.H.In x l → X.H.In y l → X.H.Writes x ∨ X.H.Writes y → x ≠ y → X.H.Cause x y ∨ X.H.Cause y x ∨ X.H.AtomicWith x y ∨ X.H.SameWrite x y)
    (own : ∀ {x : X.E}, ¬X.H.IsInit x → X.H.IsMemOp x → X.H.In x l → X.H.IsThread x) : ¬X.H.RaceAt l := by
  rintro ⟨x, y, hw, my, ix, iy, lx, ly, -, na, nc, nc', ns⟩
  by_cases e : x = y
  · subst e
    obtain ⟨t, q, k, z, ex⟩ := own ix (.inr hw) lx
    exact na (.inl ⟨.inl ⟨t, q, k, z, q, k, z, ex, ex⟩, rfl, fun _ _ => ⟨fun _ => .rfl, .inl rfl⟩⟩)
  · rcases h ix iy (.inr hw) my lx ly (.inl hw) e with h | h | h | h
    exacts [nc h, nc' h, na h, ns h]

/-- **No race at the sums, the words for the results and the barrier's**, whatever the call of either access. -/
theorem Lone.no_race (L : X.Lone) (R : Lone.Reads X) {ω : Ranks.Word 8 (Fin 48) (Fin 2)} {l : Loc} (hl : l ∈ words ω) : ¬X.H.RaceAt l := by
  have use {x : X.E} (hi : ¬X.H.IsInit x) (hm : X.H.IsMemOp x) (hx : X.H.In x l) : ∃ m, (X.ranks.board.tally X.fin).Use ω m x := by
    obtain ⟨n, hn⟩ := of_some hi
    obtain ⟨j, r, -, hu⟩ : ∃ j, ∃ r : Fin 8, n = kernel j r ∧ X.ranks.Used j r ω x := by
      by_cases hw : X.H.Writes x
      exacts [L.sites hn hw hl hx, R hn (hm.resolve_right hw) hw hl hx]
    have mk {e} (h : X.ranks.board.Uses ω e x) : ∃ m, (X.ranks.board.tally X.fin).Use ω m x := ⟨2 * e, .inl ⟨e, rfl, h.imp_left (L.kept.mem_add X.fin).2⟩⟩
    cases ω with
    | total d q =>
      rcases hu with h | ⟨rfl, h | h | h⟩
      exacts [mk (.inl ⟨r, h⟩), mk (.inr (.inl h)), mk (.inr (.inr h)), ⟨2 * j + 1, .inr ⟨j, rfl, h⟩⟩]
    | ready d s =>
      rcases hu with ⟨rfl, h⟩ | ⟨rfl, h | h | h⟩
      exacts [mk (.inl ⟨true, h⟩), mk (.inl ⟨false, h⟩), mk (.inr (.inl h)), mk (.inr (.inr h))]
    | signal d p =>
      rcases hu with ⟨⟨e, rfl⟩, h | ⟨rfl, h | h⟩⟩
      exacts [mk (.inl ⟨r, h⟩), mk (.inr (.inl h)), mk (.inr (.inr h))]
  refine no_race_of (fun ix iy mx my lx ly _ _ => ?_) fun {x} ix mx lx => ?_
  · obtain ⟨m, h1⟩ := use ix mx lx
    obtain ⟨m', h2⟩ := use iy my ly
    exact Ranks.apart L.kept L.alone X.ha L.good h1 h2
  · obtain ⟨m, ⟨e, -, h⟩ | ⟨e, -, h⟩⟩ := use ix mx lx
    · obtain ⟨-, -, t, r, k, _, _, h, -⟩ := L.kept.uses_ev (e := e) (h.imp_left (L.kept.mem_add X.fin).1)
      exact ⟨t, r, k, _, h⟩
    · obtain ⟨⟨t, r, k, _, h, -⟩, -⟩ := L.kept.clears h
      exact ⟨t, r, k, _, h⟩

/-! ## The counts and the slots -/

/-- Words that one rank stores in another's buffer: `n` bytes at `off κ` of rank `to κ`'s, by rank `from κ`, a number that `val κ j` allows. -/
structure Post (κ : Type) where
  from_ : κ → Fin 8
  to_ : κ → Fin 8
  off : κ → Nat
  n : Nat
  used : κ → Nat → Prop
  val : κ → Nat → Nat → Prop

variable {κ : Type}

/-- **Who writes, reads and clears them**, by what they do to the word. -/
def letters (X : Run S C) (P : Post κ) : Letters X.E (ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host) 8 κ where
  fp w := wordAt (P.to_ w) (P.off w) P.n
  from_ := P.from_
  to_ := P.to_
  used := P.used
  put w j a := X.Act j (P.from_ w) a ∧ ∃ v, P.val w j v ∧ Puts X.H (wordAt (P.to_ w) (P.off w) P.n) v a
  read w j r := X.Act j (P.to_ w) r ∧ Looks X.H .sys (wordAt (P.to_ w) (P.off w) P.n) r
  clear w j z := X.Act j (P.to_ w) z ∧ Clears X.H (wordAt (P.to_ w) (P.off w) P.n) 0 z

/-- **How many rows rank `q` sends to expert `e` of rank `d`**, `(d, e, q)`: written at 355, 392, 429; read at 588 and 981; cleared at 1041. -/
def counts (C : Calls) : Post (Fin 8 × Fin 48 × Fin 8) where
  from_ w := w.2.2
  to_ w := w.1
  off w := At.count w.2.1 w.2.2
  n := 8
  used _ _ := True
  val w j v := v = 2 ^ 32 + C.sent j w.2.2 w.1 w.2.1

/-- **Which row it sends as its `s`-th**, `(d, e, q, s)`: written at 480; read at 623; cleared at 1005, 1019, 1023, 1027, 1031. -/
def slots (C : Calls) : Post (Fin 8 × Fin 48 × Fin 8 × Fin 17280) where
  from_ w := w.2.2.1
  to_ w := w.1
  off w := At.slot w.2.1 w.2.2.1 w.2.2.2
  n := 4
  used w j := w.2.2.2 < C.sent j w.2.2.1 w.1 w.2.1
  val w j v := ∃ x ∈ C.places j w.2.2.1 w.1 w.2.1, v = 6 * x.1 + x.2 + 1

/-- **What a launch shows of them**, beside `Lone`. Each clause speaks of one launch; for the slots it may use what is told of the sums and the counts. -/
structure Posted (X : Run S C) (P : Post κ) : Prop where
  /-- Whatever stores into the words is one of the lines named at `counts` and `slots` that write. (Of reads: `Posted.Reads`.) -/
  sites : ∀ {n x w l}, X.Of n x → X.H.Writes x → l ∈ (X.letters P).fp w → X.H.In x l → ∃ j, ∃ r : Fin 8, n = kernel j r ∧ (r = P.from_ w ∧ (X.letters P).put w j x ∨ r = P.to_ w ∧ (X.letters P).clear w j x)
  /-- The block that counts last writes the count, one thread of it (336); a slot has one ticket (460). -/
  once : ∀ {w j a a'}, (X.letters P).put w j a → (X.letters P).put w j a' → a' = a
  /-- Tickets, reads and clears of slots stay below the count (460; 610 and 616; 985, 1037 with 981). -/
  used : ∀ {w j x}, (X.letters P).Uses w j x → P.used w j
  /-- Before 1072 all blocks have met (1044, 1049, 1050, 1054), each past its clears. -/
  cleared : ∀ {w j} {d : Fin 8} {a}, P.used w j → X.ranks.leave j (P.to_ w) d a → (∃ z, (X.letters P).clear w j z) ∧ ∀ z, (X.letters P).clear w j z → X.H.Ahead z a
  /-- Somebody has read what was written: the count at 981 in the clearing thread, a slot at 623 by who fetched the row. All who read have met before the clear: they fetched their row then, all rows are counted (776) before the last tile is multiplied, and that is before 5783. -/
  seen : ∀ {w j z}, (X.letters P).clear w j z → (∃ r, (X.letters P).read w j r ∧ X.H.rv r ≠ .num 0) ∧ ∀ r, (X.letters P).read w j r → X.H.ComesTo r z

/-- **And whatever only reads them is one of the lines named there that read**; only `Posted.no_race` asks for it. -/
def Posted.Reads (X : Run S C) (P : Post κ) : Prop := ∀ {n x w l}, X.Of n x → X.H.Reads x → ¬X.H.Writes x → l ∈ (X.letters P).fp w → X.H.In x l → ∃ j, ∃ r : Fin 8, n = kernel j r ∧ r = P.to_ w ∧ (X.letters P).read w j x

/-- The words lie among those that are zeros at the start and hold their numbers. -/
structure Post.Fit (X : Run S C) (P : Post κ) : Prop where
  pos : 0 < P.n
  low : ∀ w, 28 ≤ P.off w ∧ P.off w + P.n ≤ At.words
  small : ∀ {w j v}, P.val w j v → v < 2 ^ (8 * P.n)

theorem counts_fit (X : Run S C) : (counts C).Fit X where
  pos := by show 0 < 8; decide
  low w := by
    have h1 := w.2.1.isLt
    have h2 := w.2.2.isLt
    simp only [counts, At.count, At.words]; omega
  small {w j v} h := by
    have := X.sent_le j w.2.2 w.1 w.2.1
    obtain rfl : v = _ := h
    show _ < 2 ^ (8 * 8); omega

theorem slots_fit (X : Run S C) : (slots C).Fit X where
  pos := by show 0 < 4; decide
  low w := by
    have h1 := w.2.1.isLt
    have h2 := w.2.2.1.isLt
    have h3 := w.2.2.2.isLt
    simp only [slots, At.slot, At.words]; omega
  small {w j v} h := by
    obtain ⟨⟨i, p⟩, hx, rfl⟩ := h
    simp only [Calls.places, mem_filter, mem_product, mem_range] at hx
    have hi : i < 2048 := by
      cases hj : C.rows[j]? with
      | none => rw [hj] at hx; exact absurd hx.1.1 (by simp)
      | some n =>
        obtain ⟨_, hc, -⟩ := X.hosted
        obtain ⟨g, -, -, hR⟩ := hc.kernels j n hj w.2.2.1 w.2.2.1.isLt
        have := hR.rows
        rw [hj] at hx; simp only [Option.getD_some] at hx; omega
    show _ < 2 ^ (8 * 4); dsimp only; omega

section
variable {P : Post κ} (V : X.Posted P) (F : P.Fit X)
include V F

theorem Posted.good : (X.letters P).Good X.ranks where
  ne w := word_ne F.pos
  bytes w := space_word
  puts {w j a} h := by
    obtain ⟨v, hv, hp⟩ := h.2
    exact ⟨⟨v, hp, by rw [show ((X.letters P).fp w).length = P.n from word_length]; exact F.small hv⟩, V.used (.inl h), fun a' h' => V.once h h'⟩
  reads h := ⟨h.2, V.used (.inr (.inl h))⟩
  clears h := ⟨h.2, V.used (.inr (.inr h))⟩
  writes {w x l} hl hw hx := by
    by_cases hi : X.H.IsInit x
    · left
      refine ⟨hi, ?_⟩
      obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
      have := X.starts_byte (X.zeros (P.to_ w).isLt (F.low w).1 (F.low w).2) hb hi hx
      simpa [bits] using this
    · right
      obtain ⟨n, hn⟩ := of_some hi
      obtain ⟨j, r, -, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := V.sites hn hw hl hx
      exacts [.inl ⟨j, h⟩, .inr ⟨j, h⟩]
  address {w j j' a r} ha hr hs := by
    obtain ⟨t, ht, ⟨q, k, b, ea⟩, -⟩ := ha.1
    obtain ⟨t', ht', ⟨q', k', b', er⟩, -⟩ := hr.1
    obtain ⟨t1, _, _, _, _, _, _, e1, e2⟩ := hs
    rw [ea] at e1; rw [er] at e2
    obtain ⟨rfl, -⟩ := Event.own.inj e1
    obtain ⟨rfl, -⟩ := Event.own.inj e2
    obtain ⟨v, -, _, _, _, _, -, fa⟩ := ha.2
    have h1 := kernel_inj (P.from_ w).isLt (P.to_ w).isLt (ht.symm.trans ht')
    rw [X.address_word (P.from_ w).isLt (P.to_ w).isLt F.pos ht ea fa, X.address_word (P.to_ w).isLt (P.to_ w).isLt F.pos ht' er (looks_scope hr.2).2.1, h1.2]
  acts := ⟨fun h => h.1, fun h => h.elim (·.1) (·.1)⟩
  cleared := V.cleared
  seen := V.seen

theorem Posted.no_race (R : Posted.Reads X P) (L : X.Lone) {w : κ} {l : Loc} (hl : l ∈ (X.letters P).fp w) : ¬X.H.RaceAt l := by
  have use {x : X.E} (hi : ¬X.H.IsInit x) (hm : X.H.IsMemOp x) (hx : X.H.In x l) : ∃ j, (X.letters P).Uses w j x := by
    obtain ⟨n, hn⟩ := of_some hi
    by_cases hw : X.H.Writes x
    · obtain ⟨j, r, -, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := V.sites hn hw hl hx
      exacts [⟨j, .inl h⟩, ⟨j, .inr (.inr h)⟩]
    · obtain ⟨j, r, -, rfl, h⟩ := R hn (hm.resolve_right hw) hw hl hx
      exact ⟨j, .inr (.inl h)⟩
  refine no_race_of (fun ix iy mx my lx ly hw ne => ?_) fun {x} ix mx lx => ?_
  · obtain ⟨j, h1⟩ := use ix mx lx
    obtain ⟨j', h2⟩ := use iy my ly
    exact (V.good F).apart L.kept L.alone X.ha L.good h1 h2 hw ne
  · obtain ⟨j, h | h | h⟩ := use ix mx lx
    all_goals
      obtain ⟨t, -, ⟨q, k, b, e⟩, -⟩ := h.1
      exact ⟨t, q, k, _, e⟩

end

/-- **While the owner is in the call and has not cleared the word, a number that is there is what its last writes hold**: 588, 623 and 981 are answered. -/
theorem Posted.there {P : Post κ} (V : X.Posted P) (F : P.Fit X) (L : X.Lone) {w : κ} {j : Nat} {a : X.E} (ha : (X.letters P).put w j a) (here : ∀ s b, ¬X.ranks.leave j (P.to_ w) s b) (clean : ∀ z, ¬(X.letters P).clear w j z)
    {v : Val} (hv : X.Holding ((X.letters P).fp w) v) : ∃ n, P.val w j n ∧ v = .num n := by
  obtain ⟨n, hn, _, _, _, _, ea, -⟩ := id ha.2
  exact ⟨n, hn, ((V.good F).settled L.kept L.alone X.ha L.good ha here clean hv).trans (by simp [wv, acc?, ea])⟩

/-- **Whoever has read a count at 588 or 981, and not 0, has read how many rows that rank sends to that expert.** -/
theorem Posted.count (L : X.Lone) (V : X.Posted (counts C)) {j : Nat} {d q : Fin 8} {e : Fin 48} {r : X.E} (hr : (X.letters (counts C)).read (d, e, q) j r) (h0 : X.H.rv r ≠ .num 0) : X.H.rv r = .num (2 ^ 32 + C.sent j q d e) := by
  obtain ⟨a, ⟨-, v, rfl, _, _, _, _, ea, -⟩, -, h⟩ := ((V.good (counts_fit X)).read L.kept L.alone X.ha L.good hr).resolve_left h0
  rw [h]; simp [wv, acc?, ea, counts]

/-- **Whoever has read a slot at 623, and not 0, has read a row and place of that rank whose expert it is**, and what the rank wrote there for this call. -/
theorem Posted.slot (L : X.Lone) (V : X.Posted (slots C)) {j : Nat} {d q : Fin 8} {e : Fin 48} {s : Fin 17280} {r : X.E} (hr : (X.letters (slots C)).read (d, e, q, s) j r) (h0 : X.H.rv r ≠ .num 0) :
    ∃ x ∈ C.places j q d e, X.H.rv r = .num (6 * x.1 + x.2 + 1) ∧ ∃ a, (X.letters (slots C)).put (d, e, q, s) j a ∧ X.H.Obs a r ∧ X.H.wv a = X.H.rv r := by
  obtain ⟨a, ha, ho, h⟩ := ((V.good (slots_fit X)).read L.kept L.alone X.ha L.good hr).resolve_left h0
  obtain ⟨v, ⟨x, hx, rfl⟩, _, _, _, _, ea, -⟩ := id ha.2
  exact ⟨x, hx, by rw [h]; simp [wv, acc?, ea], a, ha, ho, h.symm⟩

/-! ## The count of the calls -/

/-- In call `j` rank `r` reads the count (1056), or adds 1 to it (1080). -/
def Steps (X : Run S C) (r : Fin 8) (j : Nat) (a : X.E) : Prop := X.Act j r a ∧ Adds X.H .gpu (wordAt r At.calls 4) 1 a
def Loads (X : Run S C) (r : Fin 8) (j : Nat) (y : X.E) : Prop := X.Act j r y ∧ X.H.Reads y ∧ ¬X.H.Writes y ∧ X.H.proxy y = .generic ∧ X.H.fp y = wordAt r At.calls 4

/-- **What a launch shows of the count alone.** -/
structure Called (X : Run S C) : Prop where
  /-- Nothing else stores there. -/
  sites : ∀ {n x l} {r : Fin 8}, X.Of n x → X.H.Writes x → l ∈ wordAt r At.calls 4 → X.H.In x l → ∃ j, n = kernel j r ∧ X.Steps r j x
  /-- One thread adds (1077), and before it exits. -/
  once : ∀ {j r a a'}, X.Steps r j a → X.Steps r j a' → a = a'
  ended : ∀ {j} {r : Fin 8}, kernel j r < S.launches.length → (∀ t : Threads S, t.1.val = kernel j r → ∃ e n k, X.H.ev e = .own t (t, n) k .exit) → ∃ a, X.Steps r j a

/-- **1056 reads how many calls have ended on these buffers**, as it comes before its launch's 1080 by the bar 1076. Of other reads there nothing is asked. -/
theorem Called.value (K : X.Called) {j : Nat} {r : Fin 8} {y : X.E} (hy : X.Loads r j y) (hb : ∀ {a}, X.Steps r j a → X.H.BasePath y a) : X.H.rv y = .num ((C.before + j) % 2 ^ 32) := by
  have gen {j x} (h : X.Steps r j x ∨ X.Loads r j x) : X.H.proxy x = .generic := h.elim (fun h => h.1.generic (adds_scope h.2).1) (·.2.2.2.1)
  have act {j x} (h : X.Steps r j x ∨ X.Loads r j x) : X.Act j r x := h.elim (·.1) (·.1)
  have fp {j x} (h : X.Steps r j x ∨ X.Loads r j x) : X.H.fp x = wordAt r At.calls 4 := h.elim (fun h => (adds_scope h.2).2) (·.2.2.2.2)
  have later {i j x y} (hx : X.Steps r i x ∨ X.Loads r i x) (hy : X.Steps r j y ∨ X.Loads r j y) (h : i < j) : X.H.Cause x y :=
    Run.cause (act hx).of (act hy).of (earlier r.isLt h) (act hy).not_start (act hy).plain (by rw [gen hy]; simp)
  have one {i x} (h : X.Steps r i x ∨ i = j ∧ x = y) : X.Steps r i x ∨ X.Loads r i x := h.imp_right fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hy
  have c : Counts X.H (wordAt r At.calls 4) C.before (X.Steps r) (fun i x => i = j ∧ x = y) := {
    ne := word_ne (by decide)
    bytes := space_word
    steps := fun h => h.2
    loads := fun h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨hy.2.1, hy.2.2.2.2, hy.2.2.1⟩
    writes := fun {w l} hl hw hx => by
      by_cases hi : X.H.IsInit w
      · exact .inl hi
      obtain ⟨n, hn⟩ := of_some hi
      obtain ⟨i, -, h⟩ := K.sites hn hw hl hx
      exact .inr ⟨i, h⟩
    init := fun {w l i} hi hl hx => by
      obtain ⟨h1, rfl⟩ := word_get hl
      obtain ⟨_, hc, -⟩ := X.hosted
      have h := (hc.buffers r r.isLt).2.1 (16, C.before % 2 ^ 32) (by simp [after])
      rw [X.starts_byte h h1 hi hx]
      congr 1
      have h2 : i < 4 := h1
      simp only [bits]
      interval_cases i <;> omega
    before := fun {i j x} hx h => by
      replace hx := one hx
      obtain ⟨a, ha⟩ := K.ended (j := i) (r := r) ((act hx).of.there (earlier r.isLt h)) fun t ht => Run.ended (t := t) (act hx).of (by rw [ht]; exact earlier r.isLt h)
      exact ⟨a, ha, later (.inl ha) hx h⟩
    after := fun {i j x y} hx ha h => by
      rcases h with h | ⟨rfl, rfl, rfl⟩
      · exact later (one hx) (.inl ha) h
      · exact Reaches.cause X.ha ⟨hb ha, .inl (same_address r.isLt (by decide) hy.1 ha.1 hy.2.2.2.2 (adds_scope ha.2).2)⟩ hy.2.2.2.1 (gen (.inl ha))
    one := K.once
    own := fun h h' => (h.1.unique h'.1).1 }
  have := c.value X.ha (.inr ⟨rfl, rfl⟩)
  rwa [word_length] at this

end Run
end Lachesis.MegaMoeEightGpus
