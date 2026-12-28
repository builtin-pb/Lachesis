import Kernels.MegaMhc.Heap

/-! # Who touches which byte of a launch's buffers: every access

`Ways.heap` says of each access of a byte of a buffer which of the lines of `Tag.heap` it is, or which copy, or Mix's scale; the counters' lines are among them. -/

namespace Lachesis.MegaMhc
open Front Flow

section
variable {u : Who}

theorem split_lt (f : u.Fits) {s : Nat} (hs : s < u.splits) : u.b + 148 * s < 20 * u.tiles := by
  have := f.b; unfold Who.splits at hs; omega
theorem token_lt' {n : Nat} (hn : n < u.tokens) : u.token n < u.rows := by
  unfold Who.tokens at hn; simp only [Who.token] at *; omega

/-- A line's byte is in its buffer. -/
theorem heap_range (f : u.Fits) {j : Nat} {t : Tag} {a : Spot} (h : u.At j (t, a)) {wr : Bool} {n : Nat} {g : Glo} (hg : (wr, n, g) ∈ t.heap) : g.fits u a ∧ g.off u a + n ≤ (g.buf u).bytes u.rows := by
  have hr := f.rows
  have hl := f.l
  have hw := f.w
  have hM : u.tiles ≤ 2 ^ 14 := by unfold Who.tiles; omega
  have hsb : Buf.scratch.bytes u.rows = 133120 * u.tiles := by change (u.rows + 63) / 64 * 20 * 64 * (24 + 2) * 4 = _; unfold Who.tiles; omega
  have hcb : Buf.counters.bytes u.rows = 4194304 := rfl
  cases t <;> simp only [Who.At] at h <;> simp only [Tag.heap, List.not_mem_nil] at hg
  case mix on =>
    obtain ⟨-, ho, -⟩ := h
    cases on <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    have ho := of_decide_eq_true ho.symm
    refine ⟨trivial, ?_⟩
    simp only [Glo.off, Glo.buf, Which.word, hcb]; omega
  case mixR c =>
    obtain ⟨-, rfl, -⟩ := h
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hg
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hi := List.mem_range.1 hi
    unfold Who.shares Who.mixes at hi
    refine ⟨show i < 4 by omega, ?_⟩
    simp only [Glo.off, Glo.buf, Which.word, hcb]; omega
  case norm on =>
    obtain ⟨-, ho, -⟩ := h
    cases on <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    have ho := of_decide_eq_true ho.symm
    refine ⟨trivial, ?_⟩
    simp only [Glo.off, Glo.buf, Which.word, hcb]; omega
  case normR c =>
    obtain ⟨-, rfl, -⟩ := h
    obtain ⟨i, hi, e⟩ := List.mem_flatMap.1 hg
    have hi := List.mem_range.1 hi
    unfold Who.shares Who.norms Who.tasks at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at e
    rcases e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · refine ⟨show i < 4 by omega, ?_⟩
      simp only [Glo.off, Glo.buf, Which.word, hcb]; omega
  case coef el last q =>
    obtain ⟨-, -, s, hs, -, -, -, rfl⟩ := h
    have hd := split_lt f hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [Glo.fits, Glo.off, Glo.buf, Which.word, hcb, hsb, Who.split] <;> omega
  case drain w12 el q h' last =>
    obtain ⟨-, -, -, -, hh, s, hs, -, -, -, rfl⟩ := h
    have hd := split_lt f hs
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
      next h0 =>
      obtain ⟨rfl, rfl, rfl⟩ := hg
      have : ¬15 < u.l := fun h => h0 (hh.trans (decide_eq_true h))
      simp only [Glo.fits, Glo.off, Glo.buf, hsb, Who.split]; omega
    · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      simp only [Glo.fits, Glo.off, Glo.buf, Which.word, hcb, Who.split]; omega
    · obtain ⟨h1, h2, hg⟩ := List.mem_flatMap.1 hg
      obtain ⟨n1, h3, hg⟩ := List.mem_map.1 hg
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      rw [List.mem_range] at h2 h3
      simp only [Glo.fits, Glo.off, Glo.buf, hsb, Who.split, laneRow]; omega
  case tok c one =>
    obtain ⟨-, -, hc, -, i, hi, -, rfl⟩ := h
    have ht := token_lt' hi
    have hT : u.token i / 64 < u.tiles := by unfold Who.tiles; omega
    simp only [List.mem_append, List.mem_cons] at hg
    rcases hg with (((⟨rfl, rfl, rfl⟩ | hg) | hg) | hg)
    · simp only [Glo.fits, Glo.off, Glo.buf, Which.word, hcb, Who.spell]; omega
    · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
      next h0 =>
      obtain ⟨rfl, rfl, rfl⟩ := hg
      have : u.l < 20 := by rw [hc] at h0; unfold Who.lane at h0; split_ifs at h0 <;> omega
      simp only [Glo.fits, Glo.off, Glo.buf, hsb, Who.spell]; omega
    · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
      next h0 =>
      obtain ⟨rfl, rfl, rfl⟩ := hg
      have : u.l < 24 := by rw [hc] at h0; unfold Who.lane at h0; split_ifs at h0 <;> omega
      refine ⟨trivial, ?_⟩
      simp only [Glo.off, Glo.buf, Buf.bytes]; omega
    · obtain ⟨i', hi', e⟩ := List.mem_map.1 hg
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [List.mem_range] at hi'
      simp only [Glo.fits, Glo.off, Glo.buf, hsb, Who.spell]; omega
  case tokE h' last =>
    obtain ⟨-, -, hh, i, hi, -, -, rfl⟩ := h
    cases h' <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    have ht := token_lt' hi
    have : ¬23 < u.l := fun h => by rw [decide_eq_true h] at hh; cases hh
    refine ⟨by simp only [Glo.fits, Who.spell]; omega, ?_⟩
    simp only [Glo.off, Glo.buf, Who.spell]
    split_ifs <;> simp only [Buf.bytes] <;> omega
  case tick p c =>
    obtain ⟨-, m0, -, hgood, hp, hc, rfl⟩ := h
    generalize htk : u.tk m0 = tk at *
    have hgood : u.task tk < u.tasks := by
      simp only [Who.fine, Bool.and_eq_true, htk] at hgood; exact of_decide_eq_true hgood.2
    have hpr : 2 * (u.task tk / 3) < u.rows := by unfold Who.tasks at hgood; omega
    have hT : u.task tk / 3 / 32 < u.tiles := by unfold Who.tiles; omega
    have e1 : ∀ {s : Spot}, pairOf u { s with tk := tk } = u.task tk / 3 := rfl
    simp only [List.mem_append, List.mem_cons] at hg
    rcases hg with ((⟨rfl, rfl, rfl⟩ | hg) | hg)
    · refine ⟨trivial, ?_⟩
      simp only [Glo.off, Glo.buf, Which.word, hcb, pairOf]; omega
    · split at hg <;> simp only [List.mem_map, List.not_mem_nil] at hg
      next h0 =>
      obtain ⟨i, hi, e⟩ := hg
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [List.mem_range] at hi
      have : u.l < 2 := by rw [hc] at h0; unfold Who.pair at h0; split_ifs at h0 <;> omega
      simp only [Glo.fits, Glo.off, Glo.buf, hsb, pairOf]; omega
    · obtain ⟨m, hm, hg⟩ := List.mem_flatMap.1 hg
      rw [List.mem_range] at hm
      have hp3 : p < 3 := by omega
      have hpart : partAt p + 256 * partLen p ≤ 5120 ∧ partLen p ≤ 7 := by interval_cases p <;> decide
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨e, he, hg⟩ := List.mem_flatMap.1 hg
        obtain ⟨he, hme⟩ := List.mem_filter.1 he
        have hme : m + e < partLen p := by simpa using hme
        have he : e < 3 := by simp at he; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
        rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp only [Glo.fits, Glo.off, Glo.buf, Buf.bytes, pairOf, Bool.false_eq_true, false_and, ite_false]; omega
        · simp only [Glo.fits, Glo.off, Glo.buf, Buf.bytes, pairOf, true_and]; split_ifs <;> omega
        · simp only [Glo.fits, Glo.off, Glo.buf, Buf.bytes, pairOf]; omega
      · rcases List.mem_cons.1 hg with hg | hg
        · simp only [Prod.mk.injEq] at hg
          obtain ⟨rfl, rfl, rfl⟩ := hg
          simp only [Glo.fits, Glo.off, Glo.buf, Buf.bytes, pairOf, Bool.false_eq_true, ite_false]; omega
        · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
          next h0 =>
          obtain ⟨rfl, rfl, rfl⟩ := hg
          have : 2 * (u.task tk / 3) + 1 < u.rows := by
            by_contra h1
            rw [hc] at h0; unfold Who.pair at h0; rw [ite_eq_right h1] at h0; split_ifs at h0 <;> omega
          simp only [Glo.fits, Glo.off, Glo.buf, Buf.bytes, pairOf, ite_true]; omega

/-- What the copies of a leg bring from a buffer: a box `y` of the buffer `b`. -/
inductive Brings : Tag → Buf → Box → Prop
  | residual {q : Nat} {last : Bool} {k : Nat} (hk : k < 4) : Brings (.res q last) .residual (.big k true)
  | x {q : Nat} {last : Bool} {k : Nat} (hk : k < 4) : Brings (.res q last) .x (.big k false)
  | fn {last : Bool} {k h : Nat} (hk : k < 4 ∧ h < 2) : Brings (.fn last) .fn (.wt k h)
  | first {v : Nat} {b : Buf} (hb : b = .pre ∨ b = .post ∨ b = .comb) : Brings (.go 3 v) b .first
  | next {q : Nat} {last : Bool} {b : Buf} (hb : b = .pre ∨ b = .post ∨ b = .comb) : Brings (.coef true last q) b .next
/-- And what they take to one. -/
inductive Takes : Tag → Buf → Box → Prop
  | newResidual {q : Nat} {last : Bool} {k : Nat} (hk : k < 4) : Takes (.coef true last q) .newResidual (.big k true)
  | y {q : Nat} {last : Bool} {k : Nat} (hk : k < 4) : Takes (.coef true last q) .y (.big k false)

/-- **What a leg `x` of the thread `u` does with byte `o` of the buffer `b`** of its launch, of `rows` tokens: `wr` says that it writes. -/
inductive HeapUse (u : Who) (rows : Nat) (x : Tag × Spot) (p : Place) (wr : Bool) (b : Buf) (o : Nat) : Prop
  /-- A line of `Tag.heap`, at the byte `Glo.off` and the `n` from it. -/
  | line {n : Nat} {g : Glo} {v : Nat} (hg : (wr, n, g) ∈ x.1.heap) (hp : p = .gl wr n g.term) (hv : v < n) (hb : b = g.buf u) (ho : o = g.off u x.2 + v)
  /-- Mix's lane loads its scale. -/
  | scale {c v : Nat} {one : Bool} (ht : x.1 = .tok c one) (hc : c < 4) (hp : p = .scale) (hw : wr = false) (hb : b = .scales) (hv : v < 4) (ho : o = 4 * (if u.l < 4 then 0 else if u.l < 8 then 1 else 2) + v)
  /-- A copy reads a box, or writes it. -/
  | bring {o0 q v : Nat} {y : Box} (ht : Brings x.1 b y) (hp : p = .fill b o0 q y) (hw : wr = false) (hv : v < b.box) (ho : b.at rows (y.coords u.b x.2.d) v = some o)
  | take {o0 v : Nat} {y : Box} (ht : Takes x.1 b y) (hp : p = .save b o0 y) (hw : wr = true) (hv : v < b.box) (ho : b.at rows (y.coords u.b x.2.d) v = some o)

theorem addr_inj {k : Job} (h : Setup k) {b b' : Buf} {o o' : Nat} (ho : o < b.bytes k.rows) (ho' : o' < b'.bytes k.rows) (e : b.addr k.ℓ + o = b'.addr k.ℓ + o') : b = b' ∧ o = o' := by
  by_cases hb : b = b'
  · subst hb; exact ⟨rfl, by omega⟩
  · have := h.apart hb; omega

theorem heap_use {k : Job} (h : Setup k) (P : Words k u) (f : u.Fits) {j : Nat} {x : Tag × Spot} (ha : u.At j x) {p : Place} (hp : heapOk x.1 p = true) {d B o : Nat} (hd : d = x.2.d) {b : Buf} {wr : Bool}
    (H : p.Hits k (u.low x.2) u.b u.w u.l d B wr (gl k b o)) : HeapUse u k.rows x p wr b o := by
  subst hd
  have gl_eq : ∀ {b b' o o'}, gl k b o = gl k b' o' → b = b' ∧ o = o' := fun h => (gl_inj.1 h).2
  have ne_sm : ∀ {b c o o'}, gl k b o ≠ sm k c o' := by simp [sm, gl]
  have ne_cl : ∀ {b o c q j}, gl k b o ≠ cl k c q j := by simp [gl]
  have ne_plain : ∀ {b o}, ¬Plain k (gl k b o) := fun h => have ⟨_, e, h, _⟩ := h.apart; h _ _ (Prod.mk.inj e).2.symm
  have fill_ : ∀ {b0 : Buf} {o0 q : Nat} {y : Box}, p = .fill b0 o0 q y → Brings x.1 b0 y → HeapUse u k.rows x p wr b o := by
    intro b0 o0 q y hp hb
    subst hp
    obtain ⟨-, ⟨v, -, e⟩ | ⟨v, -, e⟩⟩ | ⟨hw, v, hv, g, hg, e⟩ := H
    · exact (ne_sm e).elim
    · exact (ne_sm e).elim
    · obtain ⟨rfl, rfl⟩ := gl_eq e; exact .bring hb rfl hw hv hg
  have save_ : ∀ {b0 : Buf} {o0 : Nat} {y : Box}, p = .save b0 o0 y → Takes x.1 b0 y → HeapUse u k.rows x p wr b o := by
    intro b0 o0 y hp hb
    subst hp
    obtain ⟨v, hv, g, hg, ⟨-, e⟩ | ⟨hw, e⟩⟩ := H
    · exact (ne_sm e).elim
    · obtain ⟨rfl, rfl⟩ := gl_eq e; exact .take hb rfl hw hv hg
  obtain ⟨t, a⟩ := x
  dsimp only at hp fill_ save_
  cases p with
  | quiet => obtain h | ⟨_, _, _, e⟩ := H; exacts [(ne_plain h).elim, nomatch (Prod.mk.inj e).2]
  | sm => obtain ⟨-, _, -, e⟩ := H; exact (ne_sm e).elim
  | mma =>
    obtain ⟨v, -, ⟨-, j, -, e⟩ | ⟨-, m, -, j, -, e⟩ | ⟨-, j, -, e⟩⟩ := H
    exacts [(ne_cl e).elim, (ne_sm e).elim, (ne_cl e).elim]
  | tcSt => obtain h | ⟨-, _, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]
  | tcLd => obtain h | ⟨-, _, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]
  | alloc =>
    obtain h | ⟨-, ⟨q, -, e⟩ | ⟨q, -, b, j, -, -, e⟩⟩ := H
    exacts [(ne_plain h).elim, (ne_sm e).elim, (ne_cl e).elim]
  | dealloc => obtain h | ⟨-, -, q, -, j, -, e⟩ := H; exacts [(ne_plain h).elim, (ne_cl e).elim]
  | gl st n t' =>
    obtain ⟨rfl, q, hq, b', o', ho', e1, e2⟩ := H
    obtain ⟨rfl, rfl⟩ := gl_eq e2
    simp only [heapOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨wr', n', g⟩, hg, ⟨rfl, hn⟩, rfl⟩ := hp
    obtain rfl := Nat.eq_of_beq_eq_true hn
    obtain ⟨h1, h2⟩ := heap_range f ha hg
    rw [P.rows] at h2
    rw [Glo.eval h P f h1 h2, Nat.add_assoc] at e1
    obtain ⟨e3, e4⟩ := addr_inj h (by omega) ho' e1
    exact .line hg rfl hq e3.symm e4.symm
  | scale =>
    obtain ⟨hw, v, hv, e⟩ := H
    obtain ⟨rfl, rfl⟩ := gl_eq e
    cases t <;> simp only [heapOk, decide_eq_true_eq, Bool.false_eq_true] at hp
    exact .scale rfl hp rfl hw rfl hv rfl
  | fill b0 o0 q y =>
    cases y with
    | big k z =>
      simp only [heapOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hp <;> cases t <;> simp at h1
      exacts [fill_ rfl (.residual hk), fill_ rfl (.x hk)]
    | wt k h =>
      simp only [heapOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, hk, hh, rfl⟩ := hp
      cases t <;> simp at h1
      exact fill_ rfl (.fn ⟨hk, hh⟩)
    | first =>
      simp only [heapOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, hb⟩ := hp
      split at h1
      · exact fill_ rfl (.first hb)
      · cases h1
    | next =>
      simp only [heapOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, hb⟩ := hp
      split at h1
      · exact fill_ rfl (.next hb)
      · cases h1
  | save b0 o0 y =>
    cases y with
    | big k z =>
      simp only [heapOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, hk, h2⟩ := hp
      split at h1
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [save_ rfl (.newResidual hk), save_ rfl (.y hk)]
      · cases h1
    | _ => simp [heapOk] at hp
end

theorem Glo.given : ∀ g : Glo, g.term.given = true := by
  have hp : ∀ c m, (posT c m).given = true := by intro c m; induction m with
    | zero => rfl
    | succ m ih => simp [posT, Flow.Term.given, ih]
  have hs : ∀ i c, (shareT i c).given = true := by
    intro i c
    induction i with
    | zero => rfl
    | succ i ih => cases c <;> simp [shareT, Flow.Term.given, sure] <;> exact ih
  intro g
  cases g with
  | count c => cases c <;> simp [Glo.term, Which.term, Flow.Term.given, sure, hs]
  | product h n => unfold Glo.term; split <;> rfl
  | preSquare h => unfold Glo.term; split <;> rfl
  | y c m e two => unfold Glo.term; dsimp only; split <;> simp [lineT, pairT, nextT, Flow.Term.given, sure, hp]
  | weight c m e => unfold Glo.term; split <;> simp [Flow.Term.given, sure, hp]
  | out c m two => simp [Glo.term, lineT, pairT, Flow.Term.given, sure, hp]
  | _ => rfl

section
variable {S : Launches} {X : Run S} (W : Ways X)

theorem Ways.words (u : Threads S) : Words ⟨S, u.1⟩ (W.who u) := by
  have H := X.setup u.1
  have p := W.isPrm u
  exact ⟨(p 264).trans Setup.given_rows, (p 392).trans H.given_counters, (p 328).trans H.given_scratch,
    (p 202).trans H.given_bases, (p 204).trans H.given_newPre, (p 206).trans H.given_newPost, (p 208).trans H.given_newComb,
    (p 266).trans H.given_weight, (p 270).trans H.given_first, (p 272).trans H.given_y⟩

/-- **Who touches byte `o` of the buffer `b` of launch `κ`**: a thread of the launch, or, of the counters, of any, by an item of a leg, and what for. -/
theorem Ways.heap {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {b : Buf} {o : Nat} (hl : X.H.In e (hp ⟨S, κ⟩ b o)) :
    ∃ (u : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool), (b = .counters ∨ u.1 = κ) ∧ W.Use e u j x it p wr ∧ HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p wr b o := by
  obtain ⟨u, j, x, it, p, wr, U, h⟩ := W.touches hi hm
  obtain ⟨l', h1, h2⟩ := h _ hl
  obtain ⟨rfl, h3⟩ := gl_of X h2 h1
  refine ⟨u, j, x, it, p, wr, h3, U, ?_⟩
  have hp := List.all_eq_true.1 (List.all_eq_true.1 heap_ok x.1 (Tag.mem_all _ (Who.okay (W.fits _) U.tag))) it U.item
  rw [U.place] at hp
  refine heap_use (X.setup u.1) (W.words u) (W.fits u) U.who hp rfl (d := x.2.d) (B := (W.who u).base) ?_
  rw [W.isB u, W.isW u, W.isL u]
  cases p with
  | gl st n t =>
    obtain ⟨rfl, q, hq, b', o', ho, e, e'⟩ := h2
    simp only [heapOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨g, -, -, rfl⟩ := hp
    exact ⟨rfl, q, hq, b', o', ho, by rw [← e, Term.eval_given (fun v hv => W.val_low u U.tag hv) (Glo.given _)], e'⟩
  | _ => exact h2
end
end Lachesis.MegaMhc
