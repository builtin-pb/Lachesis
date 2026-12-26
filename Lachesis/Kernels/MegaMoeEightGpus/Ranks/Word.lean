import Proofs.Kit.Facts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Words that threads add to, round after round

A signal between ranks, blocks or launches is one word: threads add to it, and whoever waits polls until the sum shows
that all have added. It serves again and again: a new round begins once every thread of the round before is done with the
word, which a store may first set back to nothing. `Tally` says this of a word in an execution of any host's launches,
at any of the word's addresses; `Tally.told` says what a wait then knows: every add of its round is there, and each
reaches the wait through atomic steps (`Told`). Nothing is asked of which adds there are: only that, whenever the waits
before an event have been told, the rounds' order reaches that event (`Tally.early`, `Tally.late`).
-/

namespace Lachesis.Exec

open Classical Finset

variable {I : Ids} {E Ω : Type} {G : Exec I E}

/-- `a` reaches `r` by reads-from through steps atomic with one another. -/
def Relayed (G : Exec I E) : E → E → Prop := Relation.TransGen fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b

/-- **The words' uses in one execution**: word `ω`'s bytes `fp ω`, and, round by round, the adds `add ω e`, the stores that end round `e` by
setting the word to what the next one starts from, if any do (`wipe`), and the waits; each add's weight; the sum a round starts from, `base ω e`; and an order in time. -/
structure Tally (G : Exec I E) (Ω : Type) where
  fp : Ω → List I.Loc
  add : Ω → ℕ → Finset E
  wipe : Ω → ℕ → E → Prop
  wait : Ω → ℕ → E → Prop
  /-- Another read of the word in round `e`, whatever it finds, such as the first of a loop that goes on. -/
  look : Ω → ℕ → E → Prop
  weight : E → ℕ
  base : Ω → ℕ → ℕ
  /-- What comes before what in time: an order in which nothing precedes itself and a write precedes who reads it. -/
  time : E → E → Prop
  /-- What comes before an event in time by more than the value it reads: what it has waited for. -/
  prior : E → E → Prop

namespace Tally

variable (R : Tally G Ω)

/-- The sum at which a word's numbers wrap. -/
def wrap (ω : Ω) : ℕ := 2 ^ ((R.fp ω).map fun l => (G.space l).bits).sum

/-- What round `e` of the word holds once the adds `S` are in. -/
def sum (ω : Ω) (e : ℕ) (S : Finset E) : ℕ := (R.base ω e + ∑ a ∈ S, R.weight a) % R.wrap ω

/-- **A wait of round `e` has been told**: every add of its round has reached it, and they are all the round has. -/
def Told (full : Ω → ℕ → Finset E → Prop) (ω : Ω) (e : ℕ) (r : E) : Prop :=
  full ω e (R.add ω e) ∧ ∀ a ∈ R.add ω e, Relayed G a r

/-- What `x` has waited for has been told. -/
def Heard (full : Ω → ℕ → Finset E → Prop) (x : E) : Prop := ∀ ω e r, R.wait ω e r → R.prior r x → R.Told full ω e r

/-- `x` reads the word in round `e`: an add, a wait or a look. -/
def Reader (ω : Ω) (e : ℕ) (x : E) : Prop := x ∈ R.add ω e ∨ R.wait ω e x ∨ R.look ω e x

/-- `x` uses the word at time `n`: an add, a wait or a look of round `e` at `2 * e`, the stores that end the round after them. -/
def Use (ω : Ω) (n : ℕ) (x : E) : Prop := (∃ e, n = 2 * e ∧ R.Reader ω e x) ∨ ∃ e, n = 2 * e + 1 ∧ R.wipe ω e x

/-- **What the rounds of a program owe**, `full ω e` saying of a set of adds that it is all of round `e`. -/
structure Good (full : Ω → ℕ → Finset E → Prop) : Prop where
  trans : ∀ {x y z}, R.time x y → R.time y z → R.time x z
  irrefl : ∀ x, ¬R.time x x
  reads_from : ∀ {w l r}, G.rf w l r → R.time w r
  prior_time : ∀ {x y}, R.prior x y → R.time x y
  ne : ∀ ω, R.fp ω ≠ []
  bits : ∀ ω, ∃ k, ∀ l ∈ R.fp ω, (G.space l).bits = k
  /-- Nobody else writes the word. -/
  writes : ∀ ω w, ∀ l ∈ R.fp ω, G.Writes w → G.In w l → G.IsInit w ∨ (∃ e, w ∈ R.add ω e) ∨ ∃ e, R.wipe ω e w
  adds : ∀ ω e, ∀ a ∈ R.add ω e, G.Writes a ∧ G.fp a = R.fp ω ∧ ¬G.IsInit a ∧
    ∀ n, G.rv a = .num n → G.wv a = .num ((n + R.weight a) % R.wrap ω)
  reads : ∀ ω e x, R.Reader ω e x → G.Reads x ∧ G.fp x = R.fp ω
  atomic : ∀ ω e e' x y, R.Reader ω e x → R.Reader ω e' y → G.AtomicWith x y
  wipes : ∀ ω e z, R.wipe ω e z → G.Writes z ∧ ¬G.Reads z ∧ G.fp z = R.fp ω ∧ ¬G.IsInit z ∧ 
    G.wv z = .num (R.base ω (e + 1) % R.wrap ω)
  /-- The word's first value is the first round's base. -/
  first : ∀ ω x, R.Reader ω 0 x → (∀ l ∈ R.fp ω, ∃ w, G.IsInit w ∧ G.rf w l x) → G.rv x = .num (R.base ω 0 % R.wrap ω)
  waits : ∀ ω e r, R.wait ω e r ∨ R.look ω e r → ¬G.Writes r
  /-- A wait's answer, once the waits before it have been told, shows its whole round, given that it has seen the adds that come before it anyway. -/
  tight : ∀ ω e r, R.wait ω e r → R.Heard full r → ∀ S ⊆ R.add ω e, (∀ a ∈ R.add ω e, G.Cause a r → R.Heard full a → a ∈ S) →
    G.rv r = .num (R.sum ω e S) → full ω e (R.add ω e) ∧ S = R.add ω e
  /-- An event uses a word at one time. -/
  once : ∀ ω n m x, R.Use ω n x → R.Use ω m x → n = m
  /-- **The rounds come in order**: once the waits before a use of the word have been told, so have those before an
  earlier use, which comes before it in causality order, or in time if it is a wait. -/
  order : ∀ ω n m x y, R.Use ω n x → R.Use ω m y → n < m → R.Heard full y →
    R.Heard full x ∧ (G.Cause x y ∨ ¬G.Writes x ∧ R.time x y)
  /-- A round begins where the one before it is over: at a store that ends that, or at its whole sum. -/
  next : ∀ ω e x, R.Reader ω (e + 1) x → R.Heard full x → (∃ z, R.wipe ω e z) ∨
    (R.add ω e).Nonempty ∧ R.base ω (e + 1) % R.wrap ω = R.sum ω e (R.add ω e)

variable {R} {full : Ω → ℕ → Finset E → Prop}

namespace Good

variable (g : R.Good full)
include g

theorem mem_fp {ω : Ω} {x : E} {l : I.Loc} (h : G.fp x = R.fp ω) : G.In x l ↔ l ∈ R.fp ω := by
  show l ∈ G.fp x ↔ _; rw [h]

theorem num_lt {ω : Ω} {n : ℕ} : n % R.wrap ω < R.wrap ω := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem relayed {a x : E} (h : Relayed G a x) : R.time a x := by
  induction h with
  | single h => exact g.reads_from h.1.1.choose_spec
  | tail _ h ih => exact g.trans ih (g.reads_from h.1.1.choose_spec)

/-- Induction along time, among the finitely many events that are no initial values. -/
theorem induct (fin : Set.Finite {e | ¬G.IsInit e}) {P : E → Prop}
    (step : ∀ x, (∀ y, R.time y x → ¬G.IsInit y → P y) → P x) (e : E) : P e := by
  let prior := fun e => fin.toFinset.filter (R.time · e)
  refine (measure fun x => (prior x).card).wf.induction e fun x ih => step x fun y hy hni => ih y (card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
  · obtain ⟨hm, hb⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hm, g.trans hb hy⟩
  · exact g.irrefl y (mem_filter.1 (sub (mem_filter.2 ⟨fin.mem_toFinset.2 hni, hy⟩))).2

/-- A read of the whole word from one write returns the number it wrote. -/
theorem value (h : G.Admitted) {ω : Ω} {n : ℕ} {x b : E} (hr : G.Reads x) (hf : G.fp x = R.fp ω) (hb : G.fp b = R.fp ω)
    (all : ∀ l ∈ R.fp ω, G.rf b l x) (hv : G.wv b = .num (n % R.wrap ω)) : G.rv x = .num (n % R.wrap ω) := by
  obtain ⟨k, hk⟩ := g.bits ω
  rw [h.rv_eq hr (fun l hl => all l ((g.mem_fp hf).1 hl)) (hb.trans hf.symm) (.inr ⟨_, k, hv, fun l hl => hk l (hf ▸ hl), ?_⟩), hv]
  have := g.num_lt (ω := ω) (n := n)
  rw [show R.wrap ω = 2 ^ (k * (G.fp x).length) by rw [wrap, width_sum hk, hf]] at this
  rwa [show R.wrap ω = 2 ^ (k * (G.fp x).length) by rw [wrap, width_sum hk, hf]]

/-- The last of some writes of the word. -/
theorem newest (h : G.Admitted) {ω : Ω} {A : Finset E} (hA : ∀ a ∈ A, G.Writes a ∧ G.fp a = R.fp ω) (hne : A.Nonempty) :
    ∃ c ∈ A, ∀ b ∈ A, b ≠ c → G.co b c := by
  obtain ⟨c, hc, hmax⟩ := exists_max_image A (fun c => (A.filter (G.co · c)).card) hne
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (g.ne ω)
  have at_ {a} (ha : a ∈ A) := (g.mem_fp (hA a ha).2).2 hl
  refine ⟨c, hc, fun b hb hbc => ?_⟩
  refine (h.wf.co_total b c (hA b hb).1 (hA c hc).1 ⟨l, at_ hb, at_ hc⟩ hbc).resolve_right fun q => ?_
  refine absurd (hmax b hb) (Nat.not_le.2 (card_lt_card ⟨fun a ha => ?_, fun sub => ?_⟩))
  · obtain ⟨haA, hac⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨haA, h.wf.co_trans _ _ _ hac q ⟨l, at_ haA, at_ hb⟩⟩
  · exact h.wf.co_irrefl c (mem_filter.1 (sub (mem_filter.2 ⟨hc, q⟩))).2

/-- **What each add and each wait has read**: the round's base and the adds `S` of its round, each of which reached it;
and no add that coherence or causality puts before it is missing, among those whose earlier waits have been told. -/
theorem seen (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) (x : E) : R.Heard full x ∧ ∀ ω e, R.Reader ω e x →
    ∃ S ⊆ R.add ω e, G.rv x = .num (R.sum ω e S) ∧ (∀ a ∈ S, Relayed G a x) ∧
      ∀ a ∈ R.add ω e, G.co a x ∨ a ≠ x ∧ G.Cause a x → R.Heard full a → a ∈ S := by
  suffices H : (∀ ω e r, R.wait ω e r → R.time r x → R.Told full ω e r) ∧ ∀ ω e, R.Reader ω e x →
      ∃ S ⊆ R.add ω e, G.rv x = .num (R.sum ω e S) ∧ (∀ a ∈ S, Relayed G a x) ∧
        ∀ a ∈ R.add ω e, G.co a x ∨ a ≠ x ∧ G.Cause a x → R.Heard full a → a ∈ S from
    ⟨fun ω e r hr hb => H.1 ω e r hr (g.prior_time hb), H.2⟩
  refine g.induct fin (P := fun x => (∀ ω e r, R.wait ω e r → R.time r x → R.Told full ω e r) ∧ ∀ ω e, R.Reader ω e x →
    ∃ S ⊆ R.add ω e, G.rv x = .num (R.sum ω e S) ∧ (∀ a ∈ S, Relayed G a x) ∧
      ∀ a ∈ R.add ω e, G.co a x ∨ a ≠ x ∧ G.Cause a x → R.Heard full a → a ∈ S) ?_ x
  clear x
  intro x ih
  -- the waits before `x` have been told
  have hw' : ∀ ω e r, R.wait ω e r → R.time r x → R.Told full ω e r := fun ω' e' r hr hb => by
    obtain ⟨hh, ih⟩ := ih r hb (Reads.not_init (g.reads _ _ _ (.inr (.inl hr))).1)
    obtain ⟨S, hS, hv, hrel, hall⟩ := ih ω' e' (.inr (.inl hr))
    obtain ⟨hf, rfl⟩ := g.tight ω' e' r hr (fun ω e r' hr' hb' => hh ω e r' hr' (g.prior_time hb')) S hS
      (fun a ha hc => hall a ha (.inr ⟨fun q => g.waits _ _ r (.inl hr) (q ▸ (g.adds _ _ a ha).1), hc⟩)) hv
    exact ⟨hf, hrel⟩
  have hw : R.Heard full x := fun ω' e' r hr hb => hw' ω' e' r hr (g.prior_time hb)
  refine ⟨hw', fun ω e hx => ?_⟩
  replace ih := fun y hy hi => (ih y hy hi).2
  obtain ⟨hrx, hfx⟩ := g.reads ω e x hx
  have heard {b l} (hb : G.rf b l x) : R.Heard full b := fun ω' e' r hr hrb => hw' ω' e' r hr (g.trans (g.prior_time hrb) (g.reads_from hb))
  have cyc {b l} (hb : G.rf b l x) (hxb : G.Cause x b ∨ ¬G.Writes x ∧ R.time x b) : False :=
    hxb.elim (h.not_cause_rf hb) fun q => g.irrefl x (g.trans q.2 (g.reads_from hb))
  -- each byte's source is an add of the round, or comes from before the round
  let Old := fun b => G.IsInit b ∨ ∃ n < 2 * e, R.Use ω n b
  have source : ∀ l ∈ R.fp ω, ∃ b, G.rf b l x ∧ (b ∈ R.add ω e ∨ Old b) := by
    intro l hl
    obtain ⟨b, hb⟩ := h.wf.rf_total x l hrx ((g.mem_fp hfx).2 hl)
    obtain ⟨hbw, -, hbl, -⟩ := h.wf.rf_wf b l x hb
    refine ⟨b, hb, ?_⟩
    rcases g.writes ω b l hl hbw hbl with hi | ⟨e', ha⟩ | ⟨e', hz⟩
    · exact .inr (.inl hi)
    · rcases lt_trichotomy e' e with hlt | rfl | hlt
      · exact .inr (.inr ⟨2 * e', by omega, .inl ⟨e', rfl, .inl ha⟩⟩)
      · exact .inl ha
      · exact (cyc hb ((g.order ω (2 * e) (2 * e') x b (.inl ⟨e, rfl, hx⟩) (.inl ⟨e', rfl, .inl ha⟩) (by omega)
          (heard hb)).2)).elim
    · rcases lt_or_ge e' e with hlt | hle
      · exact .inr (.inr ⟨2 * e' + 1, by omega, .inr ⟨e', rfl, hz⟩⟩)
      · exact (cyc hb ((g.order ω (2 * e) (2 * e' + 1) x b (.inl ⟨e, rfl, hx⟩) (.inr ⟨e', rfl, hz⟩) (by omega)
          (heard hb)).2)).elim
  have caused {n m x y} (hx : R.Use ω n x) (hy : R.Use ω m y) (hlt : n < m) (hh : R.Heard full y) (hxw : G.Writes x) : G.Cause x y :=
    (g.order ω n m x y hx hy hlt hh).2.resolve_right fun q => q.1 hxw
  -- a write from before a use of the word is before it in coherence
  have before {b c n l} (hb : G.IsInit b ∨ ∃ m < n, R.Use ω m b) (hc : R.Use ω n c) (hcw : G.Writes c) (hci : ¬G.IsInit c)
      (hcl : G.In c l) (hbw : G.Writes b) (hbl : G.In b l) (hh : R.Heard full c) : G.co b c := by
    rcases hb with hi | ⟨m, hm, hb⟩
    · exact h.wf.co_init b c hi hcw ⟨l, hbl, hcl⟩ fun q => hci (q ▸ hi)
    · exact h.co_of_cause hbw hcw ⟨l, hbl, hcl⟩ (fun q => by subst q; exact absurd (g.once ω _ _ b hb hc) (by omega))
        (caused hb hc hm hh hbw)
  have usex : R.Use ω (2 * e) x := .inl ⟨e, rfl, hx⟩
  have atom {a} (ha : a ∈ R.add ω e) : G.AtomicWith x a := g.atomic ω e e x a hx (.inl ha)
  by_cases hA : ∃ l ∈ R.fp ω, ∃ b, G.rf b l x ∧ b ∈ R.add ω e
  · -- it read an add of its own round, and that whole
    obtain ⟨l0, hl0, b, hb, hbA⟩ := hA
    obtain ⟨hbw, hbf, hbi, hbv⟩ := g.adds ω e b hbA
    have all : ∀ l ∈ R.fp ω, G.rf b l x := by
      intro l hl
      obtain ⟨c, hc, hcA⟩ := source l hl
      by_cases hcb : c = b
      · exact hcb ▸ hc
      obtain ⟨hcw, -, hcl, -⟩ := h.wf.rf_wf c l x hc
      have hbl := (g.mem_fp hbf).2 hl
      rcases hcA with hcA | hold
      · rcases h.wf.co_total c b hcw hbw ⟨l, hcl, hbl⟩ hcb with q | q
        · exact (h.atomic hc (atom hbA) (.inr ⟨l0, hb⟩) q).elim
        · exact (h.atomic hb (atom hcA) (.inr ⟨l, hc⟩) q).elim
      · exact (h.atomic hc (atom hbA) (.inr ⟨l0, hb⟩)
          (before hold (.inl ⟨e, rfl, .inl hbA⟩) hbw hbi hbl hcw hcl (heard hb))).elim
    obtain ⟨S, hS, hv, hrel, hall⟩ := ih b (g.reads_from hb) hbi ω e (.inl hbA)
    have hbx : Relayed G b x := .single ⟨⟨⟨l0, hb⟩, fun l hl => all l ((g.mem_fp hfx).1 hl)⟩, (atom hbA).symm⟩
    have hbS : b ∉ S := fun q => g.irrefl b (g.relayed (hrel b q))
    refine ⟨insert b S, insert_subset hbA hS, ?_, fun a ha => ?_, fun a ha hax hh => ?_⟩
    · refine g.value h hrx hfx hbf all ?_
      rw [hbv _ hv, sum, Nat.mod_add_mod, sum_insert hbS]
      congr 2; omega
    · rcases mem_insert.1 ha with rfl | ha
      · exact hbx
      · exact (hrel a ha).trans hbx
    · by_cases hab : a = b
      · exact hab ▸ mem_insert_self _ _
      obtain ⟨haw, haf, -⟩ := g.adds ω e a ha
      rcases h.wf.co_total a b haw hbw ⟨l0, (g.mem_fp haf).2 hl0, (g.mem_fp hbf).2 hl0⟩ hab with q | q
      · exact mem_insert_of_mem (hall a ha (.inl q) hh)
      · rcases hax with hax | hax
        · exact (h.atomic hb (atom ha) (.inl hax) q).elim
        · exact (h.no_read_overwritten hb haw ((g.mem_fp haf).2 hl0) hab hax.1 hax.2 q).elim
  · -- it read what the round started from
    have old : ∀ l ∈ R.fp ω, ∃ b, G.rf b l x ∧ Old b := fun l hl =>
      let ⟨b, hb, q⟩ := source l hl
      ⟨b, hb, q.resolve_left fun q => hA ⟨l, hl, b, hb, q⟩⟩
    refine ⟨∅, empty_subset _, ?_, by simp, fun a ha hax hh => ?_⟩
    · -- the last write `c` of the round before is the source, whole
      have last {c n} (hc : R.Use ω n c) (hn : n < 2 * e) (hcw : G.Writes c) (hcf : G.fp c = R.fp ω)
          (hmax : ∀ b l, G.Writes b → G.In b l → G.In c l → (G.IsInit b ∨ ∃ n < 2 * e, R.Use ω n b) → b ≠ c → G.co b c) :
          ∀ l ∈ R.fp ω, G.rf c l x := by
        intro l hl
        obtain ⟨b, hb, hold⟩ := old l hl
        by_cases hbc : b = c
        · exact hbc ▸ hb
        obtain ⟨hbw, -, hbl, -⟩ := h.wf.rf_wf b l x hb
        have hcl := (g.mem_fp hcf).2 hl
        exact (h.no_read_overwritten hb hcw hcl (Ne.symm hbc)
          (fun q => by subst q; exact absurd (g.once ω _ _ c hc usex) (by omega))
          (caused hc usex hn hw hcw) (hmax b l hbw hbl hcl hold hbc)).elim
      simp only [sum, sum_empty, Nat.add_zero]
      rcases Nat.eq_zero_or_pos e with rfl | he
      · exact g.first ω x hx fun l hl => let ⟨b, hb, q⟩ := old l hl; ⟨b, q.resolve_right (by omega), hb⟩
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      by_cases hz : ∃ z, R.wipe ω e z
      · obtain ⟨z, hz, huz⟩ : ∃ z, R.wipe ω e z ∧ ∀ b, R.wipe ω e b → b ≠ z → G.co b z := by
          have mem {b} : b ∈ fin.toFinset.filter (R.wipe ω e) ↔ R.wipe ω e b :=
            ⟨fun q => (mem_filter.1 q).2, fun q => mem_filter.2 ⟨fin.mem_toFinset.2 (g.wipes ω e b q).2.2.2.1, q⟩⟩
          obtain ⟨z, h1, h2⟩ := g.newest h (ω := ω) (A := fin.toFinset.filter (R.wipe ω e))
            (fun a ha => ⟨(g.wipes ω e a (mem.1 ha)).1, (g.wipes ω e a (mem.1 ha)).2.2.1⟩) (hz.imp fun _ => mem.2)
          exact ⟨z, mem.1 h1, fun b hb => h2 b (mem.2 hb)⟩
        obtain ⟨hzw, -, hzf, hzi, hzv⟩ := g.wipes ω e z hz
        have hzu : R.Use ω (2 * e + 1) z := .inr ⟨e, rfl, hz⟩
        have hzh := (g.order ω _ _ z x hzu usex (by omega) hw).1
        refine g.value h hrx hfx hzf (last hzu (by omega) hzw hzf fun b l hbw hbl hzl hold hbz => ?_) hzv
        by_cases hb : R.wipe ω e b
        · exact huz b hb hbz
        refine before (hold.imp_right fun ⟨n, hn, hu⟩ => ⟨n, ?_, hu⟩) hzu hzw hzi hzl hbw hbl hzh
        by_contra hge
        rcases hu with ⟨e', rfl, -⟩ | ⟨e', rfl, hu⟩
        · omega
        · obtain rfl : e' = e := by omega
          exact hb hu
      · obtain ⟨hne, hbase⟩ := (g.next ω e x hx hw).resolve_left hz
        obtain ⟨c, hcA, hcmax⟩ := g.newest h (fun a ha => ⟨(g.adds ω e a ha).1, (g.adds ω e a ha).2.1⟩) hne
        obtain ⟨hcw, hcf, hci, hcv⟩ := g.adds ω e c hcA
        have hcu : R.Use ω (2 * e) c := .inl ⟨e, rfl, .inl hcA⟩
        have hch := (g.order ω _ _ c x hcu usex (by omega) hw).1
        rw [hbase, sum]
        have src := last hcu (by omega) hcw hcf fun b l hbw hbl hcl hold hbc => by
          rcases hold with hi | ⟨n, hn, hb⟩
          · exact before (.inl hi) hcu hcw hci hcl hbw hbl hch
          · rcases hb with ⟨e', rfl, hb | hb⟩ | ⟨e', rfl, hb⟩
            · rcases Nat.lt_or_ge e' e with q | q
              · exact before (.inr ⟨2 * e', by omega, .inl ⟨e', rfl, .inl hb⟩⟩) hcu hcw hci hcl hbw hbl hch
              · obtain rfl : e' = e := by omega
                exact hcmax b hb hbc
            · exact (g.waits ω e' b hb hbw).elim
            · refine before (.inr ⟨2 * e' + 1, ?_, .inr ⟨e', rfl, hb⟩⟩) hcu hcw hci hcl hbw hbl hch
              rcases Nat.lt_or_ge e' e with q | q
              · omega
              · obtain rfl : e' = e := by omega
                exact (hz ⟨b, hb⟩).elim
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (g.ne ω)
        have hcb : R.time c x := g.reads_from (src l hl)
        refine g.value h hrx hfx hcf src ?_
        obtain ⟨S, hS, hv, hrel, hall⟩ := ih c hcb hci ω e (.inl hcA)
        have hcS : c ∉ S := fun q => g.irrefl c (g.relayed (hrel c q))
        have : insert c S = R.add ω e := by
          refine (insert_subset hcA hS).antisymm fun a ha => ?_
          by_cases hac : a = c
          · exact hac ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (hall a ha (.inl (hcmax a ha hac)) (g.order ω _ _ a x (.inl ⟨e, rfl, .inl ha⟩) usex (by omega) hw).1)
        rw [hcv _ hv, sum, Nat.mod_add_mod, ← this, sum_insert hcS]
        congr 2; omega
    · -- an add of the round lies after all that is older
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (g.ne ω)
      obtain ⟨b, hb, hold⟩ := old l hl
      obtain ⟨hbw, -, hbl, -⟩ := h.wf.rf_wf b l x hb
      obtain ⟨haw, haf, hai, -⟩ := g.adds ω e a ha
      have hba := before hold (.inl ⟨e, rfl, .inl ha⟩) haw hai ((g.mem_fp haf).2 hl) hbw hbl hh
      rcases hax with hax | hax
      · exact (h.atomic hb (atom ha) (.inl hax) hba).elim
      · exact (h.no_read_overwritten hb haw ((g.mem_fp haf).2 hl) (fun q => h.wf.co_irrefl a (q ▸ hba)) hax.1 hax.2 hba).elim

/-- **Every wait has been told.** -/
theorem told (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {ω : Ω} {e : ℕ} {r : E} (hr : R.wait ω e r) :
    R.Told full ω e r := by
  obtain ⟨hh, all⟩ := g.seen h fin r
  obtain ⟨S, hS, hv, hrel, hall⟩ := all ω e (.inr (.inl hr))
  obtain ⟨hf, rfl⟩ := g.tight ω e r hr hh S hS (fun a ha hc => hall a ha (.inr ⟨fun q => g.waits _ _ r (.inl hr) (q ▸ (g.adds _ _ a ha).1), hc⟩)) hv
  exact ⟨hf, hrel⟩

/-- **What each add has read, exactly**: the adds of its round that coherence puts before it. -/
theorem numbered (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {ω : Ω} {e : ℕ} {x : E} (hx : x ∈ R.add ω e) :
    ∃ S ⊆ R.add ω e, G.rv x = .num (R.sum ω e S) ∧ ∀ a ∈ R.add ω e, a ∈ S ↔ G.co a x := by
  obtain ⟨S, hS, hv, hrel, hall⟩ := (g.seen h fin x).2 ω e (.inl hx)
  refine ⟨S, hS, hv, fun a ha => ⟨fun haS => ?_, fun hc => hall a ha (.inl hc) fun _ _ _ hr _ => g.told h fin hr⟩⟩
  have hax : a ≠ x := fun q => g.irrefl x (g.relayed (q ▸ hrel a haS))
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (g.ne ω)
  refine (h.wf.co_total a x (g.adds ω e a ha).1 (g.adds ω e x hx).1 ⟨l, (g.mem_fp (g.adds ω e a ha).2.1).2 hl, (g.mem_fp (g.adds ω e x hx).2.1).2 hl⟩ hax).resolve_right fun hc => ?_
  obtain ⟨S', -, -, hrel', hall'⟩ := (g.seen h fin a).2 ω e (.inl ha)
  exact g.irrefl x (g.trans (g.relayed (hrel' x (hall' x hx (.inl hc) fun _ _ _ hr _ => g.told h fin hr))) (g.relayed (hrel a haS)))

/-- What a round leaves: one write holds the whole of round `e`, and comes last of all until then. -/
theorem leaves (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {ω : Ω} {e : ℕ} (hne : (R.add ω e).Nonempty ∨ ∃ e' z, e = e' + 1 ∧ R.wipe ω e' z)
    (heard : ∀ n x, n ≤ 2 * e → R.Use ω n x → R.Heard full x) : ∃ c, (∃ n ≤ 2 * e, R.Use ω n c) ∧ G.Writes c ∧ G.fp c = R.fp ω ∧ ¬G.IsInit c ∧ G.wv c = .num (R.sum ω e (R.add ω e)) ∧
      ∀ b, ∀ l ∈ R.fp ω, G.Writes b → G.In b l → (G.IsInit b ∨ ∃ n ≤ 2 * e, R.Use ω n b) → b ≠ c → G.co b c := by
  by_cases hA : (R.add ω e).Nonempty
  · obtain ⟨c, hcA, hcmax⟩ := g.newest h (fun a ha => ⟨(g.adds ω e a ha).1, (g.adds ω e a ha).2.1⟩) hA
    obtain ⟨hcw, hcf, hci, hcv⟩ := g.adds ω e c hcA
    have hcu : R.Use ω (2 * e) c := .inl ⟨e, rfl, .inl hcA⟩
    refine ⟨c, ⟨_, le_rfl, hcu⟩, hcw, hcf, hci, ?_, fun b l hl hbw hbl hb hbc => ?_⟩
    · obtain ⟨S, hS, hrv, hin⟩ := g.numbered h fin hcA
      have hcS : c ∉ S := fun q => h.wf.co_irrefl c ((hin c hcA).1 q)
      have all : insert c S = R.add ω e := (insert_subset hcA hS).antisymm fun a ha => by
        by_cases hac : a = c
        · exact hac ▸ mem_insert_self _ _
        · exact mem_insert_of_mem ((hin a ha).2 (hcmax a ha hac))
      rw [hcv _ hrv, sum, Nat.mod_add_mod, sum, ← all, sum_insert hcS]
      congr 2; omega
    · have hov : G.Overlap b c := ⟨l, hbl, (g.mem_fp hcf).2 hl⟩
      have earlier {n} (hb : R.Use ω n b) (hn : n < 2 * e) : G.co b c :=
        h.co_of_cause hbw hcw hov hbc ((g.order ω n _ b c hb hcu hn (heard _ c le_rfl hcu)).2.resolve_right fun q => q.1 hbw)
      rcases hb with hi | ⟨n, hn, hb⟩
      · exact h.wf.co_init b c hi hcw hov hbc
      · rcases Nat.lt_or_eq_of_le hn with hn | rfl
        · exact earlier hb hn
        · rcases hb with ⟨e', he, hb | hb⟩ | ⟨e', he, -⟩
          · obtain rfl : e' = e := by omega
            exact hcmax b hb hbc
          · exact (g.waits ω e' b hb hbw).elim
          · omega
  · obtain ⟨e', z₀, rfl, hz₀⟩ := hne.resolve_left hA
    have mem {b} : b ∈ fin.toFinset.filter (R.wipe ω e') ↔ R.wipe ω e' b :=
      ⟨fun q => (mem_filter.1 q).2, fun q => mem_filter.2 ⟨fin.mem_toFinset.2 (g.wipes ω e' b q).2.2.2.1, q⟩⟩
    obtain ⟨z, hz, hmax⟩ := g.newest h (ω := ω) (A := fin.toFinset.filter (R.wipe ω e'))
      (fun a ha => ⟨(g.wipes ω e' a (mem.1 ha)).1, (g.wipes ω e' a (mem.1 ha)).2.2.1⟩) ⟨z₀, mem.2 hz₀⟩
    replace hz := mem.1 hz
    obtain ⟨hzw, -, hzf, hzi, hzv⟩ := g.wipes ω e' z hz
    have hzu : R.Use ω (2 * e' + 1) z := .inr ⟨e', rfl, hz⟩
    refine ⟨z, ⟨_, by omega, hzu⟩, hzw, hzf, hzi, ?_, fun b l hl hbw hbl hb hbz => ?_⟩
    · rw [hzv, not_nonempty_iff_eq_empty.1 hA]; simp [sum]
    · have hov : G.Overlap b z := ⟨l, hbl, (g.mem_fp hzf).2 hl⟩
      rcases hb with hi | ⟨n, hn, hb⟩
      · exact h.wf.co_init b z hi hzw hov hbz
      · by_cases hb' : R.wipe ω e' b
        · exact hmax b (mem.2 hb') hbz
        have hn : n < 2 * e' + 1 := by
          rcases hb with ⟨e, rfl, hb | hb⟩ | ⟨e, rfl, hb⟩
          · rcases Nat.lt_or_eq_of_le (show e ≤ e' + 1 by omega) with q | rfl
            · omega
            · exact (hA ⟨b, hb⟩).elim
          · exact (g.waits ω e b hb hbw).elim
          · rcases Nat.lt_or_eq_of_le (show e ≤ e' by omega) with q | rfl
            · omega
            · exact (hb' hb).elim
        exact h.co_of_cause hbw hzw hov hbz ((g.order ω n _ b z hb hzu hn (heard _ z (by omega) hzu)).2.resolve_right fun q => q.1 hbw)

/-- **The last writes of the word hold the whole of its last round**: where all of round `e` is there, told of what came
before it, and nothing later is, whoever returns every byte from its last write returns the round's sum. -/
theorem final (h : G.Admitted) (fin : Set.Finite {e | ¬G.IsInit e}) {ω : Ω} {e : ℕ} (hne : (R.add ω e).Nonempty)
    (none : ∀ n x, R.Use ω n x → G.Writes x → n ≤ 2 * e) {v : Val}
    (hv : G.Returns (fun w l => l ∈ R.fp ω ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') (R.fp ω) v) : v = .num (R.sum ω e (R.add ω e)) := by
  obtain ⟨c, -, hcw, hcf, -, hwv, last⟩ := g.leaves h fin (.inl hne) fun _ _ _ _ _ _ _ hr _ => g.told h fin hr
  have old {b l} (hl : l ∈ R.fp ω) (hbw : G.Writes b) (hbl : G.In b l) (hbc : b ≠ c) : G.co b c := by
    refine last b l hl hbw hbl ((g.writes ω b l hl hbw hbl).imp_right fun hb => ?_) hbc
    rcases hb with ⟨e', hb⟩ | ⟨e', hb⟩
    exacts [⟨_, none _ b (.inl ⟨e', rfl, .inl hb⟩) hbw, .inl ⟨e', rfl, .inl hb⟩⟩, ⟨_, none _ b (.inr ⟨e', rfl, hb⟩) hbw, .inr ⟨e', rfl, hb⟩⟩]
  have src {l} (hl : l ∈ R.fp ω) : l ∈ R.fp ω ∧ G.Writes c ∧ G.In c l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co c w' :=
    ⟨hl, hcw, (g.mem_fp hcf).2 hl, fun w' hw' hl' q => by
      by_cases hwc : w' = c
      · exact h.wf.co_irrefl c (hwc ▸ q)
      · exact h.co_cycle q (old hl hw' hl' hwc)⟩
  rcases hv with ⟨ho, w, l, ⟨hl, hw, hwl, hmax⟩, rfl⟩ | ⟨⟨n, rfl, hn⟩, parts⟩
  · by_cases hwc : w = c
    · exact hwc ▸ hwv
    · exact (hmax c hcw ((g.mem_fp hcf).2 hl) (old hl hw hwl hwc)).elim
  · obtain ⟨k, hk⟩ := g.bits ω
    have hlt : R.sum ω e (R.add ω e) < R.wrap ω := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [wrap, width_sum hk] at hlt
    rw [width_sum hk] at hn
    congr 1
    refine num_eq_of_parts (k := k) hn hlt fun i hi => ?_
    have hl : (R.fp ω)[i]? = some (R.fp ω)[i] := List.getElem?_eq_getElem hi
    have hkl := hk _ (List.getElem_mem hi)
    have := (parts c _ (src (List.getElem_mem hi))).2 i i _ hl (by rw [hcf]; exact hl) (by rw [hwv, hkl, Val.part])
    rw [hkl, Val.part, Option.some.injEq] at this
    exact this

end Good
end Tally

end Lachesis.Exec
