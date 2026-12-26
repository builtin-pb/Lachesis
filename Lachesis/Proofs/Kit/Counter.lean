import Proofs.Kit.Facts
import Mathlib.Data.Finset.Card

/-!
# Kernel proofs: a counted footprint

Many threads add to one word with read-modify-writes, and each acts on the number it read: the last to arrive reads
what all the others wrote (in FlashInfer's radix top-k and PyTorch's reduce kernel, among the kernels studied). The model
states no counter: the word is bytes, its writes are ordered by coherence, and a read-modify-write reads each byte from
the write immediately coherence-before it among those atomic with it (`Exec.Admitted.rmw_source`). These lemmas read the counter
off those axioms, for any program, footprint, scope and update.

**A counted footprint** (`CountedFp fp A`, `Facts.lean`): every write of a byte of `fp` is an initial value, one of
the read-modify-writes `A`, each of footprint `fp`, atomic with each other (`AtomicWith`), or coherence-after all of
them (the last arriver's reset). Each reads every byte from its immediate coherence
predecessor in `A`, or from the initial values (`src`, `pred`), so what each reads is the value for the set of those
coherence-before it (`count`), for any notion of "the value for a set" the initial read starts and each write steps
(`P`): for `atom.add.u32 1` on a zeroed word, the set's size modulo `2^32` (`P S v := ∃ n, v = .num n ∧ n % 2^32 =
S.card % 2^32`: a read of bytes from several writes fixes only the bytes it reads, `Returns`); for a barrier's word,
its arrivals' count or weights (`Exec.bar_count`, `Exec.bar_state`). Here, in an admitted execution:
* `lt_iff`, `card_inj`, `card_surj`: those numbers are `0 … |A| − 1`, each read by exactly one, and the one reading `k`
  is coherence-after exactly those reading less;
* `sync`, `publish`: an earlier one reaches a later one through the reads-from between them, each step atomic
  (`CountedFp.chain`, `Facts.lean`), so where the two are morally strong the later observes the earlier (`Obs`'s second arm), and a release side
  of the earlier one synchronizes with an acquire side of the later one (`Sync`), in either spelling: fences around a
  relaxed atom (`fence.acq_rel` before, `fence.acquire` after, `RelPattern`'s and `AcqPattern`'s fence arms) or `.acq_rel` on
  the atom itself (their `x = w` and `r = y` arms); the scopes are any whose events are morally strong. So what is
  base-before the release side is caused before what is base-after the acquire side (`publish`): a thread's own events
  by program order, the CTA's through a `bar.sync` before the release side and after the acquire side;
* `sync_read`: the same for the acquire side of a read of a later one's write, atomic with it (a spin on the word, as a
  grid barrier's).
-/

namespace Lachesis.Exec

open Classical

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type} {G : Exec I E}

namespace CountedFp

variable {fp : List I.Loc} {A : Finset E}

/-- **Coherence is the count's order**: one is coherence-before another exactly when fewer precede it. -/
theorem lt_iff (h : G.Admitted) (hc : G.CountedFp fp A) {a b : E} (ha : a ∈ A) (hb : b ∈ A) :
    G.co a b ↔ (A.filter (G.co · a)).card < (A.filter (G.co · b)).card := by
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  have hsub : ∀ {a b}, a ∈ A → b ∈ A → G.co a b → A.filter (G.co · a) ⊂ A.filter (G.co · b) := by
    intro a b ha hb hab
    refine ⟨fun x hx => ?_, fun hsup => ?_⟩
    · obtain ⟨hxA, hxa⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hxA, h.wf.co_trans x a b hxa hab ⟨l0, (hc.mem_fp hxA).2 hl0, (hc.mem_fp hb).2 hl0⟩⟩
    · exact h.wf.co_irrefl a (Finset.mem_filter.1 (hsup (Finset.mem_filter.2 ⟨ha, hab⟩))).2
  refine ⟨fun hab => Finset.card_lt_card (hsub ha hb hab), fun hlt => ?_⟩
  by_cases hab : a = b
  · subst hab; exact absurd hlt (lt_irrefl _)
  rcases h.wf.co_total a b (hc.rmw a ha).2.1 (hc.rmw b hb).2.1
      ⟨l0, (hc.mem_fp ha).2 hl0, (hc.mem_fp hb).2 hl0⟩ hab with h1 | h1
  · exact h1
  · exact absurd (Finset.card_lt_card (hsub hb ha h1)) (by omega)

/-- **No two read one count.** -/
theorem card_inj (h : G.Admitted) (hc : G.CountedFp fp A) {a b : E} (ha : a ∈ A) (hb : b ∈ A)
    (he : (A.filter (G.co · a)).card = (A.filter (G.co · b)).card) : a = b := by
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  by_contra hab
  rcases h.wf.co_total a b (hc.rmw a ha).2.1 (hc.rmw b hb).2.1
      ⟨l0, (hc.mem_fp ha).2 hl0, (hc.mem_fp hb).2 hl0⟩ hab with h1 | h1
  · exact absurd ((lt_iff h hc ha hb).1 h1) (by omega)
  · exact absurd ((lt_iff h hc hb ha).1 h1) (by omega)

/-- A count is below the number of read-modify-writes. -/
theorem card_lt (h : G.Admitted) {a : E} (ha : a ∈ A) : (A.filter (G.co · a)).card < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsup =>
    h.wf.co_irrefl a (Finset.mem_filter.1 (hsup ha)).2⟩

/-- **Every count below `|A|` is read**, by exactly one (`card_inj`). -/
theorem card_surj (h : G.Admitted) (hc : G.CountedFp fp A) {k : Nat} (hk : k < A.card) :
    ∃ a ∈ A, (A.filter (G.co · a)).card = k := by
  have hmaps : ∀ a ∈ A, (A.filter (G.co · a)).card ∈ Finset.range A.card :=
    fun a ha => Finset.mem_range.2 (card_lt h ha)
  obtain ⟨a, ha, he⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a ha => (A.filter (G.co · a)).card) hmaps
    (fun a b ha hb he => card_inj h hc ha hb he) (by simp) k (Finset.mem_range.2 hk)
  exact ⟨a, ha, he.symm⟩

/-- **A release side of an earlier one synchronizes with an acquire side of a later one** (`Sync`), where the two are
morally strong and the two sides are distinct and morally strong: in either spelling, fences around a relaxed
read-modify-write or the read-modify-write's own `.release` and `.acquire` (`RelPattern`, `AcqPattern`). -/
theorem sync (h : G.Admitted) (hc : G.CountedFp fp A) {a b x y : E} (ha : a ∈ A) (hb : b ∈ A) (hab : G.co a b)
    (hm : G.MorallyStrong a b) (hx : G.RelPattern x a) (hy : G.AcqPattern b y) (hxy : G.MorallyStrong x y) (hne : x ≠ y) :
    G.Sync x y :=
  ⟨.inr ⟨a, b, hx, .inr ⟨chain h hc a ha b hb hab, hm⟩, hy⟩, hxy, hne⟩

/-- **A release side of one synchronizes with an acquire side of a read of a later one's write** (`Sync`): a read `r`
of a byte `b` wrote, atomic with `b` and morally strong with `a` (an `ld.acquire` spinning on the
word), is reached from `a` through the chain to `b` and its read of `b`. -/
theorem sync_read (h : G.Admitted) (hc : G.CountedFp fp A) {a b r x y : E} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a = b ∨ G.co a b) (hrf : G.ReadsFrom b r) (hbr : G.AtomicWith b r) (hm : G.MorallyStrong a r)
    (hx : G.RelPattern x a) (hy : G.AcqPattern r y) (hxy : G.MorallyStrong x y) (hne : x ≠ y) : G.Sync x y := by
  have hch : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a r := by
    rcases hab with rfl | hab
    · exact .single ⟨hrf, hbr⟩
    · exact .tail (chain h hc a ha b hb hab) ⟨hrf, hbr⟩
  exact ⟨.inr ⟨a, r, hx, .inr ⟨hch, hm⟩, hy⟩, hxy, hne⟩

/-- **What is base-before a release side is caused before what is base-after a later acquire side**: an event at or
base-before (`BasePath`) the release side `x` of an earlier read-modify-write is caused before (`Cause`) an event at or
base-after the acquire side `y` of a later one, where neither side is a restricted fence (`Exec.IsRestrictedFence`), and
both are generic (a thread's events are, `proxy_own`). -/
theorem publish (h : G.Admitted) (hc : G.CountedFp fp A) {a b x y p q : E} (ha : a ∈ A) (hb : b ∈ A)
    (hab : G.co a b) (hm : G.MorallyStrong a b) (hx : G.RelPattern x a) (hy : G.AcqPattern b y)
    (hxy : G.MorallyStrong x y) (hne : x ≠ y) (hxf : ¬G.IsRestrictedFence x) (hyf : ¬G.IsRestrictedFence y)
    (hp : p = x ∨ G.BasePath p x) (hq : q = y ∨ G.BasePath y q) (pp : G.proxy p = .generic) (pq : G.proxy q = .generic)
    (ad : G.address p = G.address q := by simp) : G.Cause p q := by
  have hxyb : G.BasePath x y := (sync h hc ha hb hab hm hx hy hxy hne).base hxf hyf
  have hpy : G.BasePath p y := by
    rcases hp with rfl | hp
    · exact hxyb
    · exact hp.trans hxyb
  refine h.base_cause ?_ pp pq ad
  rcases hq with rfl | hq
  · exact hpy
  · exact hpy.trans hq

end CountedFp

#print axioms CountedFp.publish
#print axioms CountedFp.lt_iff
#print axioms CountedFp.card_inj
#print axioms CountedFp.card_surj
#print axioms CountedFp.sync
#print axioms CountedFp.sync_read

end Lachesis.Exec
