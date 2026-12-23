import Proofs.Kit.Facts

/-! # The last write (a check §3, I2), over `Model.lean`'s relations

`LemLast.lean` restated over the one event type: every statement is a check's, over the model's `Exec`,
whose relations are (`Model.lean`); the model states overlap and complete overlap directly (`Overlap`, `SameFp`), so
the proofs read them without `iff` lemmas.

What a read reads, and what a location ends holding, from causality alone; a read here is any but `ld.global.nc`'s,
which causality does not order (`IsNc`, S:6801–6803). Two families:

* **Given an order** (no race premise): a read reads the write `x` causally before it when every other non-initial
  write of its location is causally before `x` or causally after the read (`reads_last`, `rv_last`); it reads an
  initial write when every non-initial write of its location is causally after it (`reads_init`); a write causally
  after every other non-initial write of its location is coherence-last (`co_last`). These rest on `CohCause`
  and well-formedness only, and are what a proof of a value uses: it supplies the order its protocol gives.
* **Race-free** (TensorLean's `drf_read_unique_last_write` and `drf_final_mem_unique_last_write`): with no race, two
  plain conflicting accesses are ordered by causality (`ordered`), so a plain read's source is causally before it
  (`source_cause`) and after every other write causally before the read (`source_last`); a plain read of an initial
  write has every plain non-initial write of its location causally after it (`init_source_after`); and the
  coherence-last write is causally after every other plain write of its location (`final_cause`).

"Plain" is `Race`'s own exemptions, taken as premises of each pair: not parts of one unit (`SameUnit`), not atomic
with each other (`AtomicWith`: morally strong, which includes every pair of one thread, or two operations of one
object's word). A same-thread or morally strong pair is not plain: its order comes from program order or coherence, never from race
freedom. -/

namespace Lachesis.LemLast

open Lachesis Lachesis.Exec

set_option linter.unusedSectionVars false

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {a b r w x : E}

/-! ## Given an order

Per byte: a read returns each byte from one write (`rf w l r`); the value it returns needs every byte from one write of
its footprint (`rv_last`). -/

/-- **The last write.** A read returns byte `l` from `x` when `x` is a write of `l` causally before it and every other
non-initial write of `l` is causally before `x` or causally after the read. -/
theorem reads_last (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r) (hr : ¬G.IsInit r) (hn : ¬G.IsNc r)
    (hx : G.Writes x) (hxl : G.In x l) (hxi : ¬G.IsInit x) (hxr : x ≠ r) (hc : G.Cause x r)
    (hlast : ∀ w', G.Writes w' → G.In w' l → ¬G.IsInit w' → w' ≠ x → w' ≠ r → G.Cause w' x ∨ G.Cause r w') :
    w = x := by
  by_contra hwx
  have hwf := h.wf.rf_wf w l r hrf
  by_cases hwi : G.IsInit w
  · exact h.no_read_init hrf hn hwi hx hxl hxi hxr hc
  · have hwr : w ≠ r := by rintro rfl; exact h.rf_self hrf hr
    have hco := h.co_of_cause_rf hrf hn hx hxl (Ne.symm hwx) hxr hc
    rcases hlast w hwf.1 hwf.2.2.1 hwi hwx hwr with hwx' | hrw
    · exact h.co_cycle hco (h.co_of_cause hwf.1 hx ⟨l, hwf.2.2.1, hxl⟩ hwx hwx')
    · exact h.not_cause_rf hrf hn hrw

/-- `reads_last` as the value read: a write `x` of the read's footprint, causally before it, with every other
non-initial write overlapping the read causally before `x` or causally after the read, is what the read returns. -/
theorem rv_last (h : G.Admitted) (hrd : G.Reads r) (hr : ¬G.IsInit r) (hnc : ¬G.IsNc r) (hx : G.Writes x)
    (hfp : G.fp x = G.fp r) (hxi : ¬G.IsInit x) (hxr : x ≠ r) (hc : G.Cause x r)
    (hlast : ∀ w', G.Writes w' → G.Overlap w' r → ¬G.IsInit w' → w' ≠ x → w' ≠ r → G.Cause w' x ∨ G.Cause r w')
    (hfits : ((G.wv x).obj = true ∧ G.fp r ≠ []) ∨
      ∃ m k, G.wv x = .num m ∧ (∀ l ∈ G.fp r, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp r).length)) :
    G.rv r = G.wv x := by
  refine h.rv_eq hrd (fun l hl => ?_) hfp hfits
  obtain ⟨w, hrf⟩ := h.wf.rf_total r l hrd hl
  obtain rfl := reads_last h hrf hr hnc hx (show l ∈ G.fp x from hfp ▸ hl) hxi hxr hc
    fun w' hw' hl' => hlast w' hw' ⟨l, hl', hl⟩
  exact hrf

/-- A read returns byte `l` from an initial write when every non-initial write of `l` is causally after it. -/
theorem reads_init (h : G.Admitted) {l : I.Loc} (hrf : G.rf w l r) (hr : ¬G.IsInit r) (hn : ¬G.IsNc r)
    (hafter : ∀ w', G.Writes w' → G.In w' l → ¬G.IsInit w' → w' ≠ r → G.Cause r w') : G.IsInit w := by
  by_contra hwi
  have hwf := h.wf.rf_wf w l r hrf
  have hwr : w ≠ r := by rintro rfl; exact h.rf_self hrf hr
  exact h.not_cause_rf hrf hn (hafter w hwf.1 hwf.2.2.1 hwi hwr)

/-- **The final write.** A write causally after every other non-initial write overlapping it is coherence-last. -/
theorem co_last (h : G.Admitted) (hx : G.Writes x) (hxi : ¬G.IsInit x)
    (hlast : ∀ w', G.Writes w' → G.Overlap w' x → ¬G.IsInit w' → w' ≠ x → G.Cause w' x) :
    ∀ w', G.Writes w' → G.Overlap w' x → w' ≠ x → G.co w' x := by
  intro w' hw' hl hne
  by_cases hi : G.IsInit w'
  · exact h.wf.co_init w' x hi hx hl hne
  · exact h.co_of_cause hw' hx hl hne (hlast w' hw' hl hi hne)

/-! ## Race-free -/

/-- With no race, two plain conflicting accesses of a byte that are not two writes of one number (`SameWrite`) are
ordered by causality. -/
theorem ordered (hrace : ¬G.Race) (ma : G.IsMemOp a) (mb : G.IsMemOp b) (ia : ¬G.IsInit a) (ib : ¬G.IsInit b)
    {l : I.Loc} (hla : G.In a l) (hlb : G.In b l) (hw : G.Writes a ∨ G.Writes b) (hu : ¬G.SameUnit a b)
    (hat : ¬G.AtomicWith a b) (hs : ¬G.SameWrite a b) :
    G.Cause a b ∨ G.Cause b a := by
  by_contra hc
  exact hrace (Exec.race_of ma mb ia ib hla hlb hw hu hat (fun e => hc (.inl e)) (fun e => hc (.inr e)) hs)

/-- With no race, a plain read's non-initial source is causally before it. -/
theorem source_cause (h : G.Admitted) (hrace : ¬G.Race) {l : I.Loc} (hrf : G.rf w l r) (hr : ¬G.IsInit r)
    (hn : ¬G.IsNc r) (hwi : ¬G.IsInit w) (hu : ¬G.SameUnit w r) (hat : ¬G.AtomicWith w r) : G.Cause w r := by
  have hwf := h.wf.rf_wf w l r hrf
  rcases ordered hrace (.inr hwf.1) (.inl hwf.2.1) hwi hr hwf.2.2.1 hwf.2.2.2 (.inl hwf.1) hu hat
      (Exec.not_sameWrite_of_reads (.inr hwf.2.1)) with hc | hc
  · exact hc
  · exact (h.not_cause_rf hrf hn hc).elim

/-- **The last write, race-free.** With no race, a read's non-initial source of byte `l` is causally after every other
non-initial write of `l` causally before the read that is plain with it and is not a write of its number. -/
theorem source_last (h : G.Admitted) (hrace : ¬G.Race) {l : I.Loc} (hrf : G.rf w l r) (hr : ¬G.IsInit r)
    (hn : ¬G.IsNc r) (hwi : ¬G.IsInit w) {w' : E} (hw' : G.Writes w') (hl' : G.In w' l) (hi' : ¬G.IsInit w')
    (hne : w' ≠ w) (hne' : w' ≠ r) (hc : G.Cause w' r) (hu : ¬G.SameUnit w' w) (hat : ¬G.AtomicWith w' w)
    (hs : ¬G.SameWrite w' w) : G.Cause w' w := by
  have hwf := h.wf.rf_wf w l r hrf
  have hco := h.co_of_cause_rf hrf hn hw' hl' hne hne' hc
  rcases ordered hrace (.inr hw') (.inr hwf.1) hi' hwi hl' hwf.2.2.1 (.inl hw') hu hat hs with hc' | hc'
  · exact hc'
  · exact (h.co_cycle hco (h.co_of_cause hwf.1 hw' ⟨l, hwf.2.2.1, hl'⟩ hne.symm hc')).elim

/-- With no race, a read of byte `l` from an initial write has every non-initial write of `l` plain with it causally
after it. -/
theorem init_source_after (h : G.Admitted) (hrace : ¬G.Race) {l : I.Loc} (hrf : G.rf w l r) (hr : ¬G.IsInit r)
    (hn : ¬G.IsNc r) (hwi : G.IsInit w) {w' : E} (hw' : G.Writes w') (hl' : G.In w' l) (hi' : ¬G.IsInit w')
    (hne' : w' ≠ r) (hu : ¬G.SameUnit w' r) (hat : ¬G.AtomicWith w' r) : G.Cause r w' := by
  have hwf := h.wf.rf_wf w l r hrf
  rcases ordered hrace (.inr hw') (.inl hwf.2.1) hi' hr hl' hwf.2.2.2 (.inl hw') hu hat
      (Exec.not_sameWrite_of_reads (.inr hwf.2.1)) with hc | hc
  · exact (h.no_read_init hrf hn hwi hw' hl' hi' hne' hc).elim
  · exact hc

/-- **The final write, race-free.** With no race, a coherence-last non-initial write of byte `l` is causally after
every other non-initial write of `l` plain with it that is not a write of its number. -/
theorem final_cause (h : G.Admitted) (hrace : ¬G.Race) (hx : G.Writes x) (hxi : ¬G.IsInit x) (hmax : ∀ w', ¬G.co x w')
    {l : I.Loc} (hxl : G.In x l) {w' : E} (hw' : G.Writes w') (hl' : G.In w' l) (hi' : ¬G.IsInit w') (hne : w' ≠ x)
    (hu : ¬G.SameUnit w' x) (hat : ¬G.AtomicWith w' x) (hs : ¬G.SameWrite w' x) : G.Cause w' x := by
  rcases ordered hrace (.inr hw') (.inr hx) hi' hxi hl' hxl (.inl hw') hu hat hs with hc | hc
  · exact hc
  · exact (hmax w' (h.co_of_cause hx hw' ⟨l, hxl, hl'⟩ hne.symm hc)).elim


end Lachesis.LemLast

#print axioms Lachesis.LemLast.reads_last
#print axioms Lachesis.LemLast.rv_last
#print axioms Lachesis.LemLast.reads_init
#print axioms Lachesis.LemLast.co_last
#print axioms Lachesis.LemLast.ordered
#print axioms Lachesis.LemLast.source_cause
#print axioms Lachesis.LemLast.source_last
#print axioms Lachesis.LemLast.init_source_after
#print axioms Lachesis.LemLast.final_cause
