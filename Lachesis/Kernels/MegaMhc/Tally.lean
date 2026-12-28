import Kernels.MoeDispatch.Done.Index
import Kernels.MegaMoeEightGpus.Ring2.Source

/-!
# A word that is only ever added to

Every write of the four bytes `ls` is an addition of `A`, or older than all of them (the host's bytes, or a store that zeroes the word). So whatever reads the word whole and atomically reads the start plus what a coherence prefix of `A` adds (`Reader.value`). The prefix is `seen`; it is what the reader follows in execution (`Reader.before`) and, where morally strong, observes (`Reader.sync`), and it holds all that causality or program order puts before the reader (`Reader.has`). An addition is a reader too, and what it has seen are the additions before it (`Tally.seen_eq`).

`Counter` in `Kernels/DeepSeekRouter` is the case of a store's zero and additions of one, without other readers.
-/

namespace Lachesis.MegaMhc
open Exec Classical

variable {I : Ids} {E : Type} {G : Exec I E} {ls : List I.Loc} {A : Finset E} {amount : E → Nat} {v0 c n : Nat} {a b r s w z : E} {l : I.Loc}

/-- `a` adds `c` to the word: an `atom`, a `red` or the unit's access of a `red.async`, of any strength. -/
def Adds (G : Exec I E) (ls : List I.Loc) (a : E) (c : Nat) : Prop :=
  G.fp a = ls ∧ ∃ p s b v, G.acc? a = some ⟨p, .rmw s (.atom (.alu (.add 32)) [c] 4) b v⟩

/-- What `w` writes at `l` is that byte of the number `n`. -/
def Wrote (G : Exec I E) (ls : List I.Loc) (n : Nat) (w : E) (l : I.Loc) : Prop :=
  ∀ i, ls[i]? = some l → ∃ j, (G.fp w)[j]? = some l ∧ (G.wv w).part 8 j = some (bits n (8 * i) 8)

/-- A read of the whole word, atomic with every addition, of whose bytes those not from an addition are `v0`'s. -/
structure Reader (G : Exec I E) (ls : List I.Loc) (A : Finset E) (v0 : Nat) (r : E) : Prop where
  reads : G.Reads r
  fp : G.fp r = ls
  atomic : ∀ a ∈ A, G.AtomicWith a r
  from_ : ∀ w l, G.rf w l r → w ∈ A ∨ Wrote G ls v0 w l

structure Tally (G : Exec I E) (ls : List I.Loc) (A : Finset E) (amount : E → Nat) (v0 : Nat) : Prop where
  four : ls.length = 4
  eight : ∀ l ∈ ls, (G.space l).bits = 8
  start : v0 < 2 ^ 32
  old : ∀ w l, G.Writes w → l ∈ ls → G.In w l → w ∈ A ∨ ∀ a ∈ A, G.co w a
  adds : ∀ a ∈ A, Adds G ls a (amount a)
  reader : ∀ a ∈ A, Reader G ls A v0 a

/-- The additions that `r` has seen: those at or before the write that a byte of it comes from. -/
noncomputable def seen (G : Exec I E) (A : Finset E) (r : E) : Finset E := A.filter fun a => ∃ s l, G.rf s l r ∧ (a = s ∨ G.co a s)

namespace Adds

theorem reads (h : Adds G ls a c) : G.Reads a := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  simp [Exec.Reads, h, Op.reads]

theorem writes (h : Adds G ls a c) : G.Writes a := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  unfold Exec.Writes
  split
  · trivial
  · simp [h, Op.writes]

theorem value (h : Adds G ls a c) (hv : G.rv a = .num n) : G.wv a = .num ((n + c) % 2 ^ 32) := by
  have ni := h.reads.not_init
  obtain ⟨_, _, _, _, v, h⟩ := h
  obtain rfl : v = .num n := by simpa [Exec.rv, h, Op.rv?] using hv
  have e : (Upd.atom (.alu (.add 32)) [c] 4).eval (.num n) = some (.num ((n + c) % 2 ^ 32)) := by
    simp only [Upd.eval, AtomOp.apply, AluOp.apply, show 8 * 4 = 32 from rfl, Nat.mod_mod, Nat.mod_add_mod]
  unfold Exec.wv
  rw [h]
  cases he : G.ev a with
  | init => exact (ni ⟨_, _, he⟩).elim
  | _ => simp only [e, Option.getD_some]

end Adds

/-! ## The start -/

theorem Wrote.whole (hf : G.fp w = ls) (hv : G.wv w = .num n) : Wrote G ls n w l := fun i hi =>
  ⟨i, hf ▸ hi, by rw [hv]; rfl⟩

/-- The host's byte. -/
theorem Wrote.init {x : Nat} (h : G.ev w = .init l (.num x)) (hx : ∀ i, ls[i]? = some l → bits x 0 8 = bits n (8 * i) 8) : Wrote G ls n w l := fun i hi =>
  ⟨0, by simp [Exec.fp, h], by simp [Exec.wv, h, Val.part, hx i hi]⟩

/-- A read of the word whose bytes are each those of `n` returns `n`. -/
theorem returned {src : E → I.Loc → Prop} {v : Val} (four : ls.length = 4) (eight : ∀ l ∈ ls, (G.space l).bits = 8) (hn : n < 2 ^ 32)
    (h : G.Returns src ls v) (mem : ∀ w l, src w l → l ∈ ls) (some_ : ∀ l ∈ ls, ∃ w, src w l) (hs : ∀ w l, src w l → Wrote G ls n w l) : v = .num n := by
  have number : ∀ w l, src w l → (G.wv w).obj = false := fun w l hw => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (mem w l hw)
    obtain ⟨j, _, hj⟩ := hs w l hw i hi
    cases hv : G.wv w <;> simp_all [Val.part, Val.obj]
  rcases h with ⟨ho, w, l, hw, rfl⟩ | ⟨⟨m, rfl, hm⟩, parts⟩
  · rw [number w l hw] at ho; cases ho
  congr 1
  rw [width_sum eight, four] at hm
  refine num_eq_of_parts (k := 8) (len := 4) hm hn fun i hi => ?_
  have hl : ls[i]? = some ls[i] := List.getElem?_eq_getElem (by omega)
  obtain ⟨w, hw⟩ := some_ _ (List.getElem_mem (by omega : i < ls.length))
  obtain ⟨j, hj, hp⟩ := hs w _ hw i hl
  have e := eight _ (List.getElem_mem (by omega : i < ls.length))
  have := (parts w _ hw).2 i j _ hl hj (by rw [e]; exact hp)
  rw [e] at this
  exact Option.some.inj this

namespace Tally
variable (T : Tally G ls A amount v0) (h : G.Admitted)
include T

theorem counted : G.CountedOver ls A where
  ne e := by have := T.four; simp [e] at this
  writes w l hw hl hi := (T.old w l hw hl hi).elim (.inr ∘ .inl) .inl
  rmw a ha := ⟨(T.adds a ha).reads, (T.adds a ha).writes, (T.adds a ha).1, (T.adds a ha).reads.not_init⟩
  atomic a ha b hb := (T.reader b hb).atomic a ha
  uniform := ⟨8, T.eight⟩

theorem byte : ∃ l, l ∈ ls := List.exists_mem_of_ne_nil ls T.counted.ne

theorem overlap (ha : a ∈ A) (hb : b ∈ A) : G.Overlap a b :=
  have ⟨l, hl⟩ := T.byte
  ⟨l, (T.counted.mem_fp ha).2 hl, (T.counted.mem_fp hb).2 hl⟩

include h

theorem trans (ha : a ∈ A) (hr : r ∈ A) (h1 : G.co a b) (h2 : G.co b r) : G.co a r := h.wf.co_trans _ _ _ h1 h2 (T.overlap ha hr)

/-- All sources of a reader are one addition, or none is one. -/
theorem source (R : Reader G ls A v0 r) :
    (∃ s ∈ A, G.ReadsFrom s r ∧ seen G A r = insert s (A.filter (G.co · s)) ∧ s ∉ A.filter (G.co · s)) ∨ (∀ w l, G.rf w l r → w ∉ A) ∧ seen G A r = ∅ := by
  by_cases hs : ∃ s ∈ A, ∃ l, G.rf s l r
  · obtain ⟨s, hs, l, hl⟩ := hs
    have rf : G.ReadsFrom s r := h.readsFrom hl (R.atomic s hs) fun v k hv => by
      obtain ⟨wv, _, iv, ir⟩ := h.wf.rf_wf _ _ _ hv
      exact .inr ((T.old v k wv (R.fp ▸ ir) iv).imp (R.atomic v) (· s hs))
    refine .inl ⟨s, hs, rf, ?_, fun m => h.wf.co_irrefl s (Finset.mem_filter.1 m).2⟩
    ext a
    simp only [seen, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha, s', l', hl', e⟩
      obtain rfl := h.wf.rf_unique _ _ _ _ hl' (rf.2 l' (h.wf.rf_wf _ _ _ hl').2.2.2)
      exact e.imp_right (⟨ha, ·⟩)
    · rintro (rfl | ⟨ha, hc⟩)
      · exact ⟨hs, _, l, hl, .inl rfl⟩
      · exact ⟨ha, _, l, hl, .inr hc⟩
  · have none : ∀ w l, G.rf w l r → w ∉ A := fun w l hl hw => hs ⟨w, hw, l, hl⟩
    refine .inr ⟨none, Finset.filter_eq_empty_iff.2 ?_⟩
    rintro a ha ⟨w, l, hl, rfl | hc⟩
    · exact none _ _ hl ha
    · obtain ⟨ww, _, iw, ir⟩ := h.wf.rf_wf _ _ _ hl
      exact h.co_cycle hc (((T.old w l ww (R.fp ▸ ir) iw).resolve_left (none w l hl)) a ha)

/-- An addition has seen those before it. -/
theorem seen_eq (ha : a ∈ A) : seen G A a = A.filter (G.co · a) := by
  rcases T.source h (T.reader a ha) with ⟨s, hs, hr, e, -⟩ | ⟨no, e⟩ <;> rcases T.counted.pred h ha with ⟨p, hp, _, hall, e', -⟩ | ⟨no', e'⟩ <;>
    obtain ⟨l, hl⟩ := T.byte <;> have hi := (T.counted.mem_fp ha).2 hl
  · obtain rfl := h.wf.rf_unique _ _ _ _ (hr.2 l hi) (hall l hi)
    rw [e, e']
  · exact (no' l s (hr.2 l hi) hs).elim
  · exact (no p l (hall l hi) hp).elim
  · rw [e, e']

/-- **What an addition reads.** -/
theorem value (ha : a ∈ A) : G.rv a = .num ((v0 + ∑ b ∈ A with G.co b a, amount b) % 2 ^ 32) := by
  have wid : (ls.map fun l => (G.space l).bits).sum = 32 := by rw [width_sum T.eight, T.four]
  refine CountedOver.count h T.counted (P := fun S v => v = .num ((v0 + ∑ b ∈ S, amount b) % 2 ^ 32))
    (fun S v e => ⟨_, e, by rw [wid]; exact Nat.mod_lt _ (by decide)⟩) (fun a ha no => ?_) (fun a ha hv => ?_) a ha
  · have R := T.reader a ha
    have ret := h.wf.rv_wf a R.reads
    rw [R.fp] at ret
    rw [Finset.sum_empty, Nat.add_zero, Nat.mod_eq_of_lt T.start]
    refine returned T.four T.eight T.start ret (fun w l hw => R.fp ▸ (h.wf.rf_wf _ _ _ hw).2.2.2)
      (fun l hl => h.wf.rf_total a l R.reads ((T.counted.mem_fp ha).2 hl)) fun w l hw => (R.from_ w l hw).resolve_left (no l w hw)
  · have ne : a ∉ A.filter (G.co · a) := fun m => h.wf.co_irrefl a (Finset.mem_filter.1 m).2
    rw [(T.adds a ha).value hv, Finset.sum_insert ne, Nat.mod_add_mod]
    congr 2; omega

theorem written (ha : a ∈ A) : G.wv a = .num ((v0 + ∑ b ∈ insert a (A.filter (G.co · a)), amount b) % 2 ^ 32) := by
  have ne : a ∉ A.filter (G.co · a) := fun m => h.wf.co_irrefl a (Finset.mem_filter.1 m).2
  rw [(T.adds a ha).value (T.value h ha), Finset.sum_insert ne, Nat.mod_add_mod]
  congr 2; omega

end Tally

namespace Reader
variable (R : Reader G ls A v0 r) (T : Tally G ls A amount v0) (h : G.Admitted)
include R T h

/-- **What a reader reads**: the start and what it has seen. -/
theorem value : G.rv r = .num ((v0 + ∑ a ∈ seen G A r, amount a) % 2 ^ 32) := by
  have ret := h.wf.rv_wf r R.reads
  rw [R.fp] at ret
  refine returned T.four T.eight (Nat.mod_lt _ (by decide)) ret (fun w l hw => R.fp ▸ (h.wf.rf_wf _ _ _ hw).2.2.2)
    (fun l hl => h.wf.rf_total r l R.reads (by rwa [In, R.fp])) fun w l hw => ?_
  rcases T.source h R with ⟨s, hs, hr, e, -⟩ | ⟨no, e⟩
  · obtain rfl := h.wf.rf_unique _ _ _ _ hw (hr.2 l (h.wf.rf_wf _ _ _ hw).2.2.2)
    rw [e]
    exact .whole (T.adds w hs).1 (T.written h hs)
  · rw [e, Finset.sum_empty, Nat.add_zero, Nat.mod_eq_of_lt T.start]
    exact (R.from_ w l hw).resolve_left (no w l hw)

omit R in
/-- What is seen is closed downwards. -/
theorem down (ha : a ∈ seen G A r) (hb : b ∈ A) (hc : G.co b a) : b ∈ seen G A r := by
  obtain ⟨ha, s, l, hl, e⟩ := Finset.mem_filter.1 ha
  refine Finset.mem_filter.2 ⟨hb, s, l, hl, .inr ?_⟩
  rcases e with rfl | e
  · exact hc
  obtain ⟨ws, _, is, _⟩ := h.wf.rf_wf _ _ _ hl
  rcases h.wf.co_wf _ _ e with ⟨_, _, k, ka, ks⟩
  have hk := (T.counted.mem_fp ha).1 ka
  exact h.wf.co_trans _ _ _ hc e ⟨k, (T.counted.mem_fp hb).2 hk, ks⟩

theorem chain (ha : a ∈ seen G A r) : Relation.TransGen (Exec.Ring2.Plan.Link G) a r := by
  rcases T.source h R with ⟨s, hs, hr, e, -⟩ | ⟨-, e⟩
  · rw [e, Finset.mem_insert, Finset.mem_filter] at ha
    exact CountedOver.chain_read h T.counted (ha.elim (· ▸ hs) (·.1)) hs (ha.imp_right (·.2)) hr (R.atomic s hs)
  · simp [e] at ha

/-- What is seen comes before the reader in execution. -/
theorem before (ha : a ∈ seen G A r) : G.Before a r :=
  Relation.TransGen.mono (fun _ _ k => .inr (.inr k.1.1)) _ _ (R.chain T h ha)

theorem obs (ha : a ∈ seen G A r) (hm : G.MorallyStrong a r) : G.Obs a r := .inr ⟨R.chain T h ha, hm⟩

theorem sync (ha : a ∈ seen G A r) (hm : G.MorallyStrong a r) (rel : G.rel a) (head : G.HeadsAcquire r) (acq : G.acq r) : G.Sync a r :=
  .of_obs (R.obs T h ha hm) rel head acq hm fun e => h.time.1 a (by simpa [← e] using R.before T h ha)

/-- **What causality or program order puts before the reader, it has seen.** -/
theorem has (ha : a ∈ A) (hc : a ≠ r ∧ G.Cause a r ∨ G.po a r) : a ∈ seen G A r := by
  obtain ⟨l, hl⟩ := T.byte
  have hr : G.In r l := by rwa [In, R.fp]
  have hal := (T.counted.mem_fp ha).2 hl
  have wa := (T.adds a ha).writes
  obtain ⟨s, hs⟩ := h.wf.rf_total r l R.reads hr
  by_contra no
  have ne : a ≠ s := fun e => no (Finset.mem_filter.2 ⟨ha, s, l, hs, .inl e⟩)
  have nc : ¬G.co a s := fun e => no (Finset.mem_filter.2 ⟨ha, s, l, hs, .inr e⟩)
  rcases hc with ⟨ner, hc⟩ | hp
  · exact nc (h.co_of_cause_rf hs wa hal ne ner hc)
  · have ner := h.po_ne hp
    have hsa := (h.wf.co_total a s wa (h.wf.rf_wf _ _ _ hs).1 ⟨l, hal, (h.wf.rf_wf _ _ _ hs).2.2.1⟩ ne).resolve_left nc
    have at_ := R.atomic a ha
    refine h.scPerLoc {a, r} ?_ ⟨a, .inl rfl⟩ (.tail (b := ⟨r, .inr rfl⟩) (.single (.inl hp)) (.inr (.inr (.inr ⟨s, l, hs, hal, ner.symm, hsa⟩))))
    rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩
    exacts [at_.self, at_, at_.symm, at_.symm.self]

/-- Nothing seen comes after the reader. -/
theorem not_after (hb : G.Before r a) : a ∉ seen G A r := fun ha => h.time.1 _ (hb.trans (R.before T h ha))

end Reader

namespace Tally
variable (T : Tally G ls A amount v0) (h : G.Admitted)
include T h

/-- Execution, causality and program order agree with coherence among the additions. -/
theorem co_of (ha : a ∈ A) (hb : b ∈ A) (hc : a ≠ b ∧ G.Cause a b ∨ G.po a b ∨ G.Before a b) : G.co a b := by
  have R := T.reader b hb
  suffices hc : G.Before a b → G.co a b by
    rcases ‹_ ∨ _› with k | k | k
    · exact (Finset.mem_filter.1 ((T.seen_eq h hb).subset (R.has T h ha (.inl k)))).2
    · exact (Finset.mem_filter.1 ((T.seen_eq h hb).subset (R.has T h ha (.inr k)))).2
    · exact hc k
  intro k
  rcases CountedOver.compare h T.counted ha hb with e | rfl | e
  · exact e
  · exact (h.time.1 _ k).elim
  · exact ((T.reader a ha).not_after T h k (by rw [T.seen_eq h ha]; exact Finset.mem_filter.2 ⟨hb, e⟩)).elim

/-- **The last addition** leaves the start and all that was added. -/
theorem last (ne : A.Nonempty) : ∃ f ∈ A, (∀ a ∈ A, a ≠ f → G.co a f) ∧ G.wv f = .num ((v0 + ∑ a ∈ A, amount a) % 2 ^ 32) := by
  have pos := ne.card_pos
  obtain ⟨f, hf, hk⟩ := CountedOver.card_surj h T.counted (show A.card - 1 < A.card by omega)
  have top : ∀ a ∈ A, a ≠ f → G.co a f := fun a ha na => by
    rcases CountedOver.compare h T.counted ha hf with e | e | e
    · exact e
    · exact (na e).elim
    · have := CountedOver.increasing h T.counted hf ha e
      have := CountedFp.card_lt h ha
      omega
  refine ⟨f, hf, top, ?_⟩
  rw [T.written h hf]
  congr 4
  ext a
  simp only [Finset.mem_insert, Finset.mem_filter]
  exact ⟨fun k => k.elim (· ▸ hf) (·.1), fun ha => (Classical.em (a = f)).imp_right (⟨ha, top a ha ·⟩)⟩

/-- **What the last writes of the word say**, as `Exec.Blocked` asks of a read that waits. -/
theorem settled (ne : A.Nonempty) {v : Val}
    (hv : G.Returns (fun w l => l ∈ ls ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ls v) :
    v = .num ((v0 + ∑ a ∈ A, amount a) % 2 ^ 32) := by
  obtain ⟨f, hf, top, fv⟩ := T.last h ne
  have wf := (T.adds f hf).writes
  refine returned T.four T.eight (Nat.mod_lt _ (by decide)) hv (fun _ _ k => k.1) (fun l hl => ⟨f, hl, wf, (T.counted.mem_fp hf).2 hl, fun w ww iw co => ?_⟩) ?_
  · rcases T.old w l ww hl iw with hw | hw
    · by_cases e : w = f
      · exact h.wf.co_irrefl f (e ▸ co)
      · exact h.co_cycle co (top w hw e)
    · exact h.co_cycle co (hw f hf)
  · rintro w l ⟨hl, ww, iw, hw⟩
    have := hw f wf ((T.counted.mem_fp hf).2 hl)
    have hwA := (T.old w l ww hl iw).resolve_right fun k => this (k f hf)
    obtain rfl : w = f := by_contra fun e => this (top w hwA e)
    exact .whole (T.adds w hf).1 fv

end Tally

/-! ## Where the word starts

From the host's bytes, or from one store that comes before every reader. -/

/-- Where only the additions and the host write the word. -/
theorem Reader.host (rd : G.Reads r) (fp : G.fp r = ls) (at_ : ∀ a ∈ A, G.AtomicWith a r)
    (only : ∀ w l, G.Writes w → l ∈ ls → G.In w l → w ∈ A ∨ G.IsInit w) (init : ∀ w l, G.IsInit w → l ∈ ls → G.In w l → Wrote G ls v0 w l) (h : G.Admitted) :
    Reader G ls A v0 r where
  reads := rd
  fp := fp
  atomic := at_
  from_ w l hw := by
    obtain ⟨ww, _, iw, ir⟩ := h.wf.rf_wf _ _ _ hw
    have hl : l ∈ ls := fp ▸ ir
    exact (only w l ww hl iw).imp_right fun k => init w l k hl iw

theorem Tally.host (h : G.Admitted) (four : ls.length = 4) (eight : ∀ l ∈ ls, (G.space l).bits = 8) (start : v0 < 2 ^ 32)
    (only : ∀ w l, G.Writes w → l ∈ ls → G.In w l → w ∈ A ∨ G.IsInit w) (init : ∀ w l, G.IsInit w → l ∈ ls → G.In w l → Wrote G ls v0 w l)
    (adds : ∀ a ∈ A, Adds G ls a (amount a)) (at_ : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b) : Tally G ls A amount v0 where
  four := four
  eight := eight
  start := start
  adds := adds
  old w l ww hl iw := (only w l ww hl iw).imp_right fun k a ha =>
    h.wf.co_init w a k (adds a ha).writes ⟨l, iw, by rwa [In, (adds a ha).1]⟩ fun e => (adds a ha).reads.not_init (e ▸ k)
  reader a ha := .host (adds a ha).reads (adds a ha).1 (fun b hb => at_ b hb a ha) only init h

/-- Where a store `z` of `v0` comes before the reader. -/
theorem Reader.store (rd : G.Reads r) (fp : G.fp r = ls) (at_ : ∀ a ∈ A, G.AtomicWith a r) (wz : G.Writes z) (nz : ¬G.IsInit z) (fz : G.fp z = ls) (vz : G.wv z = .num v0)
    (only : ∀ w l, G.Writes w → l ∈ ls → G.In w l → w ∈ A ∨ G.IsInit w ∨ w = z) (ne : z ≠ r) (hz : G.Cause z r) (h : G.Admitted) :
    Reader G ls A v0 r where
  reads := rd
  fp := fp
  atomic := at_
  from_ w l hw := by
    obtain ⟨ww, _, iw, ir⟩ := h.wf.rf_wf _ _ _ hw
    have hl : l ∈ ls := fp ▸ ir
    refine (only w l ww hl iw).imp_right ?_
    rintro (k | rfl)
    · exact (h.no_read_init hw k wz (by rwa [In, fz]) nz ne hz).elim
    · exact .whole fz vz

theorem Tally.store (h : G.Admitted) (four : ls.length = 4) (eight : ∀ l ∈ ls, (G.space l).bits = 8) (start : v0 < 2 ^ 32)
    (wz : G.Writes z) (nz : ¬G.IsInit z) (fz : G.fp z = ls) (vz : G.wv z = .num v0) (only : ∀ w l, G.Writes w → l ∈ ls → G.In w l → w ∈ A ∨ G.IsInit w ∨ w = z)
    (adds : ∀ a ∈ A, Adds G ls a (amount a)) (at_ : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b) (first : ∀ a ∈ A, z ≠ a ∧ G.Cause z a) : Tally G ls A amount v0 where
  four := four
  eight := eight
  start := start
  adds := adds
  old w l ww hl iw := (only w l ww hl iw).imp_right fun k a ha => by
    have ia : G.In a l := by rwa [In, (adds a ha).1]
    rcases k with k | rfl
    · exact h.wf.co_init w a k (adds a ha).writes ⟨l, iw, ia⟩ fun e => (adds a ha).reads.not_init (e ▸ k)
    · exact h.co_of_cause ww (adds a ha).writes ⟨l, iw, ia⟩ (first a ha).1 (first a ha).2
  reader a ha := .store (adds a ha).reads (adds a ha).1 (fun b hb => at_ b hb a ha) wz nz fz vz only (first a ha).1 (first a ha).2 h

/-! ## The accesses of one device -/

/-- Accesses of one footprint, both at `.gpu` scope on one device, are morally strong. -/
theorem gpu_strong (sa : G.scope? a = some .gpu) (sb : G.scope? b = some .gpu) (dev : G.deviceOf a = G.deviceOf b) (pa : G.proxy a = .generic) (pb : G.proxy b = .generic)
    (fp : G.SameFp a b) (ad : G.address a = G.address b) : G.MorallyStrong a b :=
  ⟨.inr ⟨by simpa [ScopeIncludes, sa] using dev, by simpa [ScopeIncludes, sb] using dev.symm⟩, pa.trans pb.symm, fun _ _ => ⟨fp, .inl ad⟩⟩

theorem Adds.own {t q k fp sem u v} (he : G.ev a = .own t q k (.acc ⟨fp, .rmw sem (.atom (.alu (.add 32)) [c] 4) u v⟩)) (hf : G.fp a = ls) :
    Adds G ls a c ∧ G.proxy a = .generic :=
  ⟨⟨hf, .thread, sem, u, v, by simp [acc?, he, Op.mapR]⟩, proxy_own he⟩

/-- The unit of a `red.async` adds, in the generic proxy. -/
theorem Adds.unit {i : E} {t q k fp sem u v} (he : G.ev a = .unit i ⟨fp, .rmw sem (.atom (.alu (.add 32)) [c] 4) u v⟩) (hi : G.ev i = .own t q k (.issue .elem)) (hf : G.fp a = ls) :
    Adds G ls a c ∧ G.proxy a = .generic :=
  ⟨⟨hf, .unit, sem, u, v, by simp [acc?, he]⟩, by simp [proxy, he, Op.operand?, asyncOp, hi, AsyncOp.asyncProxy, show AsyncOp.bulk .elem = false from rfl, show AsyncOp.tcgen05 .elem = false from rfl]⟩

/-- A loop's acquiring load at `.gpu` scope: what `Reader`, `Reader.sync` and `gpu_strong` ask of it. -/
theorem poll {t q k fp cond v} (he : G.ev r = .own t q k (.acc ⟨fp, .read (.strong .acquire .gpu) (.wait cond) v⟩)) :
    G.Reads r ∧ G.HeadsAcquire r ∧ G.acq r ∧ G.scope? r = some .gpu ∧ G.proxy r = .generic :=
  ⟨by simp [Exec.Reads, acc?, he, Op.reads], ⟨⟨.thread, .read (.strong .acquire .gpu) (.wait cond) v⟩, by simp [acc?, he, Op.mapR], rfl, fun _ => rfl⟩,
    by simp [Exec.acq, acc?, he, Op.mapR, Op.acq], by simp [Exec.scope?, acc?, he, Op.mapR, Op.scope?], proxy_own he⟩

/-! ## Tickets -/

/-- **Additions of one to a zero** read `0 … |A| − 1`, each number once, in coherence order. -/
theorem Tally.tickets (T : Tally G ls A (fun _ => 1) 0) (h : G.Admitted) (small : A.card < 2 ^ 32) :
    (∀ a ∈ A, G.rv a = .num (G.rank A a) ∧ G.rank A a < A.card) ∧ (∀ a ∈ A, ∀ b ∈ A, G.rank A a = G.rank A b → a = b) ∧
    (∀ k < A.card, ∃ a ∈ A, G.rank A a = k) ∧ ∀ a ∈ A, ∀ b ∈ A, (a ≠ b ∧ G.Cause a b ∨ G.po a b ∨ G.Before a b) → G.rank A a < G.rank A b := by
  refine ⟨fun a ha => ?_, fun a ha b hb => CountedOver.card_inj h T.counted ha hb, fun k hk => CountedOver.card_surj h T.counted hk,
    fun a ha b hb k => CountedOver.increasing h T.counted ha hb (T.co_of h ha hb k)⟩
  have lt : G.rank A a < A.card := CountedFp.card_lt h ha
  refine ⟨?_, lt⟩
  rw [T.value h ha]
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.zero_add]
  exact congrArg _ (Nat.mod_eq_of_lt (lt.trans small))

end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Reader.value
#print axioms Lachesis.MegaMhc.Reader.sync
#print axioms Lachesis.MegaMhc.Reader.has
#print axioms Lachesis.MegaMhc.Tally.settled
#print axioms Lachesis.MegaMhc.Tally.host
#print axioms Lachesis.MegaMhc.Tally.store
#print axioms Lachesis.MegaMhc.Tally.tickets
