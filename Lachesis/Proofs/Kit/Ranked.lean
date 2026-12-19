import Model.Model
import Mathlib.Data.Finset.Card

/-! # A ranked execution is admitted

An execution has one rank for program order, issues, dependencies (`Exec.Dep`), pipelined pairs and
completions. Dependencies include reads-from, a copy's source, the operands of an MMA result and a unit's map read. A
signal can follow a write in the same unit. Every read takes the last earlier write of each byte,
coherence ranks overlapping writes, and the Fence-SC order ranks SC fences. `Ranked.admitted` derives
all the order axioms. Each witness supplies well-formed reads, their values and `WaitsSatisfied`. -/

set_option linter.dupNamespace false

namespace Lachesis.Ranked

open Lachesis Lachesis.Exec

variable {I : Ids} {E : Type}

/-- A rank that every order of the execution follows. -/
structure Ranked (G : Exec I E) (rk : E → Nat) : Prop where
  ne : ∀ a b, G.Overlap a b → a ≠ b → rk a ≠ rk b
  po : ∀ a b, G.po a b → rk a < rk b
  dep : ∀ a b, G.Dep a b → rk a < rk b
  unit : ∀ u i, G.issueOf u = some i → rk i < rk u
  pipe : ∀ x y, G.Pipe x y → rk x < rk y
  rep : ∀ a s, G.CompletedBy a s → rk a < rk s
  co : ∀ a b, G.co a b ↔ G.Writes a ∧ G.Writes b ∧ G.Overlap a b ∧ rk a < rk b
  sc : ∀ a b, G.sc a b ↔ G.ScFence a ∧ G.ScFence b ∧ rk a < rk b
  sc_ne : ∀ a b, G.ScFence a → G.ScFence b → a ≠ b → rk a ≠ rk b
  last : ∀ w l r, G.rf w l r → ∀ w', G.Writes w' → G.In w' l → rk w' < rk r → w' = w ∨ rk w' < rk w
  init_first : ∀ a b, G.IsInit a → G.Writes b → G.Overlap a b → a ≠ b → rk a < rk b
  rf_wf : ∀ w l r, G.rf w l r → G.Writes w ∧ G.Reads r ∧ G.In w l ∧ G.In r l
  rf_total : ∀ r l, G.Reads r → G.In r l → ∃ w, G.rf w l r
  rf_unique : ∀ w w' l r, G.rf w l r → G.rf w' l r → w = w'
  rv_wf : ∀ r, G.Reads r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)
  waitsSatisfied : G.WaitsSatisfied

namespace Ranked

variable {G : Exec I E} {rk : E → Nat} (h : Ranked G rk)

theorem trans_rank {R : E → E → Prop} (hR : ∀ a b, R a b → rk a < rk b) {x y : E} (ht : Relation.TransGen R x y) :
    rk x < rk y := by
  induction ht with
  | single hh => exact hR _ _ hh
  | tail _ hh ih => exact ih.trans (hR _ _ hh)

include h

theorem rf (w l r) (hwr : G.rf w l r) : rk w < rk r :=
  h.dep w r (.inr (.inr (.inr ⟨l, hwr⟩)))

theorem waits (a b) (hw : G.Enables a b) : rk a < rk b := by
  rcases hw with ⟨-, hp, -⟩ | hu | ⟨hr, -⟩
  · exact h.po _ _ hp
  · exact h.unit _ _ hu
  · exact h.rep _ _ hr

theorem obs {a b : E} (ho : G.Obs a b) : rk a < rk b := by
  rcases ho with ho | ⟨ho, -⟩ <;>
    refine trans_rank ?_ ho <;> exact fun a b e => h.dep a b (.inr (.inr (.inr e.1)))

theorem sync {x y : E} (hs : G.Sync x y) : rk x < rk y := by
  obtain ⟨hsc | ⟨w, r, ⟨-, hrel⟩, ho, ⟨-, -, hacq⟩⟩, -⟩ := hs
  · exact ((h.sc _ _).1 hsc).2.2
  have hxw : rk x ≤ rk w := by
    rcases hrel with rfl | ⟨-, ⟨hpo, -⟩ | ⟨-, i, hi, -, hpo⟩⟩
    · exact le_refl _
    · exact le_of_lt (h.po _ _ hpo)
    · exact le_of_lt ((h.po _ _ hpo).trans (h.unit _ _ hi))
  have hry : rk r ≤ rk y := by
    rcases hacq with rfl | ⟨-, hpo, -⟩
    · exact le_refl _
    · exact le_of_lt (h.po _ _ hpo)
  have := h.obs ho
  omega

theorem bedge {u v : E} (hb : G.BaseEdge u v) : rk u < rk v := by
  rcases hb with hp | ⟨hs, -⟩ | hp | ⟨⟨-, hi⟩, -⟩
  · exact h.po _ _ hp.1
  · exact h.sync hs
  · exact h.pipe _ _ hp
  · exact h.unit _ _ hi

theorem base {u v : E} (hb : G.BasePath u v) : rk u < rk v :=
  trans_rank (fun _ _ e => h.bedge e) hb

omit h in
/-- An optional step of a relation that goes up. -/
theorem refl_rank {R : E → E → Prop} (hR : ∀ a b, R a b → rk a < rk b) {a b : E} (hab : Relation.ReflGen R a b) :
    a = b ∨ rk a < rk b := by
  rcases hab with _ | hab
  · exact .inl rfl
  · exact .inr (hR _ _ hab)

theorem restrictedHop {x y : E} (hi : G.RestrictedSync x y) : rk x < rk y := by
  obtain ⟨f, ⟨-, s, hxs, hsf⟩, hs⟩ := hi
  have := h.sync hs
  have h2 := h.base hsf
  rcases refl_rank (fun _ _ e => h.rep _ _ e) hxs with rfl | h1 <;> omega

theorem tcHop {c f : E} (ht : G.TcHop c f) : rk c < rk f := by
  obtain ⟨-, w, r, ho, -, hp, hw⟩ := ht
  have hcw : rk c ≤ rk w := by
    rcases hw with rfl | ⟨b, hb, -, hbw⟩
    · exact le_refl _
    · exact le_of_lt ((h.base hb).trans (h.po _ _ hbw))
  have := h.obs ho
  have := h.po _ _ hp
  omega

theorem exit_ {x s : E} (he : G.CarriedBy x s) : rk x < rk s := by
  rcases he with hr | hi | ⟨-, c, hc, ht⟩
  · exact h.rep _ _ hr
  · exact h.restrictedHop hi
  · exact (h.rep _ _ hc).trans (trans_rank (fun _ _ e => h.tcHop e) ht)

/-- `BaseCause` goes up, strictly between distinct events. -/
theorem reach {x y : E} (hr : G.BaseCause x y) : x = y ∨ rk x < rk y := by
  obtain ⟨s, i, hs, hi, hb⟩ := hr
  rcases refl_rank (fun _ _ e => h.exit_ e) hs with rfl | h1 <;>
    rcases refl_rank (fun _ _ e => h.base e) hb with rfl | h2 <;>
    rcases refl_rank (fun a b (e : G.IssueEdge a b) => h.unit _ _ e.2) hi with rfl | h3 <;>
    first | exact .inl rfl | (right; omega)

/-- `ProxyPreserved` goes up: its path, of one proxy or through a proxy fence, reaches. -/
theorem ppBase {x y : E} (hp : G.ProxyPreserved x y) : rk x < rk y := by
  obtain ⟨hne, ⟨hr, -⟩ | ⟨-, f, hc, h2⟩⟩ := hp
  · exact (h.reach hr).resolve_left hne
  · have h1 : x = f ∨ rk x < rk f := by
      unfold Exec.Cross at hc
      split at hc
      · obtain ⟨-, -, -, -, -, -, -, -, q, -, -, -, -, -, -, hxq, hqf⟩ := hc
        rcases h.reach hxq with rfl | h1 <;> rcases h.reach hqf with rfl | h2
        exacts [.inl rfl, .inr h2, .inr h1, .inr (h1.trans h2)]
      · exact hc.2.elim (fun p => h.reach p.2) (fun p => .inr (h.rep _ _ p.2))
    rcases h1 with rfl | h1 <;> rcases h.reach h2 with rfl | h2
    · exact absurd rfl hne
    · exact h2
    · exact h1
    · exact h1.trans h2

theorem cause {x y : E} (hc : G.Cause x y) : rk x < rk y := by
  rcases hc with hp | ⟨z, ho, hp⟩ | ⟨-, -, -, i, hi, hr⟩
  · exact h.ppBase hp
  · exact (h.obs ho).trans (h.ppBase hp)
  · rcases h.reach hr with rfl | h1
    · exact h.unit _ _ hi
    · exact h1.trans (h.unit _ _ hi)

/-- A read is ranked before every write of a byte it reads coherence-after its source. -/
theorem fr {w a b : E} {l : I.Loc} (hrf : G.rf w l a) (hb : G.In b l) (hab : a ≠ b)
    (hco : G.co w b) : rk a < rk b := by
  obtain ⟨-, hw, -, hwb⟩ := (h.co _ _).1 hco
  have hov : G.Overlap a b := ⟨l, (h.rf_wf _ _ _ hrf).2.2.2, hb⟩
  have hne := h.ne _ _ hov hab
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · rcases h.last _ _ _ hrf b hw hb hgt with rfl | hlt
    · exact absurd hwb (lt_irrefl _)
    · omega

/-- Communication order goes up. -/
theorem com {a b : E} (hc : G.Com a b) : rk a < rk b := by
  rcases hc with ⟨l, hl⟩ | hco | ⟨w, l, hrf, hb, hab, hco⟩
  · exact h.rf _ _ _ hl
  · exact ((h.co _ _).1 hco).2.2.2
  · exact h.fr hrf hb hab hco

/-- **A ranked execution is admitted.** -/
theorem admitted : G.Admitted := by
  have same {x y} (ha : G.AtomicWith x y) (hx : G.IsMemOp x) (hy : G.IsMemOp y) : G.SameFp x y :=
    ha.elim (fun h => h.2.2 hx hy) (·.2.2)
  refine ⟨⟨h.rf_wf, h.rf_total, h.rf_unique, h.rv_wf, fun a b hab => ?_, fun a ha => ?_, fun a b c hab hbc hac => ?_,
    fun a b ha hb hov hne => ?_, fun a b hi hb hov hne => ?_, fun a b hab => ?_,
    fun a b ha hb _ hne => ?_⟩, fun x hcyc => ?_, h.waitsSatisfied,
    fun a b _ _ hcom hc => lt_asymm (h.com hcom) (h.cause hc), fun x hcyc => ?_,
    fun w l r hrf => ⟨fun hwr => ?_, fun w' hat he hco => ?_⟩, fun S _ x hcyc => ?_⟩
  · obtain ⟨ha, hb, hov, -⟩ := (h.co _ _).1 hab; exact ⟨ha, hb, hov⟩
  · exact lt_irrefl _ ((h.co _ _).1 ha).2.2.2
  · obtain ⟨ha', -, -, h1⟩ := (h.co _ _).1 hab
    obtain ⟨-, hc', -, h2⟩ := (h.co _ _).1 hbc
    exact (h.co _ _).2 ⟨ha', hc', hac, h1.trans h2⟩
  · rcases Nat.lt_or_gt_of_ne (h.ne _ _ hov hne) with hlt | hgt
    · exact .inl ((h.co _ _).2 ⟨ha, hb, hov, hlt⟩)
    · obtain ⟨l, h1, h2⟩ := hov
      exact .inr ((h.co _ _).2 ⟨hb, ha, ⟨l, h2, h1⟩, hgt⟩)
  · have ha : G.Writes a := by obtain ⟨_, _, he⟩ := hi; simp [Exec.Writes, he]
    exact (h.co _ _).2 ⟨ha, hb, hov, h.init_first _ _ hi hb hov hne⟩
  · obtain ⟨ha, hb, -⟩ := (h.sc _ _).1 hab; exact ⟨ha, hb⟩
  · rcases Nat.lt_or_gt_of_ne (h.sc_ne _ _ ha hb hne) with hlt | hgt
    · exact .inl ((h.sc _ _).2 ⟨ha, hb, hlt⟩)
    · exact .inr ((h.sc _ _).2 ⟨hb, ha, hgt⟩)
  · exact lt_irrefl _ (trans_rank (fun a b s => s.elim (h.dep a b) (h.waits a b)) hcyc)
  · exact lt_irrefl _ (h.base hcyc)
  · have hw := (h.rf_wf _ _ _ hrf)
    exact (h.co _ _).2 ⟨hw.1, hwr, ⟨l, hw.2.2.1, hw.2.2.2⟩, h.rf _ _ _ hrf⟩
  · obtain ⟨-, hw', -, h1⟩ := (h.co _ _).1 hco
    have hl' := (same hat (.inl (h.rf_wf _ _ _ hrf).2.1) (.inr hw') l).mp (h.rf_wf _ _ _ hrf).2.2.2
    have hlt : rk w' < rk r := h.com (he.elim (fun c => .inr (.inl c)) .inl)
    rcases h.last _ _ _ hrf w' hw' hl' hlt with rfl | lt
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 lt
  · refine lt_irrefl _ (trans_rank (rk := fun v : S => rk v) ?_ hcyc)
    exact fun a b hab => hab.elim (h.po a b) h.com

end Ranked

end Lachesis.Ranked

#print axioms Lachesis.Ranked.Ranked.obs
#print axioms Lachesis.Ranked.Ranked.sync
#print axioms Lachesis.Ranked.Ranked.bedge
#print axioms Lachesis.Ranked.Ranked.base
#print axioms Lachesis.Ranked.Ranked.restrictedHop
#print axioms Lachesis.Ranked.Ranked.exit_
#print axioms Lachesis.Ranked.Ranked.reach
#print axioms Lachesis.Ranked.Ranked.cause
#print axioms Lachesis.Ranked.Ranked.trans_rank
#print axioms Lachesis.Ranked.Ranked.fr
#print axioms Lachesis.Ranked.Ranked.admitted
