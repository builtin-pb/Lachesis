import Proofs.Kit.Path

/-!
# What passes from one launch to the next, in any execution

A launch's start, and a `griddepcontrol.wait`, stand between what other launches did and what their own threads do after them. Here is what follows for causality and for time, for any program of launches. -/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {x y f w a b c g i u v : E}

/-- No instruction of the tensor cores' has a part in the event: it is none of theirs, and if a copy's work, no signal. -/
def Plain (G : Exec I E) (e : E) : Prop := G.tcgen05 e = false ∧ ∀ i, G.issueOf e = some i → G.tcgen05 i = false ∧ G.obj e = false

/-- `b` comes after `w` in its thread, or is the work of what does. -/
def Later (G : Exec I E) (w b : E) : Prop := G.po w b ∨ ∃ i, G.issueOf b = some i ∧ G.po w i

/-- A wait of a thread's for other launches: the start of its own, or a `griddepcontrol.wait`. -/
def Awaits (G : Exec I E) (w : E) : Prop := ∃ t r k d, G.ev w = .own t r k (.asyncWait d) ∧ (d = .start ∨ d = .grid)

theorem Awaits.plain (h : G.Awaits w) : G.tcgen05 w = false := by
  obtain ⟨t, r, k, d, h, rfl | rfl⟩ := h <;> simp [tcgen05, h]
theorem Awaits.reads (h : G.Awaits w) : ¬G.Reads w := by
  obtain ⟨t, r, k, d, h, -⟩ := h
  simp [Reads, acc?, h]
theorem IsStart.awaits (h : G.IsStart w) : G.Awaits w := by
  obtain ⟨t, r, k, h⟩ := h; exact ⟨t, r, k, _, h, .inl rfl⟩

theorem ctaOf_own {t : I.Th} {r : I.Rec} {k : Nat} {z : Ev I.Loc} (h : G.ev a = .own t r k z) : G.ctaOf a = G.cta t := by
  simp [ctaOf, thOf, h]

/-- Later work of a thread, but the tensor cores', follows whatever comes before `w`. -/
theorem Later.path (h : G.Later w b) (hw : G.tcgen05 w = false) (hb : G.Plain b) : G.BasePath w b := by
  rcases h with h | ⟨i, hi, h⟩
  · exact (CausalPo.ordinary h hw hb.1).base
  · obtain ⟨h1, h2⟩ := hb.2 i hi
    exact (CausalPo.ordinary h hw h1).base.trans (IssueEdge.base ⟨h2, hi⟩)

/-- `w`'s block is the one that `b` acts for. -/
theorem Later.origin (h : G.Later w b) : G.ctaOf w ∈ [G.ctaOf b, G.originCta b] := by
  have on {i} (h : G.po w i) : G.ctaOf w = G.ctaOf i := by
    obtain ⟨t, r, r', k, k', _, _, h1, h2, -⟩ := h
    rw [ctaOf_own h1, ctaOf_own h2]
  rcases h with h | ⟨i, hi, h⟩
  · rw [on h]; exact .head _
  · have : G.originCta b = G.ctaOf i := by
      unfold issueOf at hi
      unfold originCta
      cases hb : G.ev b <;> rw [hb] at hi <;> cases hi
      rfl
    rw [on h, this]; exact .tail _ (.head _)

/-! ## A start -/

/-- `x` has come, by way of the starts of launches, to the start `w` of a later one. -/
structure Come (G : Exec I E) (x w : E) : Prop where
  start : G.IsStart w
  first : ∃ f, G.IsStart f ∧ G.AfterGrid x f ∧ Relation.ReflTransGen G.BaseEdge f w
  time : G.Before x w

theorem along_of (h : Relation.ReflTransGen G.BaseEdge a b) (x : E) : G.Along x a b := Relation.ReflTransGen.mono (fun _ _ e => e x) _ _ h

/-- What waits for a launch holds its thread's later work, but its reads. -/
theorem AfterGrid.holds (h : G.AfterGrid x w) (hw : G.Awaits w) (l : G.Later w b) (he : G.Effect b ∨ ∃ i, G.issueOf b = some i) : G.Before w b := by
  have hold {i} (p : G.po w i) (e : G.Effect i) : G.Enables w i := .inl ⟨.inr ⟨x, .inr h⟩, p, .inr ⟨e, .inl hw.reads⟩⟩
  have no : ∀ {b i}, G.po w b → G.issueOf b ≠ some i := by
    rintro b i ⟨t, r, r', k, k', _, _, -, h2, -⟩ e
    simp [issueOf, h2] at e
  rcases l with p | ⟨i, hi, p⟩
  · refine .single (.inl (hold p (he.resolve_right ?_)))
    rintro ⟨i, hi⟩; exact no p hi
  · exact .tail (.single (.inl (hold p (.inr (.inr (.inl ⟨b, hi⟩)))))) (.inl (.inr (.inl hi)))

theorem AfterGrid.before (h : G.AfterGrid x w) : G.Before x w := .single (.inl (.inr (.inr (.inr h))))

theorem AfterGrid.edge (h : G.AfterGrid x w) (s : G.IsStart w) : G.BaseEdge x w := fun _ => .inr (.inr (.inr (.inr (.inr (.inl ⟨h, s⟩)))))

theorem Come.of (h : G.AfterGrid x w) (s : G.IsStart w) : G.Come x w := ⟨s, ⟨w, s, h, .refl⟩, h.before⟩

/-- From a start on to the end of its thread, and to the start of the launch that waits for that. -/
theorem Come.next (h : G.Come x u) (some_ : G.AfterGrid y u) (l : G.po u a) (e : G.IsExit a) (ha : G.AfterGrid a w) (s : G.IsStart w) : G.Come x w := by
  obtain ⟨su, ⟨f, h1, h2, h3⟩, ht⟩ := h
  have pa : G.tcgen05 a = false := by obtain ⟨t, r, k, e⟩ := e; simp [tcgen05, e]
  exact ⟨s, ⟨f, h1, h2, .tail (.tail h3 (CausalPo.ordinary l su.awaits.plain pa).edge) (ha.edge s)⟩,
    (ht.trans (some_.holds su.awaits (.inl l) (.inl (.inr (.inr (.inr e)))))).trans ha.before⟩

namespace Come
variable (h : G.Come x w)
include h

/-- **What came before a launch's start reaches all that follows the start**, -/
theorem reach (p : Relation.ReflTransGen G.BaseEdge w b) : G.BaseCause x b := by
  obtain ⟨f, h1, h2, h3⟩ := h.first
  exact ⟨x, .refl, .trans (.single ((h2.edge h1) x)) (along_of (h3.trans p) x)⟩

/-- in any proxy at any address, as a start crosses them: a generic access, wherever it is; -/
theorem generic (p : Relation.ReflTransGen G.BaseEdge w b) (ne : x ≠ b) (gb : G.proxy b = .generic) : G.ProxyPreserved x b := by
  obtain ⟨f, h1, h2, h3⟩ := h.first
  refine ⟨ne, .inr ⟨f, ⟨x, .refl, .single ((h2.edge h1) x)⟩, .inr (.inr (.inl ?_)), .inl ⟨gb, .inr ⟨w, .inr h.start, along_of h3 x, along_of p x⟩⟩⟩⟩
  split
  exacts [h2, h1]

/-- an access past a proxy fence of its own; -/
theorem fenced (p : Relation.ReflTransGen G.BaseEdge w g) (hg : G.ProxyFence g g b) (q : Relation.ReflTransGen G.BaseEdge g b) (ne : x ≠ b) : G.ProxyPreserved x b := by
  obtain ⟨f, h1, h2, h3⟩ := h.first
  refine ⟨ne, .inr ⟨f, ⟨x, .refl, .single ((h2.edge h1) x)⟩, .inr (.inr (.inl ?_)), .inr ⟨g, g, hg, .inr ⟨w, .inr h.start, along_of h3 x, along_of p x⟩, .refl, along_of q x⟩⟩⟩
  split
  exacts [h2, h1]

/-- and all later work of the start's own thread, but the reads of tensor maps and the tensor cores' accesses. -/
theorem later (l : G.Later w b) (hb : G.Plain b) (nt : G.proxy b ≠ .tensormap) (ne : x ≠ b) : G.ProxyPreserved x b := by
  refine h.fenced .refl ⟨l.origin, ?_⟩ (l.path h.start.awaits.plain hb).to_reflTransGen ne
  obtain ⟨t, r, k, hw⟩ := h.start
  rw [hw]; exact ⟨rfl, nt⟩

/-- In time too, for what the later work does and not for what it reads. -/
theorem before (some_ : G.AfterGrid y w) (l : G.Later w b) (he : G.Effect b ∨ ∃ i, G.issueOf b = some i) : G.Before x b :=
  h.time.trans (some_.holds h.start.awaits l he)
end Come

/-! ## A `griddepcontrol.wait` -/

/-- What a launch waits for in its course reaches all that follows the wait. -/
theorem AfterGrid.reach (h : G.AfterGrid x w) (p : Relation.ReflTransGen G.BaseEdge w b) : G.BaseCause x b :=
  ⟨w, .single (.inr (.inr (.inr h))), along_of p x⟩

/-- **It is made visible to the waiting launch**: to every access past the wait, at any address, but an `ld.global.nc`'s and the reads of tensor maps. -/
theorem AfterGrid.visible (h : G.AfterGrid x w) (p : Relation.ReflTransGen G.BaseEdge w b) (hl : G.launchAt w = G.launchAt b) (np : G.proxy b ≠ .tensormap ∧ G.proxy b ≠ .texture) : G.Cause x b :=
  .inr (.inr (.inl ⟨by simpa using np, w, h, along_of p x, hl⟩))

/-- **To another launch it is handed on** past a `fence.proxy.alias`, if it is a generic access: to generic accesses, -/
theorem AfterGrid.handed (h : G.AfterGrid x w) (gx : G.proxy x = .generic) (p : Relation.ReflTransGen G.BaseEdge w a) {t r k} (ha : G.ev a = .own t r k (.fence .aliased))
    (q : Relation.ReflTransGen G.BaseEdge a b) (gb : G.proxy b = .generic) (ne : x ≠ b) : G.ProxyPreserved x b :=
  ⟨ne, .inr ⟨w, h.reach .refl, .inl gx, .inl ⟨gb, .inr ⟨a, .inl ⟨t, r, k, ha⟩, along_of p x, along_of q x⟩⟩⟩⟩

/-! ## From one rank to another: a release at `.sys` that an acquire at `.sys` observes -/

theorem hop_sys (rf : G.ReadsFrom u v) (fp : G.SameFp u v) (pu : G.proxy u = .generic) (pv : G.proxy v = .generic) (su : G.scope? u = some .sys) (sv : G.scope? v = some .sys)
    (nt : G.address u = G.address v ∨ G.thOf u ≠ G.thOf v) : G.Hop u v :=
  ⟨rf, .inr ⟨by simp [ScopeIncludes, su], by simp [ScopeIncludes, sv]⟩, pu.trans pv.symm, fun _ _ => ⟨fp, nt.imp_right (⟨·, su, sv⟩)⟩⟩

/-- **The release's way to the acquire**, whatever the ranks' addresses of the word: `red`s at `.sys` may stand between. -/
theorem sync_sys (o : Relation.TransGen G.Hop u v) (fp : G.SameFp u v) (ru : G.rel u = true) (av : G.acq v = true) (hv : G.HeadsAcquire v)
    (pu : G.proxy u = .generic) (pv : G.proxy v = .generic) (su : G.scope? u = some .sys) (sv : G.scope? v = some .sys)
    (nt : G.address u = G.address v ∨ G.thOf u ≠ G.thOf v) (ne : u ≠ v) (fu : ¬G.IsRestrictedFence u) (fv : ¬G.IsRestrictedFence v) : G.BaseEdge u v :=
  Sync.edge ⟨.inr ⟨u, v, ⟨ru, .inl rfl⟩, .inl o, hv, av, .inl rfl⟩,
    ⟨.inr ⟨by simp [ScopeIncludes, su], by simp [ScopeIncludes, sv]⟩, pu.trans pv.symm, fun _ _ => ⟨fp, nt.imp_right (⟨·, su, sv⟩)⟩⟩, ne⟩ fu fv

end Lachesis.Exec
