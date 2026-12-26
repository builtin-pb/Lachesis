import Model.Model

/-!
# A path every operation takes

`Exec.Carries x` is a step of base causality for the operation `x`. Between events no restricted fence touches, a step is
every operation's: `BasePath` is the closure of those, with no operation named, so one proof of a path serves every access
before it (`BaseCause.path`). An operation meets such a path in program order (`CausalPo.base`), at its completion
(`CompletedBy.reach`) or, an allocator's step, at any later event of its thread (`BaseCause.of_allocator`).
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} (G : Exec I E)

/-- A restricted fence, whose synchronization orders its class alone (`Restricts`). -/
def IsRestrictedFence (f : E) : Prop := ∃ t r k c, G.ev f = .own t r k (.fence (.restricted c))

/-- `a` is an access of the operation `i` issued. -/
def IssueEdge (i a : E) : Prop := G.obj a = false ∧ G.issueOf a = some i

/-- A step of base causality that every operation takes. -/
def BaseEdge (u v : E) : Prop := ∀ x, G.Carries x u v

/-- A path that every operation takes. -/
def BasePath : E → E → Prop := Relation.TransGen G.BaseEdge

variable {G} {a b c i s x y : E}

/-- An event that is no restricted fence orders every operation. -/
theorem restricts_all (hf : ¬G.IsRestrictedFence a) (x : E) : G.Restricts a x := by
  unfold Restricts
  split <;> first | trivial | exact absurd ⟨_, _, _, _, ‹_›⟩ hf

theorem not_allocator (ha : G.tcgen05 a = false) : G.allocator a = false := by simp [allocator, ha]

theorem allocator_fence {t : I.Th} {r : I.Rec} {k : Nat} {f : Fence} (h : G.ev a = .own t r k (.fence f)) :
    G.allocator a = false := by simp [allocator, acc?, h]

theorem allocator_wait {t : I.Th} {r : I.Rec} {k : Nat} {w : AsyncWait} (h : G.ev a = .own t r k (.asyncWait w)) :
    G.allocator a = false := by simp [allocator, acc?, h]

theorem allocator_read {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {s : Strength Rd} {u : Use .thread} {v : Val}
    (h : G.ev a = .own t r k (.acc ⟨fp, .read s u v⟩)) : G.allocator a = false := by simp [allocator, tcgen05, h]

/-- Program order as causality counts it, out of no allocator's step (found where the event is known). -/
theorem CausalPo.of (h : G.po a b)
    (k : G.tcgen05 a = G.tcgen05 b ∨ G.tcBeforeFence a ∨ G.tcAfterFence b ∨ G.allocator b)
    (ha : G.allocator a = false := by
      first
      | (apply allocator_fence; assumption)
      | (apply allocator_wait; assumption)
      | (apply allocator_read; assumption)
      | exact not_allocator (by assumption)
      | assumption
      | (simp [allocator, tcgen05, acc?, *]; done)) : G.CausalPo a b := ⟨h, ha, k⟩

/-- Between two ordinary events `CausalPo` is program order. -/
theorem CausalPo.ordinary (h : G.po a b) (ha : G.tcgen05 a = false) (hb : G.tcgen05 b = false) : G.CausalPo a b :=
  ⟨h, not_allocator ha, .inl (ha.trans hb.symm)⟩

/-- Program order as causality counts it is a step of every operation's. -/
theorem CausalPo.edge (h : G.CausalPo a b) : G.BaseEdge a b := fun _ => .inl h

theorem CausalPo.base (h : G.CausalPo a b) : G.BasePath a b := .single h.edge

/-- A synchronization between no restricted fences is a step of every operation's. -/
theorem Sync.edge (h : G.Sync a b) (hf : ¬G.IsRestrictedFence a) (hg : ¬G.IsRestrictedFence b) : G.BaseEdge a b :=
  fun x => .inr (.inl ⟨h, restricts_all hf x, restricts_all hg x⟩)

theorem Sync.base (h : G.Sync a b) (hf : ¬G.IsRestrictedFence a) (hg : ¬G.IsRestrictedFence b) : G.BasePath a b :=
  .single (h.edge hf hg)

theorem Pipe.base (h : G.Pipe a b) : G.BasePath a b := .single fun _ => .inr (.inr (.inr (.inl h)))

/-- An operation's issue reaches its accesses. -/
theorem IssueEdge.base (h : G.IssueEdge i a) : G.BasePath i a :=
  .single fun _ => .inr (.inr (.inr (.inr (.inl ⟨h.2, h.1⟩))))

theorem BasePath.along (h : G.BasePath a b) (x : E) : G.Along x a b :=
  (Relation.TransGen.mono (fun _ _ e => e x) _ _ h).to_reflTransGen

theorem BaseCause.trans (h : G.BaseCause x a) (p : G.Along x a b) : G.BaseCause x b := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, Relation.ReflTransGen.trans h p⟩

/-- What reaches `a` goes on by a path every operation takes. -/
theorem BaseCause.path (h : G.BaseCause x a) (p : G.BasePath a b) : G.BaseCause x b := h.trans (p.along x)

theorem BasePath.reach (h : G.BasePath a b) : G.BaseCause a b := ⟨a, .refl, h.along a⟩

theorem AloneBefore.reach (h : G.AloneBefore x s) : G.BaseCause x s := ⟨s, .single h, .refl⟩

theorem CompletedBy.reach (h : G.CompletedBy x s) : G.BaseCause x s := AloneBefore.reach (.inl h)

theorem Joins.reach (h : G.Joins x s) : G.BaseCause x s := AloneBefore.reach (.inr (.inl h))

/-- An allocator's step precedes every later event of its thread. -/
theorem BaseCause.of_allocator (h : G.po x s) (hx : G.allocator x) : G.BaseCause x s :=
  AloneBefore.reach (.inr (.inr (.inl ⟨hx, h⟩)))

/-- What reaches an event of a thread, no allocator's step, reaches the thread's later allocator steps. -/
theorem BaseCause.to_allocator (h : G.BaseCause x a) (p : G.po a b) (ha : G.allocator a = false) (hb : G.allocator b) :
    G.BaseCause x b := h.path (CausalPo.base ⟨p, ha, .inr (.inr (.inr hb))⟩)

theorem ProxyPreserved.reach (h : G.ProxyPreserved x y) : G.BaseCause x y := by
  have on {f e} (ha : G.Across x y f e) : G.Along x f e := ha.elim (·.2) fun ⟨_, _, h1, h2⟩ => h1.trans h2
  obtain ⟨-, ⟨h, -⟩ | ⟨_, h, -, ⟨-, h1⟩ | ⟨_, _, -, h1, h2, h3⟩⟩⟩ := h
  exacts [h, h.trans (on h1), ((h.trans (on h1)).trans h2).trans h3]

end Lachesis.Exec
