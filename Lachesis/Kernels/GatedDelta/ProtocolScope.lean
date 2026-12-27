import Kernels.GatedDelta.ProtocolObject

/-! # The scopes of the updates and waits

The word's bytes identify the CTA even for a unit event, whose home
is determined by its shared destination. Thus all the contributors
at a word synchronize with a returned wait on it. -/

namespace Lachesis.GatedDelta.Protocol.Journal

open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {a q : H.E} {x : MbWord} {m p n : Nat}

private theorem common (c : Nat) {xs : List Loc} (home : Loc → Nat)
    (f : Loc → Bool) (h : ∀ l ∈ xs, home l = c) :
    ((xs.find? f).map home).getD c = c := by
  induction xs with
  | nil => rfl
  | cons l xs ih =>
    cases e : f l
    · simpa [e] using ih (fun _ hl => h _ (.tail _ hl))
    · simpa [e] using h l (.head _)

theorem happened.waitScope (h : J.happened (.wait x m) q) :
    H.X.ctaOf q = c.val ∧ H.X.scope? q = some .cta ∧ H.X.proxy q = .generic := by
  obtain ⟨_,_,mark,here⟩ := h
  obtain ⟨_,he⟩ := mark.record.wait here
  obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
  refine ⟨?_,?_,Exec.proxy_own he⟩
  · simp only [Exec.ctaOf,Exec.thOf,he,cta]
    exact congrArg Fin.val mark.1
  · simp only [Exec.scope?,Exec.acc?,he]; rfl

theorem happened.arrScope (h : J.happened (.arrive x m p) a) :
    H.X.ctaOf a = c.val ∧
      (H.X.scope? a = some .cta ∨ H.X.scope? a = some .cluster) ∧ H.X.proxy a = .generic := by
  obtain ⟨t,_,mark,here⟩ := h
  obtain ⟨_,_,_,_,_,cta,_,_,home,_⟩ := H.graph
  have ct : H.X.cta t = c.val := by rw [cta]; exact congrArg Fin.val mark.1
  cases hs : signal (wp t) x p with
  | none =>
    obtain ⟨_,he⟩ := mark.record.direct hs here
    refine ⟨?_,.inl ?_,Exec.proxy_own he⟩
    · simp only [Exec.ctaOf,Exec.thOf,he]; exact ct
    · simp only [Exec.scope?,Exec.acc?,he]; rfl
  | some j =>
    obtain ⟨_,_,he,hb⟩ := mark.record.unit hs here
    obtain ⟨_,hi⟩ := named_own hb
    refine ⟨?_,.inr ?_,?_⟩
    · simp only [Exec.ctaOf,Exec.thOf,he,hi,ct,Access.signal]
      apply common
      intro l hl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      rw [home]
      exact congrArg Fin.val mark.1
    · simp only [Exec.scope?,Exec.acc?,he]; rfl
    · simp [Exec.proxy,he,Access.signal,Op.operand?,Op.obj]

theorem happened.strong (h : J.happened (.arrive x m p) a) (r : J.happened (.wait x n) q) :
    H.X.MorallyStrong a q := by
  obtain ⟨ca,sa,pa⟩ := h.arrScope
  obtain ⟨cq,sq,pq⟩ := r.waitScope
  refine ⟨.inr ⟨?_,?_⟩,pa.trans pq.symm,fun _ _ => ⟨?_,.inl (by simp)⟩⟩
  · rcases sa with sa | sa <;> simp [Exec.ScopeIncludes,sa,ca,cq,Exec.cluOf]
  · simp [Exec.ScopeIncludes,sq,ca,cq]
  · intro l
    rw [Exec.In,Exec.In,r.waitBytes,h.arrBytes]

end Lachesis.GatedDelta.Protocol.Journal
#print axioms Lachesis.GatedDelta.Protocol.Journal.happened.strong
