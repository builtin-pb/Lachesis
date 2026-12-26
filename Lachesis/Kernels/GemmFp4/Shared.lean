import Proofs.Kit.Matrix.Handoff

/-! # From completion to another asynchronous access to the same shared storage -/
namespace Lachesis.GemmFp4

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {x y i j : E} {d : I.Cta}

/-- The CTA of a shared access is the destination, even for an
instruction issued in a different CTA. -/
structure SharedAccess (G : Exec I E) (d : I.Cta) (x : E) : Prop where
  mem : G.obj x = false
  proxy : G.proxy x = .async
  home : G.ctaOf x = d

theorem shared_access {t : I.Th} {r : I.Rec} {k : Nat}
    {op : AsyncOp} {a : Access I.Loc E .unit} {l : I.Loc}
    (issue : G.ev i = .own t r k (.issue op)) (async : op.asyncProxy = true)
    (ev : G.ev x = .unit i a) (data : a.op.obj = false) (hit : G.In x l)
    (placed : ∀ l' ∈ a.fp, G.space l' = .shared ∧ G.home l' = d)
    (noMap : ∀ b, a.op.operand? ≠ some (.map b) := by simp [Op.operand?]) :
    SharedAccess G d x := by
  refine ⟨(Exec.obj_unit ev).trans data,Exec.proxy_async ev data
    (by rw [Exec.asyncOp,issue]) async (fun l m => by rw [(placed l m).1]; decide) noMap,?_⟩
  rw [Exec.In,Exec.fp,ev] at hit
  obtain ⟨fp,act⟩ := a
  cases fp with
  | nil => simp at hit
  | cons l ls =>
    have here := placed l (List.mem_cons_self ..)
    simp [Exec.ctaOf,Exec.thOf,ev,issue,here.1,here.2]

theorem SharedAccess.before (a : SharedAccess G d x) (b : SharedAccess G d y)
    (ne : x ≠ y) (sent : G.BaseCause x j) (toUnit : G.issueOf y = some j) : G.Cause x y :=
  .inl ((sent.path (Exec.IssueEdge.base ⟨b.mem,toUnit⟩)).one_proxy ne (a.proxy.trans b.proxy.symm) (.inr (a.home.trans b.home.symm)))

#print axioms SharedAccess.before
end Lachesis.GemmFp4
