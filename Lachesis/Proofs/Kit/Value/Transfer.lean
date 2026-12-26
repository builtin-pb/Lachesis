import Proofs.Kit.Events

/-! # Following data through an execution

A write delivers one slice of its number to a position of a read. Both
positions matter. A source byte of a pitched copy can occur at a different
position in a swizzled operand. A cell in a matrix can become the sole
cell of a lane's read. Use the width of the location in either case.
-/

namespace Lachesis.Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {w r y : E} {l : I.Loc}
  {p q k n : Nat}

/-- At significance `q` of read `r`, write `w` supplies the `k` bits of `n`.
The source position and the reads-from edge are witnesses. -/
def Delivers (G : Exec I E) (w r : E) (q k n : Nat) : Prop :=
  ∃ l p, G.rf w l r ∧ (G.fp w)[p]? = some l ∧ (G.fp r)[q]? = some l ∧
    (G.space l).bits = k ∧ (G.wv w).part k p = some n

theorem Delivers.value (v : G.Delivers w r q k n) (ha : G.Admitted)
    (ho : (G.rv r).obj = false) :
    (G.rv r).part k q = some n := by
  obtain ⟨l,p,h,hw,hr,rfl,hv⟩ := v
  have ret := ha.wf.rv_wf r (ha.wf.rf_wf _ _ _ h).2.1
  rcases ret with ⟨obj,_⟩ | ⟨_,parts⟩
  · rw [ho] at obj; cases obj
  exact (parts w l h).2 q p n hr hw hv

end Lachesis.Exec

namespace Lachesis.Prog

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E}
  {t : Th} {n : Nat} {i w w' : E} {l : L} {r : StepOut L} {x : Ev L}

/-- Uniqueness within one unit reduces to the write indices of its record.
The two writes of a clipped copy, for instance, have disjoint footprints. -/
theorem Executes.unit_write_unique (h : P.Executes runs G)
    (hr : (runs t)[n]? = some r) (hi : G.ev i = .own t (t,n) 0 x)
    (one : ∀ (u j k : Nat) (a b : Access L Nat .unit), (r.unit[u]?).bind (·[j]?) = some a → (r.unit[u]?).bind (·[k]?) = some b →
      l ∈ a.fp → l ∈ b.fp → a.op.writes → b.op.writes → ¬a.op.reads → ¬b.op.reads → j = k)
    (hw : G.issueOf w = some i) (hw' : G.issueOf w' = some i)
    (h₁ : G.WriteOnly w) (h₂ : G.WriteOnly w') (hl : G.In w l) (hl' : G.In w' l) :
    w = w' := by
  obtain ⟨name,inj,_,hn,-⟩ := h
  obtain ⟨_,u,he,hname,-⟩ := own_name hn hi
  cases he
  have locate {e : E} (he : G.issueOf e = some i) (hwe : G.WriteOnly e) (hₗ : G.In e l) :
      ∃ j a, name e = .unit t n u j ∧ (r.unit[u]?).bind (·[j]?) = some a ∧
        l ∈ a.fp ∧ a.op.writes ∧ ¬a.op.reads := by
    cases h₀ : G.ev e with
    | unit z a =>
      obtain rfl : z = i := by simpa [Exec.issueOf,h₀] using he
      obtain ⟨_,_,_,_,_,b,hb,hg,ha,hi',hm⟩ := unit_name hn h₀
      rw [hname] at hi'
      cases hi'
      rw [hr] at hg
      cases hg
      refine ⟨_,_,hb,ha,?_,?_⟩
      · rw [← (Access.mk.inj hm).1]
        simpa [Exec.In,Exec.fp,h₀] using hₗ
      have hwr {A B} (o : Op A .unit) (f : A → B) :
          ((o.mapR f).writes ∧ ¬(o.mapR f).reads) ↔ (o.writes ∧ ¬o.reads) := by cases o <;> rfl
      rw [← hwr b.op (Name.unit t n u : Nat → Name Th L),← (Access.mk.inj hm).2,hwr]
      simpa [Exec.WriteOnly,Exec.Writes,Exec.Reads,Exec.acc?,h₀] using hwe
    | _ => simp [Exec.issueOf,h₀] at he
  obtain ⟨j,a,ha,hj,ha',wa,ra⟩ := locate hw h₁ hl
  obtain ⟨k,b,hb,hk,hb',wb,rb⟩ := locate hw' h₂ hl'
  obtain rfl := one u j k a b hj hk ha' hb' wa wb ra rb
  exact inj (ha.trans hb.symm)

end Lachesis.Prog

#print axioms Lachesis.Exec.Delivers.value
#print axioms Lachesis.Prog.Executes.unit_write_unique
