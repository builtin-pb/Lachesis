import Proofs.Kit.Commit
import Proofs.Kit.Param
import Proofs.Kit.Step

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

theorem Delivers.lt (v : G.Delivers w r q k n) : n < 2^k := by
  obtain ⟨_,_,-,-,-,-,h⟩ := v
  generalize G.wv w = z at h
  cases z <;> try contradiction
  rw [← Option.some.inj h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem data_source (ha : G.Admitted) (ho : (G.rv r).obj = false)
    {x : E} {m : I.Loc} (hx : G.rf x m r) : (G.wv x).obj = false := by
  have ret := ha.wf.rv_wf r (ha.wf.rf_wf _ _ _ hx).2.1
  rcases ret with ⟨h,_⟩ | ⟨_,parts⟩
  · rw [ho] at h; cases h
  exact (parts x m hx).1

theorem Delivers.value (v : G.Delivers w r q k n) (ha : G.Admitted)
    (ho : (G.rv r).obj = false) :
    (G.rv r).part k q = some n := by
  obtain ⟨l,p,h,hw,hr,rfl,hv⟩ := v
  have ret := ha.wf.rv_wf r (ha.wf.rf_wf _ _ _ h).2.1
  rcases ret with ⟨obj,_⟩ | ⟨_,parts⟩
  · rw [ho] at obj; cases obj
  exact (parts w l h).2 q p n hr hw hv

private theorem operand_data (hs : ¬G.Invalid) {i : E} {ls : List I.Loc} {s : Strength Rd}
    {o : AsyncOperand} {z : Val} (hr : G.ev r = .unit i ⟨ls,.read s (.feed o) z⟩)
    (hm : ∀ a, o ≠ .map a true) :
    (G.rv r).obj = false := by
  rw [show G.rv r = z by simp [rv,acc?,hr,Op.rv?]]
  apply Bool.eq_false_iff.mpr
  intro h
  refine hs (.inl ⟨r,⟨.unit,.read s (.feed o) z⟩,by simp [acc?,hr],?_⟩)
  cases o with
  | map a ok => cases ok <;> simp_all [Op.defined]
  | _ => simp [Op.defined,h]

/-- A safe unit operand other than a map always receives data (a map read may return the map's object). The
footprint need not be identical to the writer's, even when the read is of just one location. -/
theorem Delivers.operand (v : G.Delivers w r q k n) (ha : G.Admitted) (hs : ¬G.Invalid)
    {i : E} {ls : List I.Loc} {s : Strength Rd} {o : AsyncOperand} {z : Val}
    (hr : G.ev r = .unit i ⟨ls,.read s (.feed o) z⟩) (hm : ∀ a, o ≠ .map a true := by simp) :
    z.part k q = some n := by
  have he : G.rv r = z := by simp [rv,acc?,hr,Op.rv?]
  rw [← he]
  exact v.value ha (operand_data hs hr hm)

/-- A safe execution supplies a numerical slice to every location of a
unit operand other than a map. The reads-from witness is retained even when we do not yet
know which instruction was the last writer. -/
theorem Admitted.delivered (ha : G.Admitted) (hs : ¬G.Wrong)
    {i : E} {ls : List I.Loc} {s : Strength Rd} {o : AsyncOperand} {z : Val}
    (hr : G.ev r = .unit i ⟨ls,.read s (.feed o) z⟩) (hl : ls[q]? = some l)
    (hm : ∀ a, o ≠ .map a true := by simp) :
    ∃ w n, G.Delivers w r q (G.space l).bits n ∧ z.part (G.space l).bits q = some n := by
  have hv : ¬G.Invalid := fun h => hs (.inr (.inr (.inr (.inl h))))
  have he : G.Reads r := by simp [Reads,acc?,hr,Op.reads]
  have hfp : (G.fp r)[q]? = some l := by simpa only [fp,hr,Ids.mapped_one] using hl
  obtain ⟨w,h⟩ := ha.wf.rf_total r l he (List.mem_of_getElem? hfp)
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp (ha.wf.rf_wf _ _ _ h).2.2.1
  have hd := data_source ha (operand_data hv hr hm) h
  have left : G.wv w ≠ .leftover := fun hw => hs (.inr (.inl
    ⟨r,by simp [obj,acc?,hr,Op.obj],w,l,h,hw⟩))
  obtain ⟨x,hx⟩ : ∃ x, G.wv w = .num x := by
    cases eq : G.wv w <;> rw [eq] at hd left <;> first | contradiction | exact ⟨_,rfl⟩
  have del : G.Delivers w r q (G.space l).bits (bits x ((G.space l).bits*p) (G.space l).bits) :=
    ⟨l,p,h,hp,hfp,rfl,by rw [hx]; rfl⟩
  exact ⟨w,_,del,del.operand ha hv hr hm⟩

/-- A copy preserves significance between its source and destination lists. -/
theorem Delivers.copy {i j : E} {ls fp : List I.Loc} {s : Strength Rd} {o : AsyncOperand} {z : Val}
    (v : G.Delivers w r p k n) (ha : G.Admitted) (hs : ¬G.Invalid)
    (hr : G.ev r = .unit i ⟨ls,.read s (.feed o) z⟩)
    (hc : G.ev y = .unit j ⟨fp,.copy r⟩) (hm : ∀ a, o ≠ .map a true := by simp) :
    (G.wv y).part k p = some n := by
  rw [show G.wv y = z by simp [wv,rv,acc?,hc,hr,Op.rv?]]
  exact v.operand ha hs hr hm

/-- The last writer criterion for a read that may share its location with
its own unit's result. A dependent write cannot feed its operand (D-NTA).
In particular the same MMA's C and D need no fictitious causal order. -/
theorem Admitted.rf_before_result (h : G.Admitted)
    (hr : G.Reads r) (hl : G.In r l) (hn : ¬G.IsNc r)
    (hw : G.Writes w) (hlw : G.In w l) (hwi : ¬G.IsInit w) (hne : w ≠ r)
    (hc : G.Cause w r)
    (others : ∀ x, G.Writes x → G.In x l → ¬G.IsInit x → x ≠ w →
      G.Cause x w ∨ G.Cause r x ∨ G.Dep r x) : G.rf w l r := by
  obtain ⟨y,hy⟩ := h.wf.rf_total r l hr hl
  by_cases he : y = w
  · rwa [← he]
  obtain ⟨hwy,_,hyl,_⟩ := h.wf.rf_wf _ _ _ hy
  by_cases hiy : G.IsInit y
  · exact (h.no_read_init hy hn hiy hw hlw hwi hne hc).elim
  rcases others y hwy hyl hiy he with h₁ | h₂ | h₃
  · exact (h.no_read_overwritten hy hn hw hlw (Ne.symm he) hne hc
      (h.co_of_cause hwy hw ⟨l,hyl,hlw⟩ he h₁)).elim
  · exact (h.not_cause_rf hy hn h₂).elim
  · exact (h.noThinAir y (.tail (.single (.inr (.inr ⟨l,hy⟩))) (.inr h₃))).elim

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
#print axioms Lachesis.Exec.Delivers.operand
#print axioms Lachesis.Exec.Admitted.delivered
#print axioms Lachesis.Exec.Delivers.copy
#print axioms Lachesis.Exec.Admitted.rf_before_result
#print axioms Lachesis.Prog.Executes.unit_write_unique
