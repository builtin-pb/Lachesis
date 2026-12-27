import Kernels.SparseAttention.MmaProfileLifetime
import Kernels.SparseAttention.MmaProfileOrder
import Kernels.SparseAttention.GeometryTransfer
import Kernels.SparseAttention.OutputPublication

/-! # Comparing contested accesses at one physical location

A rank is local to one cell or byte. Several readers can have one
rank. A writer occupies a rank alone. A read of an old accumulator
and the same unit's replacement write need no causal edge.
Coverage is for the events present, including incomplete executions. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {l : Loc} {a b wr rd : E} {i j : Nat}

structure Ranked (X : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) where
  uses : E → Nat → Prop
  present : ∀ {x n}, uses x n → X.IsMemOp x ∧ X.In x l ∧ ¬X.IsInit x
  cover : ∀ x, X.IsMemOp x → X.In x l → ¬X.IsInit x → Memory.Outer X l x ∨ ∃ n, uses x n
  alone : ∀ {x y n}, uses x n → uses y n → X.Writes x → x = y
  earlier : ∀ {x y m n}, uses x m → uses y n → (X.Writes x ∨ X.Writes y) → m < n →
    (X.SameUnit y x → X.Writes x ∨ (X.operand? x).any (· != .acc)) → X.Cause x y

namespace Ranked
variable (R : Ranked X l)

include R in
theorem safe : ¬X.RaceAt l := by
  rintro ⟨a,b,hw,hb,na,nb,ha,hit,hu,weak,ab,ba,_⟩
  have ne := Exec.ne_of_conflict hw na hu weak
  rcases R.cover a (.inr hw) ha na with (first | last) | ⟨i,wa⟩
  · exact ab (first _ hb hit nb ne.symm)
  · exact ba (last _ hb hit nb ne.symm)
  rcases R.cover b hb hit nb with (first | last) | ⟨j,rb⟩
  · exact ba (first _ (.inr hw) ha na ne)
  · exact ab (last _ (.inr hw) ha na ne)
  rcases lt_trichotomy i j with before | rfl | after
  · exact ab (R.earlier wa rb (.inl hw) before (fun _ => .inl hw))
  · exact Exec.ne_of_conflict hw na hu weak (R.alone wa rb hw)
  · exact ba (R.earlier rb wa (.inr hw) after (fun same => .inr (hu same)))

def Clear (i j : Nat) : Prop := ∀ x n, R.uses x n → X.Writes x → i < n → n < j → False

theorem adjacent : R.Clear i (i+1) := by
  intro _ _ _ _ _ _
  omega

theorem exclude (source : R.uses wr i) (target : R.uses rd j)
    (read : ¬X.Writes rd) (clear : R.Clear i j)
    {y : E} (hy : X.Writes y) (hit : X.In y l) (ni : ¬X.IsInit y) (ne : y ≠ wr)
    (other : X.SameUnit y rd → (X.operand? rd).any (· != .acc)) :
    X.Cause y wr ∨ X.Cause rd y := by
  rcases R.cover y (.inr hy) hit ni with (first | last) | ⟨n,compete⟩
  · obtain ⟨mem,here,old⟩ := R.present source
    exact .inl (first _ mem here old ne.symm)
  · obtain ⟨mem,here,old⟩ := R.present target
    exact .inr (last _ mem here old (by rintro rfl; exact read hy))
  rcases lt_trichotomy n i with before | rfl | later
  · exact .inl (R.earlier compete source (.inl hy) before (fun _ => .inl hy))
  · exact (ne (R.alone compete source hy)).elim
  rcases lt_trichotomy j n with after | rfl | middle
  · exact .inr (R.earlier target compete (.inr hy) after (fun same => .inr (other same)))
  · exact (read ((R.alone compete target hy) ▸ hy)).elim
  · exact (clear y n compete hy later middle).elim

theorem last (source : R.uses wr i) (target : R.uses rd j)
    (read : ¬X.Writes rd) (clear : R.Clear i j) : LastCell X wr rd l := by
  intro y hy hit ni ne other
  exact R.exclude source target read clear hy hit ni ne fun ⟨u,yr,rr⟩ =>
    (other ⟨u,rr,yr⟩).elim

theorem transfer (source : R.uses wr i) (target : R.uses rd j) (before : i < j)
    (write : X.Writes wr) (read : ¬X.Writes rd) (direct : (X.operand? rd).any (· != .acc))
    (clear : R.Clear i j) :
    X.Cause wr rd ∧ ∀ y, X.Writes y → X.In y l → ¬X.IsInit y → y ≠ wr →
      X.Cause y wr ∨ X.Cause rd y :=
  ⟨R.earlier source target (.inl write) before (fun _ => .inl write),
    fun _ hy hit ni ne => R.exclude source target read clear hy hit ni ne (fun _ => direct)⟩

end Ranked

theorem between (each : ∀ l, X.In wr l → LastCell X wr rd l) : Between X wr rd := by
  rintro y hy hn ⟨l,hit,inside⟩ ne
  exact each l inside y hy hit hn ne

theorem lastOutput (read : ¬X.Writes rd) (direct : (X.operand? rd).any (· != .acc))
    (each : ∀ l, X.In wr l → ∃ R : Ranked X l, ∃ i, R.uses wr i ∧ R.uses rd (i+1)) :
    Output.Last X wr rd := by
  rintro y hy hn ⟨l,hit,inside⟩ ne
  obtain ⟨R,i,source,target⟩ := each _ inside
  exact R.exclude source target read R.adjacent hy hit hn ne (fun _ => direct)

end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Ranked.safe
#print axioms Lachesis.SparseAttention.Mma.Ranked.last
