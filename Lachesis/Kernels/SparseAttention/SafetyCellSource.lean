import Kernels.SparseAttention.PhaseUpdate
import Kernels.SparseAttention.SafetyCellUnit
import Kernels.SparseAttention.GrantBoundary

/-! # Data reads cannot obtain initial or allocator values

The writer preceding a read need not be the one it observes. Its
existence suffices to rule out both the initial state and the grant. -/

namespace Lachesis.SparseAttention.Safety
open Front Exec Grant

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z : Nat} {e : H.E}

def EarlierWrite (H : History k d) (c h z : Nat) (e : H.E) :=
  ∃ x, H.X.In x (.cell c h z) ∧ H.X.issueOf x ≠ none ∧ H.X.Writes x ∧ H.X.Cause x e

def Covered (H : History k d) (c h z : Nat) : Prop :=
  ∀ {e}, H.X.In e (.cell c h z) → H.X.issueOf e ≠ none → H.X.Reads e → EarlierWrite H c h z e

theorem noninitial (iss : H.X.issueOf e ≠ none) : ¬H.X.IsInit e := by
  rintro ⟨_,_,init⟩
  exact iss (by rw [issueOf,init])

theorem cell_source (he : (k.prog d).Executes H.runs H.X)
    (bank : ∀ c o, o < 204800 → Sources H (sm c o))
    (O : Memory.Order H) (cover : Covered H c h z) :
    Sources H (.cell c h z) := by
  intro r w plain rf
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  have rs : H.X.issueOf r ≠ none := by
    intro own
    obtain ⟨_,a⟩ := edge hr rd.not_init own
    exact Bool.false_ne_true (plain.symm.trans a.kind.1)
  obtain ⟨x,hx,xs,wx,path⟩ := cover hr rs rd
  have diff : x ≠ r := by rintro rfl; exact (unit_value he bank O.clock hr rs).simple rd wx
  by_cases nw : H.X.IsInit w
  · exact (H.ok.no_read_init rf nw wx hx (noninitial xs) diff path).elim
  by_cases own : H.X.issueOf w = none
  · obtain ⟨b,a⟩ := edge hw nw own
    cases b
    · have ne : x ≠ w := by rintro rfl;exact xs own
      have prior := a.first O hw hx (noninitial xs) ne
      exact (H.ok.no_read_overwritten rf wx hx ne diff path
        (H.ok.co_of_cause wr wx ⟨_,hw,hx⟩ ne.symm prior)).elim
    · have ne : r ≠ w := by rintro rfl;exact rs own
      exact (H.ok.not_cause_rf rf (a.last O hw hr rd.not_init ne)).elim
  obtain ⟨n,val⟩ := (unit_value he bank O.clock hw own).number wr
  rw [val]
  exact ⟨rfl,by simp⟩

theorem cell_phase (O : Memory.Order H) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (.cell c h z)) : ¬H.X.mbUpdate e := by
  intro upd
  by_cases own : H.X.issueOf e = none
  · obtain ⟨_,a⟩ := edge hit ni own
    cases a with
    | grant _ _ _ _ ev | free _ _ _ _ _ _ ev =>
      simp [mbUpdate,upd?,acc?,ev,Op.mapR] at upd
  have obj := Memory.not_object O.clock hit own
  exact Bool.false_ne_true (obj.symm.trans (H.updating upd).2.2)

theorem cell_home (O : Memory.Order H) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (.cell c h z)) : H.X.originCta e = H.X.home (.cell c h z) := by
  have home : H.X.home (.cell c h z) = c := by
    obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := H.graph
    rw [eq];rfl
  rw [home]
  by_cases own : H.X.issueOf e = none
  · obtain ⟨_,a⟩ := edge hit ni own
    cases a with
    | grant hc _ _ _ ev | free hc _ _ _ _ _ ev =>
      rw [originCta,ev]
      exact (H.graph.own_cta ev).trans hc
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_,ten⟩ := Memory.tensor O.clock hit own
  obtain ⟨u,head,iss⟩ := ten.body.head
  obtain ⟨_,ev⟩ := Exec.unitOf_some iss
  rw [originCta,ev]
  exact (H.graph.own_cta head).trans hc.symm

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.cell_source
