import Proofs.Kit.Allocator.History
import Kernels.SparseAttention.GrantPresent
import Kernels.SparseAttention.Secure

/-! # The two answers supplied to the cell allocator

Each grant sees the unheld initial state. A return may cover
columns never used. The allocator consumes them as numbers. -/

namespace Lachesis.SparseAttention.Grant
open Front Exec History

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z : Nat} {e : H.E}

theorem Edge.taken (grant : Edge H c e false) (O : Memory.Order H)
    (he : (k.prog d).Executes H.runs H.X) :
    H.X.rv e = .unheld ∧ (H.X.wv e).obj = false := by
  obtain ⟨_,re,_,ne,_⟩ := grant.kind
  have val := H.ok.read_initial (r := e) (v := .unheld) re ne
    ⟨_,grant.hits (h := 0) (z := 0) (by decide) (by decide)⟩ rfl
    (fun {y l} init hy hl => by
      obtain ⟨_,_,_,_,rfl⟩ := grant.coordinates hl
      obtain ⟨a,v,hv⟩ := init
      simp only [In,Exec.fp,hv,List.mem_singleton] at hy
      subst a
      rw [wv,hv];exact he.initial_value hv)
    (fun {y l} _ ny hy hl diff => by
      obtain ⟨_,_,_,_,rfl⟩ := grant.coordinates hl
      exact grant.first O hl hy ny diff)
  refine ⟨val,?_⟩
  cases grant with
  | @grant _ _ _ _ _ v _ _ _ _ ev =>
    obtain rfl : v = .unheld := by simpa [rv,acc?,ev,Op.mapR] using val
    simp [wv,acc?,ev,Op.mapR,Upd.eval,Val.obj]

theorem Edge.freed (free : Edge H c e true) (O : Memory.Order H)
    (he : (k.prog d).Executes H.runs H.X)
    (num : ∀ {x h z}, H.X.In x (.cell c h z) → H.X.issueOf x ≠ none →
      H.X.Writes x → ∃ n, H.X.wv x = .num n) :
    ∃ n, H.X.rv e = .num n := by
  obtain ⟨_,re,_,ne,_⟩ := free.kind
  obtain ⟨g,grant⟩ := present_return free
  refine (H.ok.wf.rv_wf e re).number fun y l rf => ?_
  obtain ⟨wy,_,hy,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨_,lo,_,hi,rfl⟩ := free.coordinates hl
  have hg := grant.hits lo hi
  have diff : g ≠ e := by
    rintro rfl
    cases grant with
    | grant _ _ _ _ hg =>
      cases free with
      | free _ _ _ _ _ _ he => cases hg.symm.trans he
  by_cases ny : H.X.IsInit y
  · exact (H.ok.no_read_init rf ny grant.kind.2.2.1 hg grant.kind.2.2.2.1 diff
      (grant.first O hg hl ne diff.symm)).elim
  by_cases own : H.X.issueOf y = none
  · obtain ⟨b,site⟩ := edge hy ny own
    cases b
    · exact (site.taken O he).2
    obtain rfl := site.unique free hy hl
    exact (H.ok.rf_self rf ny).elim
  obtain ⟨n,h⟩ := num hy own wy
  rw [h];rfl

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.Edge.freed
