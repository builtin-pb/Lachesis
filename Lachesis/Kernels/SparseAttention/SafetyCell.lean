import Kernels.SparseAttention.SafetySupplied

/-! # Safety of every Tensor Memory cell -/

namespace Lachesis.SparseAttention.Safety
open Front Exec Grant

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z : Nat} {e : H.E}

section

variable (he : (k.prog d).Executes H.runs H.X)
    (bank : ∀ c o, o < 204800 → Sources H (sm c o))
    (O : Memory.Order H)
include he bank O

private theorem valued (ni : ¬H.X.IsInit e) (hit : H.X.In e (.cell c h z)) (hw : H.X.Writes e) :
    (H.X.wv e).obj = false ∨ Edge H c e true := by
  by_cases own : H.X.issueOf e = none
  · obtain ⟨b,a⟩ := edge hit ni own
    cases b
    · exact .inl (a.taken O he).2
    · exact .inr a
  obtain ⟨_,val⟩ := (unit_value he bank O.clock hit own).number hw
  left
  rw [val];rfl

private theorem overwrite {a b : H.E}
    (co : H.X.co a b) (adj : ∀ x, H.X.co a x → ¬H.X.co x b)
    (obj : (H.X.wv a).obj) (only : H.X.WriteOnly b) (ni : ¬H.X.IsInit b)
    (ha : H.X.In a (.cell c h z)) (hb : H.X.In b (.cell c h z)) : False := by
  have iss : H.X.issueOf b ≠ none := by
    intro own
    obtain ⟨_,site⟩ := edge hb ni own
    exact only.2 site.kind.2.1
  by_cases init : H.X.IsInit a
  · obtain ⟨⟨g,grant⟩,lo,hi⟩ := present O.clock hb iss
    have hg := grant.hits lo hi
    obtain ⟨_,_,wg,ng,own⟩ := grant.kind
    have ne : b ≠ g := by rintro rfl;exact iss own
    exact adj g (H.ok.wf.co_init _ _ init wg ⟨_,ha,hg⟩ (by rintro rfl; exact ng init))
      (H.ok.co_of_cause wg only.1 ⟨_,hg,hb⟩ ne.symm (grant.first O hg hb ni ne))
  have wa := (H.ok.wf.co_wf _ _ co).1
  rcases valued he bank O init ha wa with clear|free
  · rw [clear] at obj; cases obj
  have ne : b ≠ a := by rintro rfl;exact iss free.kind.2.2.2.2
  exact H.ok.co_cycle co (H.ok.co_of_cause only.1 wa ⟨_,hb,ha⟩ ne (free.last O ha hb ni ne))

theorem cell (c h z : Nat) : Secure H (.cell c h z) ((k.prog d).Complete H.runs) := by
  have num : ∀ {x h z}, H.X.In x (.cell c h z) → H.X.issueOf x ≠ none →
      H.X.Writes x → ∃ n, H.X.wv x = .num n :=
    fun hit iss => (unit_value he bank O.clock hit iss).number
  refine ⟨?_,cell_source he bank O (supplied he bank O c h z),?_,
    overwrite he bank O,?_,?_,?_⟩
  · intro a b _ hw hm ni nj ha hb hu
    by_contra! race
    exact O.tensor_safe O.lifetime c h z ⟨a,b,hw,hm,ni,nj,ha,hb,hu,race⟩
  · intro nums e ni hm hit op hop
    by_cases own : H.X.issueOf e = none
    · obtain ⟨b,site⟩ := edge hit ni own
      cases b
      · have val := (site.taken O he).1
        cases site with
        | @grant _ _ _ _ _ v _ _ _ _ ev =>
          simp only [acc?,ev,Option.mem_def,Option.some.injEq] at hop
          subst hop
          obtain rfl : v = .unheld := by simpa [rv,acc?,ev,Op.mapR] using val
          rfl
      · obtain ⟨n,val⟩ := site.freed O he num
        cases site with
        | @free _ _ _ _ v _ _ _ _ _ _ _ ev =>
          simp only [acc?,ev,Option.mem_def,Option.some.injEq] at hop
          subst hop
          obtain rfl : v = .num n := by simpa [rv,acc?,ev,Op.mapR] using val
          rfl
    obtain ⟨ho,_,ok⟩ := (unit_value he bank O.clock hit own).data
    exact ok op hop (fun rd => nums rd ho)
  · intro _ _ _ _ _ _
    rw [H.graph.space];nofun
  · intro _ _ remote
    exact (remote.2.2.2 (cell_home O remote.not_init remote.2.1)).elim
  · intro _ _ a wr ni hit _
    rcases valued he bank O ni hit wr with plain|free
    · cases val : H.X.wv a <;> rw [val] at plain <;> first | rfl | cases plain
    obtain ⟨n,val⟩ := free.freed O he num
    cases free with
    | @free _ _ _ _ v _ _ _ _ _ _ _ ev =>
      obtain rfl : v = .num n := by simpa [rv,acc?,ev,Op.mapR] using val
      simp only [wv,acc?,ev];rfl

end
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.cell
