import Kernels.SparseAttention.PhaseUpdate
import Kernels.SparseAttention.GrantWriter

/-! # Safety of the shared allocation handle -/

namespace Lachesis.SparseAttention.Grant.Handle
open Front History Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {o c : Nat} {e x : H.E}

theorem AccessAt.cover (ho : range o) (site : AccessAt H c e) (read : H.X.Reads e) :
    ∃ x, AccessAt H c x ∧ H.X.Writes x ∧ H.X.In x (sm c o) ∧ x ≠ e ∧ H.X.Cause x e := by
  cases site with
  | write _ _ _ _ he => rw [Reads,acc?,he] at read; cases read
  | @read t i j b v y hc hw lt hb he =>
    obtain ⟨u,l,z,n,hz,base⟩ := warp_grant hw hb
    have last : H.X.CausalPo b e := ⟨H.po hb he (.inl lt),by simp [Exec.allocator,tcgen05,hb,awaited],
      .inl (by simp [tcgen05,hb,awaited,he])⟩
    have cause := H.ok.base_cause (base.trans last.base) (by simp [proxy,hz])
      (by simp [proxy,he]) (by simp [address,hz,he])
    have wr : H.X.Writes z := by simp [Writes,acc?,hz,Op.writes]
    have hit : H.X.In z (sm c o) := by
      rw [In,Exec.fp,hz]
      change sm c o ∈ handle t.1
      unfold range at ho
      exact List.mem_map.mpr ⟨o-229648,List.mem_range.mpr (by omega),
        by rw [hc,Nat.add_sub_of_le ho.1]⟩
    have ne : z ≠ e := by rintro rfl; cases hz.symm.trans he
    exact ⟨_,locate ho (not_init_own hz) (.inr wr) hit,wr,hit,ne,cause⟩

theorem phase (ho : 229648 ≤ o ∧ o < 229652) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (sm c o)) : ¬H.X.mbUpdate e := by
  intro upd
  obtain ⟨rd,_,obj⟩ := H.updating upd
  exact Bool.false_ne_true ((locate ho ni (.inl rd) hit).data.1.symm.trans obj)

theorem secure (he : (k.prog d).Executes H.runs H.X) (ho : 229648 ≤ o ∧ o < 229652) :
    Secure H (sm c o) ((k.prog d).Complete H.runs) := by
  refine Secure.of_data (T := AccessAt H c) H.ok (fun ni hm hit => locate ho ni hm hit) ?_
    (fun a => a.data) ?_ (fun a => a.number) ?_ (fun a _ => a.cover ho)
  · intro w e _ _ init hit
    obtain ⟨l,v,hv⟩ := init
    simp only [In,Exec.fp,hv,List.mem_singleton] at hit
    subst l
    rw [wv,hv,he.initial_value hv]
    rfl
  · intro y site _
    have home : H.X.home (sm c o) = c := by
      obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := H.graph
      rw [eq];rfl
    rw [home]
    cases site with
    | write hc _ _ _ ev | read hc _ _ _ ev =>
      rw [originCta,ev]
      exact (H.graph.own_cta ev).trans hc
  · intro x y a b _ _ wx ne _
    have read : H.X.Reads y := by
      cases b with
      | read _ _ _ _ ev => rw [Reads,acc?,ev];rfl
      | write hc hw hl hr ev =>
        have site := AccessAt.write hc hw hl hr ev
        exact (ne (a.unique site wx (by rw [Writes,ev,acc?,ev];rfl))).elim
    obtain ⟨z,site,wr,_,_,cause⟩ := b.cover ho read
    obtain rfl := a.unique site wx wr
    exact .inl cause

end Lachesis.SparseAttention.Grant.Handle
#print axioms Lachesis.SparseAttention.Grant.Handle.secure
