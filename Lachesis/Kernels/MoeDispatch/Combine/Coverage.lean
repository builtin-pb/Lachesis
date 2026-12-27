import Kernels.MoeDispatch.Launch.Exit
import Kernels.MoeDispatch.Combine.Plan
import Kernels.MoeDispatch.Combine.Front
import Kernels.MoeDispatch.Combine.Vectors
import Kernels.MoeDispatch.Exchange.Combine

/-! # Projection of combine paths onto global memory -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}
    {i k : Nat} {e : H.E} {r : Record}

theorem map_access {st : Nat} {v w : Told}
    (hc : t.1.val/8%6 = 5) (hx : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8))
    (hit : Hit H t i k e r)
    (mem : (i,r) ∈ compaction (S:=S) t C (t.1.val/48) (t.1.val%8)
      t.2.2.val st a v w) : Access H t i k e := by
  rcases List.mem_append.mp mem with warp|bar
  case inr =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp bar)
    exact hit.barrier.elim
  split at warp
  case isFalse => contradiction
  simp only [firstWarp,List.mem_append] at warp
  rcases warp with ((idx|vote')|count)|rank'
  · unfold fetchIndex at idx
    split at idx
    case isFalse => contradiction
    rename_i lane
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at idx
    rcases idx with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (hit.field hc).elim
    obtain ⟨stage,ev⟩ := hit.singleton
    exact .index lane hx stage ev
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp vote')
    exact hit.ballot.elim
  · unfold publishCount at count
    split at count
    case isFalse => contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp count)
    exact hit.shared_write.elim
  split at rank'
  case isFalse => contradiction
  rename_i live
  simp only [sourceEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rank'
  rcases rank' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (hit.field hc).elim
  · obtain ⟨stage,ev⟩ := hit.singleton
    exact .rank (Routes.live_lane live) hx stage ev
  · exact (hit.field hc).elim
  · exact hit.shared_write.elim

theorem Plan.last (p : Plan P a) : P.cut ≤ endStep (S:=S) t C a :=
  P.upper (p.front.join p.back)

theorem Plan.initial (p : Plan P a) :
    P.recd (barStep (S:=S) t) = barrier (S:=S) t 0 Site.combineBar p.data.initial :=
  (p.back.path.record (by unfold records; split <;> simp)).2.2

theorem Plan.access (p : Plan P a) (align : P.Aligned) (hc : t.1.val/8%6 = 5)
    (hg : H.Global t i k e) : Access H t i k e := by
  obtain ⟨b,hb,hit⟩ := issued hg
  have seen := align.seen hg.1.choose_spec
  rw [← Option.some.inj ((P.agree _ seen).symm.trans hb)] at hit
  by_cases before : i < barStep (S:=S) t
  · rcases (p.front.path.at_step (Nat.zero_le i) before).2 with eq | mem
    · rw [eq] at hit; exact hit.silent.elim
    exact front_access hc hit mem
  have later : barStep (S:=S) t < i := by
    rcases (Nat.le_of_not_lt before).eq_or_lt with eq|lt
    · rw [← eq,p.initial] at hit; exact hit.barrier.elim
    exact lt
  rcases (p.back.path.at_step later.le (seen.trans_le p.last)).2 with eq | mem
  · rw [eq] at hit; exact hit.silent.elim
  unfold records at mem
  split at mem
  case isFalse =>
    rcases List.mem_cons.mp mem with bar|ex
    · rw [(Prod.mk.inj bar).2] at hit; exact hit.barrier.elim
    rw [(Prod.mk.inj (List.mem_singleton.mp ex)).2] at hit
    exact (hit.empty rfl).elim
  rename_i hn
  unfold active at hn
  have hx : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8) := by
    have := (H.combine_dims t hc).1; omega
  rcases List.mem_append.mp mem with earlier|loops
  · rcases List.mem_append.mp earlier with early|middle
    · rcases List.mem_cons.mp early with bar|param
      · rw [(Prod.mk.inj bar).2] at hit; exact hit.barrier.elim
      rw [(Prod.mk.inj (List.mem_singleton.mp param)).2] at hit
      exact (hit.field hc).elim
    exact map_access hc hx hit middle
  have arrived : H.barAt t (barStep (S:=S) t) := by
    refine ⟨Site.combineBar,0,p.data.initial,?_⟩
    rw [P.agree _ (later.trans seen),p.initial]
    rfl
  exact loop_access hc hx (Routes.compact_valid p.valid) arrived later hit loops

def Plans (H : History S C) : Prop :=
  ∀ {t : S.Thread}, t.1.val/8%6 = 5 →
    ∃ (allow : Record → Prop) (P : H.Prefix t allow) (a : Routes), P.Aligned ∧ Nonempty (Plan P a)

theorem Plans.covers (paths : Plans H) : H.Covers 5 (Access H) := by
  intro t i k e hc hg
  obtain ⟨_,_,_,al,⟨p⟩⟩ := paths hc
  exact p.access al hc hg

theorem Plans.exchange (paths : Plans H) : Exchange.Combines H := by
  intro t j r hr he
  unfold launch at he
  obtain ⟨allow,P,a,al,⟨p⟩⟩ := paths (t:=t) (by omega)
  refine ⟨allow,P,C.rows (t.1.val/48) (t.1.val%8),al,?_⟩
  rw [show r = t.1.val%8 by omega]
  exact ⟨p.toPrelude⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plans.covers
#print axioms Lachesis.Dispatch.Combine.Plans.exchange
