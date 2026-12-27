import Kernels.AllReduce.Bar.Block
import Kernels.AllReduce.Bar.Access
import Kernels.AllReduce.Bar.Poll
import Kernels.AllReduce.Norm.BarRecords
import Kernels.AllReduce.Meet.Cases

/-! # Arrivals and waits are the only accesses at a barrier

An access by a unit would need a nonempty unit list in the barrier record. A meeting itself names its warp's word, even though the record includes both words. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}
    {t : S.Thread} {e : H.E} {o : Option Nat} {c : Nat} {n : Fin 16}

theorem CtaBar.record (b : CtaBar) (N : History.NormPlans P)
    (t : S.Thread) (ht : 8 ≤ t.1.val%16) :
    (P t).recd (b.pos N t ht) = Norm.barrier (S:=S) t b.meeting (b.told N t ht) := by
  cases b
  · exact (N t ht).count_record
  · exact (N t ht).sync_record rfl

namespace History

theorem bar_mem (hl : H.X.In e (o,.bar c n)) (hi : ¬H.X.IsInit e) : H.X.IsMemOp e := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit _ w =>
    obtain ⟨_,op⟩ := w
    cases op <;> simp [IsMemOp,Exec.Reads,Writes,acc?,he,Op.reads,Op.writes]
  | own t q k x =>
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone (o,.bar c n) := inferInstance
    have h : (o,Loc.bar c n) ∈ x.fp := lone.mem.mp (by rwa [In,fp_own he] at hl)
    cases x <;> try contradiction
    case acc a =>
      obtain ⟨_,op⟩ := a
      cases op <;> simp [IsMemOp,Exec.Reads,Writes,acc?,he,Op.mapR,Op.reads,Op.writes]
    case meet l x ins =>
      obtain ⟨i,j,_,hm⟩ := H.own he
      obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨_,hz⟩ := H.issued.1 t
      obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
      obtain ⟨_,eq,_⟩ := Meet.advance step (l:=l) (o:=x) (ins:=ins) ⟨k,j,hx⟩
      simp [Ev.fp,eq,meet] at h

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned)
    (K : PushPlans P) (N : NormPlans P)

private theorem bar_not_poll {i} (hi : i < (P t).cut)
    (hit : touches ((P t).recd i) (o,.bar c n)) (q : Poll.Quiet ((P t).recd i)) : False := by
  rcases hit with ⟨st,hs,a,ha,hl⟩ | ⟨us,hs,_⟩
  · exact ((P t).quiet_data hi q hs ha hl).not_bar
  · rw [q.1] at hs
    contradiction

/-- The claimed word determines the block and which of its two barriers it is. -/
def BarStage (N : NormPlans P) (b : CtaBar) (t : S.Thread)
    (ht : 8 ≤ t.1.val%16) (e : H.E) : Prop :=
  H.X.ev e = .own t (t,b.pos N t ht) 2 (b.arrive (S:=S) t (b.told N t ht)) ∨
    b.waits t.2.2.val ∧
      H.X.ev e = .own t (t,b.pos N t ht) 3 (b.wait (S:=S) t (b.told N t ht))

include K aligned

theorem bar_stage
    (hl : H.X.In e (o,.bar c n)) (hi : ¬H.X.IsInit e) :
    ∃ (t : S.Thread) (ht : 8 ≤ t.1.val%16) (b : CtaBar),
      o = some t.1.val ∧ c = t.2.1.val ∧ n = Norm.part b.meeting ∧ BarStage P N b t ht e := by
  obtain ⟨t,i,lt,hit,src⟩ := access_at P aligned hl hi (bar_mem hl hi)
  have name (ht : 8 ≤ t.1.val%16) (b : CtaBar) (eq : i = b.pos N t ht) :
      o = some t.1.val ∧ c = t.2.1.val ∧ n = Norm.part b.meeting ∧ BarStage P N b t ht e := by
    subst i
    rcases src with ⟨k,x,he,hx⟩|nonempty
    · have recd : Record.Has ((P t).recd (b.pos N t ht)) k x := (P t).own (aligned t) he
      rw [b.record N t ht] at recd
      obtain ⟨ho,hc,hn,hk⟩ := b.named recd hx
      refine ⟨ho,hc,hn,?_⟩
      rcases b.later recd hk with ⟨rfl,rfl⟩|⟨rfl,hw,rfl⟩
      · exact .inl he
      · exact .inr ⟨hw,he⟩
    · rw [b.record N t ht] at nonempty
      exact (nonempty rfl).elim
  rcases bar_cases K N t i lt hit with q|⟨ht,eq|eq⟩
  · exact (bar_not_poll P lt hit q).elim
  · exact ⟨t,ht,.count,name ht .count eq⟩
  · exact ⟨t,ht,.sums,name ht .sums eq⟩

end History
end Lachesis.AllReduce
