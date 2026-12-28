import Kernels.FA4Backward.Main.NamedCover

/-! # The launch supplies each named barrier's initial state

Follow the read-from chain from an active stage back to a launch
initialization, using finiteness and coverage at each step. This works
without assuming that the first arrival or any wait has returned. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c m p : Nat}
  {a q z : H.E} {l : Word} {P : Ring.Plan Word H.E}

theorem Arr.facts (h : Arr D H pos l m p a) :
    H.X.Reads a ∧ H.X.obj a ∧ H.X.fp a = l.bytes ∧ H.X.rel a := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := h
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (loc c b) := by
    unfold loc; infer_instance
  simp [Exec.Reads,obj,acc?,he,arrive,Op.mapR,Op.reads,Op.obj,Upd.obj,fp_own he,
    Ev.fp,lone.byte,Word.bytes,rel,Op.rel]
  <;> rfl

theorem Wait.facts (h : Wait D H pos l m q) :
    H.X.Reads q ∧ H.X.obj q ∧ H.X.fp q = l.bytes ∧ ¬ H.X.Writes q := by
  obtain ⟨c,b,rfl⟩ := h.words
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := h
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (loc c b) := by
    unfold loc; infer_instance
  simp [Exec.Reads,obj,acc?,he,waitFor,Op.mapR,Op.reads,Op.obj,Cond.obj,fp_own he,
    Ev.fp,lone.byte,Word.bytes,Writes,Op.writes]
  <;> rfl

theorem Arr.bytes (h : Arr D H pos l m p a) : H.X.fp a = l.bytes := h.facts.2.2.1

theorem Wait.bytes (h : Wait D H pos l m q) : H.X.fp q = l.bytes := h.facts.2.2.1

private theorem atInit {v v' : Val} (ha : H.X.ev a = .init (loc c b) v)
    (hz : H.X.ev z = .init (loc c b) v') : a = z := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have named : ∀ x val, H.X.ev x = .init (loc c b) val → name x = .init (loc c b) := by
    intro x val hv
    have h := hn x
    rw [hv] at h
    cases hg : name x <;>
      simp [Prog.evAt,hg,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h ⊢
    exact h.1
  exact inj ((named _ _ ha).trans (named _ _ hz).symm)


theorem word (emb : ∀ ⦃t⦄, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (mode : P.mode (.bar c b) = Word.namedMode b)
    (arr : P.arr (.bar c b) = Arr D H pos (.bar c b))
    (wait : P.wait (.bar c b) = Wait D H pos (.bar c b))
    (h : P.Active (.bar c b)) : ∃ z, P.Word H.X (.bar c b) z := by
  have classify {e : H.E} (hl : H.X.In e (loc c b)) (hi : ¬H.X.IsInit e) :
      P.Arr (.bar c b) e ∨ P.Wait (.bar c b) e := by
    rw [Ring.Plan.Arr,Ring.Plan.Wait,arr,wait]
    exact cover emb hl hi
  have facts {e : H.E} (hx : P.Arr (.bar c b) e ∨ P.Wait (.bar c b) e) :
      H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [loc c b] := by
    rw [Ring.Plan.Arr,Ring.Plan.Wait,arr,wait] at hx
    rcases hx with ⟨_,_,ar⟩|⟨_,wa⟩
    · exact ⟨ar.facts.1,ar.facts.2.1,ar.bytes⟩
    exact ⟨wa.facts.1,wa.facts.2.1,wa.bytes⟩
  obtain ⟨a,ha⟩ := h
  have hz : ∃ z, H.X.IsInit z ∧ H.X.In z (loc c b) := by
    refine Ring.Plan.Protocol.induct_before H.ok H.graph.finite_noninitial
      (P:=fun a => P.Arr (.bar c b) a ∨ P.Wait (.bar c b) a →
        ∃ z, H.X.IsInit z ∧ H.X.In z (loc c b)) ?_ a ha
    intro x ih hx
    obtain ⟨hr,_,fp⟩ := facts hx
    obtain ⟨s,hs⟩ := H.ok.wf.rf_total x (loc c b) hr (by simp [In,fp])
    obtain ⟨_,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ hs
    by_cases hi : H.X.IsInit s
    · exact ⟨s,hi,hl⟩
    exact ih s (.single (.inr (.inr ⟨_,hs⟩))) hi (classify hl hi)
  obtain ⟨z,hi,hl⟩ := hz
  obtain ⟨l,v,he⟩ := id hi
  obtain rfl : loc c b = l := by simpa [In,fp,he] using hl
  have same {x : H.E} (hx : P.Arr (.bar c b) x ∨ P.Wait (.bar c b) x) :
      H.X.SameFp x z := by
    intro l
    rw [In,In,(facts hx).2.2]
    simp [fp,he]
  refine ⟨z,⟨_,hl⟩,by simp [Writes,he],by simp [Exec.Reads,acc?,he],?_,?_,
    fun _ _ _ _ _ _ => .inl hi,fun _ h => same (.inl h),fun _ h => same (.inr h),?_⟩
  · have one : 1 < S.launches.length := by simp [D.ls]
    simp only [wv,he,H.graph.initial_value he,mode]
    exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.bar c b) nofun
  · rintro x _ hw ⟨l,h1,h2⟩
    obtain rfl : l = loc c b := by simpa [In,fp,he] using h2
    by_cases ini : H.X.IsInit x
    · obtain ⟨l',v',hx⟩ := ini
      obtain rfl : loc c b = l' := by simpa [In,fp,hx] using h1
      exact .inr (.inl (atInit hx he))
    rcases classify h1 ini with ar | ⟨m,hq⟩
    · exact .inr (.inr ar)
    rw [wait] at hq
    exact (hq.facts.2.2.2 hw).elim
  intro x hx y _ _ _ hf ni
  exact .inr ⟨(facts (.inl hx)).2.1,(facts (classify ((hf _).2 hl) ni)).2.1,
    fun l => (same (.inl hx) l).trans (hf l).symm⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.word
