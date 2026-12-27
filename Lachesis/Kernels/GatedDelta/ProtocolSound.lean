import Kernels.GatedDelta.ProtocolAnchor
import Kernels.FA4Causal.Ring.Window

/-! # All the mbarriers of one block

The caller identifies the live initializers and isolates the words.
The same conclusions about updates, successful waits and relaxed
tests apply to prefixes as to complete executions. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring
open scoped Classical

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {a q : H.E} {x : MbWord} {m p : Nat}
    {t : Thread k} {i : Nat} {s : Place k c}

theorem nonordinary (h : x.live) (no : ¬ordinary x) : x = returned := by
  obtain ⟨y,b,j⟩ := x
  simp [ordinary] at no
  obtain ⟨rfl,rfl⟩ := no
  have bound : j < 1 := h.1
  rw [show j = 0 by omega]
  rfl

theorem Place.live {op : MbOp} (h : s.op = op) (kind : op = .wait x m ∨ op = .arrive x m p) :
    x.live := by
  have w : s.tick.channel.word s.tick.back (prior k c s.i + s.tick.j) = x := by
    rcases kind with rfl | rfl
    · rw [Place.op,Tick.op,(s.waiting h).1] at h
      exact (MbOp.wait.inj h).1
    · exact (s.arrived h).2.2.2.1
  subst x
  exact ⟨Nat.mod_lt _ (Channel.depth_pos _),(s.mem.typed s.lt).1⟩

namespace Journal

def tested (J : Journal H c) (x : MbWord) (m : Nat) (q : H.E) : Prop :=
  ∃ t i, J.markAt t i (.wait x m) ∧ name H q = .own t i 0 0

def present (J : Journal H c) (x : MbWord) : Prop :=
  (∃ m p a, J.happened (.arrive x m p) a) ∨ (∃ m q, J.happened (.wait x m) q) ∨
    ∃ m q, J.tested x m q

structure Sound (J : Journal H c) : Prop where
  finite : Set.Finite {e | ¬H.X.IsInit e}
  word : ∀ x, J.present x → ordinary x →
    ∃ z, J.plan.Word H.X x z ∧ ∀ l, H.X.In z l ↔ l ∈ mb c x.off
  state : J.present returned → Nonempty (ReturnWord J)

theorem present.live (h : J.present x) : x.live := by
  rcases h with ⟨_,_,_,ha⟩ | ⟨_,_,hq⟩ | ⟨_,_,_,_,⟨hc,_,here,mark⟩,_⟩
  · obtain ⟨s,_,op⟩ := ha.locate
    exact s.live op (.inr rfl)
  · obtain ⟨s,_,op⟩ := hq.locate
    exact s.live (p := 0) op (.inl rfl)
  · obtain ⟨i,z,pos,op⟩ := locateTick (J.front hc) here mark
    exact (Place.mk _ _ _ _ _ (Nat.mod_lt _ (by decide)) pos.listed).live
      (p := 0) op (.inl rfl)

theorem Sound.rules (ok : J.Sound) : J.plan.Rules H.X := by
  apply J.rules ok.finite
  intro x h
  have present : J.present x := by
    rcases h with ⟨e,⟨_,_,a⟩|⟨_,q⟩⟩
    · exact .inl ⟨_,_,_,a.2⟩
    · exact .inr (.inl ⟨_,_,q.2⟩)
  obtain ⟨z,hz,_⟩ := ok.word x present (J.log.skip x h)
  exact ⟨z,hz⟩

theorem Sound.heard (ok : J.Sound) (h : J.happened (.wait x m) q)
    (j : Nat) (hj : j < m) (p : Nat) (hp : p < x.mode.slots) :
    ∃ a, J.happened (.arrive x j p) a ∧ H.X.Before a q ∧ H.X.Obs a q ∧ H.X.Sync a q := by
  have now : J.present x := .inr (.inl ⟨_,_,h⟩)
  by_cases old : ordinary x
  · have wait : J.plan.wait x m q := ⟨old,h⟩
    obtain ⟨a,ha,before,got⟩ := ((ok.rules.good H.ok q).wait wait).reached j hj p hp
    exact ⟨a,ha.2,before,got (ha.2.strong h)⟩
  obtain rfl := nonordinary now.live old
  obtain ⟨W⟩ := ok.state now
  obtain ⟨a,ha,seat,phase,rest⟩ := Returns.heard H.ok (W.anchored ok.rules)
    h j hj ⟨p,hp⟩
  change (J.slot a).1 = _ at seat
  change (J.slot a).2 = j at phase
  have got := W.posted ha
  rw [seat,phase] at got
  exact ⟨a,got,rest⟩

theorem Sound.acquired (ok : J.Sound) (h : J.happened (.wait x m) q)
    {j : Nat} (ha : J.happened (.arrive x j p) a) (hj : j < m) :
    H.X.Before a q ∧ H.X.Obs a q ∧ H.X.Sync a q := by
  obtain ⟨s,_,op⟩ := ha.locate
  obtain ⟨b,hb,hbq⟩ := ok.heard h j hj p (s.mem.update s.lt op).2.2
  exact (hb.single ha) ▸ hbq

theorem Sound.test_defined (ok : J.Sound) (h : J.tested x m q) :
    ∀ v ∈ H.X.acc? q, v.2.defined := by
  have now : J.present x := .inr (.inr ⟨_,_,h⟩)
  obtain ⟨_,_,mark,here⟩ := h
  obtain ⟨v,ev⟩ := mark.record.test here
  have bytes : H.X.fp q = mb c x.off := by rw [Exec.fp,ev,mark.1]; rfl
  by_cases old : ordinary x
  · obtain ⟨z,word,fp⟩ := ok.word x now old
    exact ok.rules.test_defined (fun _ => trivial) H.ok word
      (by simp [plan,MbWord.mode];split <;> rfl)
      (fun l => by rw [fp,Exec.In,bytes]) ev
  obtain rfl := nonordinary now.live old
  obtain ⟨W⟩ := ok.state now
  have rd : H.X.Reads q := by simp [Exec.Reads,Exec.acc?,ev,Op.reads]
  have fp : H.X.SameFp q W.init := fun l => by rw [W.bytes,Exec.In,bytes]
  obtain ⟨N,hv,_⟩ := Exec.mb_read H.ok W.word rd fp (Exec.not_init_own ev)
  have rv : H.X.rv q = v := by simp [Exec.rv,Exec.acc?,ev]
  rw [rv] at hv
  simp [Exec.acc?,ev,hv,Op.defined,Cond.eval]

theorem Sound.arrived (ok : J.Sound) (h : J.happened (.arrive x m p) a) :
    (H.X.rv a).phase = m ∧ ∀ v ∈ H.X.acc? a, v.2.defined := by
  have now : J.present x := .inl ⟨_,_,_,h⟩
  by_cases old : ordinary x
  · have arr : J.plan.arr x m p a := ⟨old,h⟩
    have r := (ok.rules.good H.ok a).arr arr
    exact ⟨r.phase,r.defined⟩
  obtain rfl := nonordinary now.live old
  obtain ⟨W⟩ := ok.state now
  have ha := (W.members a).mpr ⟨_,_,h⟩
  have phase := Returns.phase H.ok (W.anchored ok.rules) ha
  refine ⟨phase.trans h.slot.2,(h.step.modifies (by decide)).defined ?_⟩
  rw [(Exec.rank_state H.ok W.word a ha).1]
  change (Upd.mbStep 1 0 (.mbar (MbState.after 128 _))).isSome = true
  rw [MbState.after_succ (by decide : 0 < 128)]
  rfl

theorem Sound.seen (ok : J.Sound) (h : J.happened (.arrive x m p) a)
    (live : 1 ≤ (H.X.rv a).phase) :
    ∃ w, (∃ v ∈ H.X.acc? w, v.2.query ∧ v.2.answers) ∧ H.X.SameFp w a ∧
      (H.X.rv w).phase = (H.X.rv a).phase ∧ H.X.BaseOrBefore w a ∧
      ¬∃ s l f, H.X.rf s l w ∧ ¬H.X.Reads f ∧ H.X.co s f ∧ H.X.co f a := by
  have now : J.present x := .inl ⟨_,_,_,h⟩
  by_cases old : ordinary x
  · have phase := (ok.arrived h).1
    rw [phase] at live ⊢
    cases m with
    | zero => omega
    | succ j =>
      have arr : J.plan.arr x (j+1) p a := ⟨old,h⟩
      obtain ⟨w,wait,before,ph⟩ := ok.rules.return_path H.ok arr
      obtain ⟨z,word,_⟩ := ok.word x now old
      have read := ok.rules.waiting H.ok word (q := w) ⟨_,wait⟩
      exact ⟨w,(wait.2.wait.returns H.ok).query _ rfl,fun l => by
          rw [Exec.In,Exec.In,wait.2.waitBytes,h.arrBytes],
        ph,.inr before,word.no_reset (fun _ => trivial) ok.rules H.ok ⟨_,_,arr⟩ read⟩
  obtain rfl := nonordinary now.live old
  obtain ⟨W⟩ := ok.state now
  exact Returns.seen H.ok (W.anchored ok.rules) ((W.members a).mpr ⟨_,_,h⟩) live

end Journal
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.Journal.Sound.heard
#print axioms Lachesis.GatedDelta.Protocol.Journal.Sound.seen
#print axioms Lachesis.GatedDelta.Protocol.Journal.Sound.test_defined
