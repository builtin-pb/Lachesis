import Kernels.FA4Backward.Main.NamedWord
import Kernels.FA4Backward.Ring.Last

/-! # A full named phase answers its blocked wait

The waiting thread has performed its own arrival in the admitted
restriction. The condition of its absent stage is therefore about
that same update's read value. Unlike a parity wait, further progress
by other warps cannot invalidate the answer. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c i j k m p : Nat}
  {P : Ring.Plan Word H.E}

theorem Seat.peer (st : Seat t b) (ht : Active D t) (h : p < size b) :
    ∃ u : S.Thread, Active D u ∧ block u = block t ∧ Seat u b ∧ tid u - lo b = p := by
  have cap : lo b + size b ≤ 512 := by
    simp only [lo,size,Word.namedMode,Ring.Mode.slots]
    split_ifs <;> omega
  have small : lo b + p < (job t).ℓ.nthreads := by rw [ht.threads]; omega
  let u : S.Thread := ⟨t.1,t.2.1,⟨_,small⟩⟩
  have eq : tid u = lo b + p := rfl
  exact ⟨u,⟨ht.launch⟩,rfl,⟨st.which,by omega,by omega⟩,by omega⟩

theorem full_phase (st : Seat t b) (ht : Active D t)
    (arr : P.arr (.bar (block t) b) = Arr D H pos (.bar (block t) b))
    (done : ∀ u, Active D u → block u = block t → Seat u b →
      ∃ a, Arr D H pos (.bar (block t) b) m (tid u - lo b) a) :
    P.Full Word.mode (.bar (block t) b) m := by
  intro p hp
  obtain ⟨u,hu,hc,seat,eq⟩ := st.peer ht hp
  rw [arr,← eq]
  exact done u hu hc seat

variable {σ : Stall S} {T : Ring.Plan Word σ.H.E} {v y : Val} {q : σ.E} {a : σ.H.E}

theorem answer (proto : T.Protocol Word.mode σ.H.X) (dom : ∀ e, T.dom e)
    (pay : T.arr (.bar c b) m p a)
    (ha : σ.H.X.ev a = .own t (t,i) 2 (arrive c b v))
    (hq : σ.X.ev q = .own t (t,i) 3 (waitFor c b v y))
    (done : T.Full Word.mode (.bar c b) m) : ¬σ.X.Blocked σ.D σ.G q := by
  obtain ⟨z,hw⟩ := proto.word (.bar c b) ⟨a,.inl ⟨m,p,pay⟩⟩
  have named : (T.mode (.bar c b)).named = true := by
    rw [← proto.named (.bar c b) m]; rfl
  have rv : σ.H.X.rv a = v := by simp [Exec.rv,acc?,ha,arrive,Op.mapR,Op.rv?]
  have same (l : Place) : σ.X.In q l ↔ σ.H.X.In z l := by
    rw [← hw.arr a ⟨m,p,pay⟩ l,In,In,fp_own ha,fp_own hq]
    rfl
  have ask : Ring.Acquire σ.X q (.past (σ.H.X.rv a).phase) := by
    rw [rv]
    exact ⟨_,_,_,_,_,_,hq⟩
  have met : σ.X.AnswersLast σ.G q :=
    Ring.Plan.Protocol.bar_answer (X:=σ.X) (D:=σ.D) (Y:=σ.G) dom proto σ.ok hw
      named same pay ask done
  exact met.not_blocked

/-- The named fragment also works in isolation. In particular,
a blocked CTA wait can be resolved before any assumption about the
mbarrier protocol is available. -/
theorem alone (emb : ∀ ⦃t⦄, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ok : H.Sound) :
    ∃ P : Ring.Plan Word H.E, P.Protocol Word.mode H.X ∧ (∀ e, P.dom e) ∧
      P.arr = Arr D H pos ∧ P.wait = Wait D H pos := by
  let P : Ring.Plan Word H.E :=
    ⟨fun _ => True,fun w => Word.mode w 0,Arr D H pos,Wait D H pos⟩
  refine ⟨P,?_,fun _ => trivial,rfl,rfl⟩
  refine ⟨H.graph.finite_noninitial,fun _ _ => trivial,fun _ => trivial,fun _ => trivial,
    Word.valid,Word.empty,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w active
    obtain ⟨c,b,rfl⟩ : ∃ c b, w = .bar c b := by
      obtain ⟨_,⟨m,p,h⟩|⟨m,h⟩⟩ := active
      · exact Arr.words h
      exact Wait.words h
    exact word (P:=P) emb rfl rfl rfl active
  · intro _ _ _ _ h; exact Arr.bounds h
  · intro _ _ _ _ _ h h'; exact Arr.unique h h'
  · intro _ _ _ _ _ _ h h'; exact Arr.seat h h' emb
  · intro _ _ _ _ h; exact Arr.update h
  · intro w m q h
    change Wait D H pos w m q at h
    obtain ⟨c,b,rfl⟩ := h.words
    exact h.test (P:=P) rfl rfl
  · intro w m p a h _
    exact Arr.reuse h emb ok
  intro w j q h notNamed
  change Wait D H pos w (j+2) q at h
  obtain ⟨c,b,rfl⟩ := h.words
  cases notNamed

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.answer
#print axioms Lachesis.Backward.Main.Named.alone
