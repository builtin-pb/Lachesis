import Kernels.FA4Backward.Main.NamedLabels

/-! # Synchronization at the counted barriers

All updates release and all waiters acquire at CTA scope. The labels
give both the common block and the exact source thread, including
the standalone arrivals at the end of the producer roles. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c i j k m n p : Nat}
  {a q e r : H.E} {P : Ring.Plan Word H.E}

/-- Control and memory edges obtained for these actual events. -/
theorem Arr.to_wait (ha : Arr D H pos (.bar c b) i p a) (hq : Wait D H pos (.bar c b) j q)
    (lt : i < j) (proto : P.Protocol Word.mode H.X) (pay : P.arr (.bar c b) i p a)
    (ask : P.wait (.bar c b) j q) :
    H.X.Before a q ∧ H.X.Obs a q ∧ H.X.Sync a q ∧ H.X.BasePath a q := by
  obtain ⟨z,hz,prior,heard⟩ := ((proto.good H.ok q).wait ask).reached i lt p (proto.bounds pay)
  have eq := proto.unique hz pay
  subst z
  obtain ⟨t,_,_,_,ht,ct,_,_,_,_,ev⟩ := ha
  obtain ⟨u,_,_,_,hu,cu,_,_,_,_,ew⟩ := hq
  obtain ⟨_,_,_,_,_,ctas,_⟩ := H.graph
  have same : H.X.ctaOf a = H.X.ctaOf q := by
    rw [ctaOf_own ev,ctaOf_own ew,ctas]
    exact Prod.ext (ht.launch.trans hu.launch.symm) (ct.trans cu.symm)
  have ms := MorallyStrong.of_cta ev ew same rfl rfl
  have via := (heard ms).2 (by simp [rel,acc?,ev,arrive,Op.rel])
    (by simp [acq,acc?,ew,waitFor,Op.acq])
  exact ⟨prior,(heard ms).1,via,via.base (not_restrictedFence_acc ev) (not_restrictedFence_acc ew)⟩

private theorem source (st : Seat t b) (ht : Active D t) (ct : block t = c)
    (ha : Arr D H pos (.bar c b) i (tid t - lo b) a) :
    ∃ j w v, Visit D H pos t b j w ∧ phase D t b j = i ∧
      H.X.ev a = .own t (t,pos t j) 2 (arrive c b v) := by
  obtain ⟨u,j,w,v,hu,cu,su,hs,hj,ph,he⟩ := ha
  obtain rfl : t = u := Setup.thread_ext (ht.launch.trans hu.launch.symm) (ct.trans cu.symm)
    (by have := st.low; have := su.low; omega)
  exact ⟨_,_,_,hj,ph,he⟩

/-- A returned wait forces a particular thread's earlier arrival.
No separate assumption about the producer being present is needed. -/
theorem Wait.heard (hq : Wait D H pos (.bar c b) j q)
    (lt : i < j) (proto : P.Protocol Word.mode H.X)
    (arr : P.arr (.bar c b) = Arr D H pos (.bar c b))
    (ask : P.wait (.bar c b) j q) (ht : Active D t) (ct : block t = c) (st : Seat t b) :
    ∃ n w v a, Visit D H pos t b n w ∧ phase D t b n = i ∧
      H.X.ev a = .own t (t,pos t n) 2 (arrive c b v) ∧
      H.X.Before a q ∧ H.X.Obs a q ∧ H.X.Sync a q ∧ H.X.BasePath a q := by
  have hp : tid t - lo b < size b := by have := st.low; have := st.high; omega
  obtain ⟨a,ha,_⟩ := ((proto.good H.ok q).wait ask).reached i lt (tid t - lo b) hp
  have ar := ha
  rw [arr] at ar
  obtain ⟨n,w,v,vis,ph,he⟩ := source st ht ct ar
  exact ⟨n,w,v,a,vis,ph,he,ar.to_wait hq lt proto ha ask⟩

/-- If the candidate sender's script ordinal is known, it is the
ordinal of the actual source. -/
theorem Tag.same {w w' : Bool} (tag : Tag D t b n w) (vis : Visit D H pos t b i w')
    (eq : phase D t b n = phase D t b i) : n = i := by
  rcases lt_trichotomy n i with h|e|h
  · have after : ∀ j, n < j → phase D t b n < phase D t b j := by
      intro j lt
      induction j with
      | zero => omega
      | succ j ih =>
        rw [phase]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|less
        · rw [ite_eq_left (show ∃ w, Tag D t b n w from ⟨_,tag⟩)]; omega
        exact lt_of_lt_of_le (ih less) (Nat.le_add_right ..)
    exact ((after i h).ne eq).elim
  · exact e
  exact ((vis.lt h).ne eq.symm).elim

theorem Wait.from_tag {w : Bool} (hq : Wait D H pos (.bar c b) j q)
    (tag : Tag D t b i w) (lt : phase D t b i < j)
    (proto : P.Protocol Word.mode H.X) (arr : P.arr (.bar c b) = Arr D H pos (.bar c b))
    (ask : P.wait (.bar c b) j q) (ht : Active D t) (ct : block t = c) (st : Seat t b) :
    ∃ a v, H.X.ev a = .own t (t,pos t i) 2 (arrive c b v) ∧ H.X.BasePath a q := by
  obtain ⟨n,w',v,a,vis,ph,he,_,_,_,via⟩ := hq.heard lt proto arr ask ht ct st
  rw [tag.same vis ph.symm]
  exact ⟨a,v,he,via⟩

/-- Every earlier ordinary instruction of the required source thread
has happened and is ordered by the waiting one. This applies to a
shared spill, a proxy fence or a TC-before fence. -/
theorem Wait.published {w : Bool} (hq : Wait D H pos (.bar c b) j q)
    (tag : Tag D t b i w) (lt : phase D t b i < j)
    (proto : P.Protocol Word.mode H.X) (arr : P.arr (.bar c b) = Arr D H pos (.bar c b))
    (ask : P.wait (.bar c b) j q) (ht : Active D t) (ct : block t = c) (st : Seat t b)
    (earlier : m < pos t i) :
    H.Covered t m ∧ ∀ e k y, H.X.ev e = .own t (t,m) k y →
      H.X.tcgen05 e = false → H.X.BasePath e q := by
  obtain ⟨a,v,ev,via⟩ := hq.from_tag tag lt proto arr ask ht ct st
  have present : H.Present t (pos t i) := ⟨a,_,_,ev⟩
  refine ⟨present.before earlier,?_⟩
  intro e k y he ordinary
  have po := CausalPo.ordinary (H.po he ev (.inl earlier)) ordinary (by simp [tcgen05,ev,arrive])
  exact po.base.trans via

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Wait.published
