import Kernels.FA4Backward.Main.ForwardPeer
import Kernels.FA4Backward.Main.ForwardClose

/-! # From the four role programs to the last exit

What remains local to the roles is the interior between the two
visits to barrier 5, both issuer legs, and the load
and relay lists. The peer optional waits, final peer handshake and
both visits to barrier 5 are handled here for arbitrary overlaps. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j pc x : Nat} {a : Act}

structure Interior (σ : Stall S) (D : Setup S) : Prop where
  consumer : ∀ ⦃t⦄, Active D t → warp t < 12 → ∀ i, atGate D t < i →
    i < atClose D t → ¬Pending σ D t i
  products : ∀ ⦃t⦄, Active D t → warp t = 12 → ∀ i, atTake D t + 3 ≤ i →
    i < atStop D t → ¬Pending σ D t i
  load : ∀ ⦃t⦄, Active D t → warp t = 13 → ∀ i, atTake D t ≤ i →
    i < atTake D t + (Load.program D t).length → ¬Pending σ D t i
  relay : ∀ ⦃t⦄, Active D t → warp t = 14 → ∀ i, atTake D t ≤ i →
    i < atTake D t + (Relay.program D t).length → ¬Pending σ D t i

theorem seat (hw : warp t ≤ 12) : Seat t 5 :=
  ⟨by decide, Nat.zero_le _, show tid t < 416 by unfold warp at hw; omega⟩

theorem inactive_step {a : Act}
    (ha : (actions D t)[i]? = some a)
    (quiet : ∀ ⦃m r⦄, shape t a m r → ∀ y ∈ r.own.flatten, ∀ z, y = .acc z → z.2.blocks = false) :
    ¬ Pending σ D t i := by
  rintro ⟨x,hx,b,wait,_,j,k,d,y,r,ev,_,atY,sh⟩
  cases Option.some.inj (hx.symm.trans ha)
  have block := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at block
  case acc z =>
    rw [quiet sh _ (Script.member atY) z rfl] at block
    cases block

theorem not_exit (ha : (actions D t)[i]? = some (fixed exitRecord)) : ¬Pending σ D t i := by
  apply inactive_step ha
  rintro m r ⟨rfl,_⟩ y hy z rfl
  simp [exitRecord] at hy

theorem issuer_start (h : Active D t) (hw : warp t = 12) (before : σ.Earlier 1) :
    ∀ i < atTake D t + 3, ¬Pending σ D t i := by
  intro i lt
  by_cases early : i < atGate D t
  · exact gate_prior h before i early
  by_cases same : i = atGate D t
  · rw [same]; exact gate_done h before (seat hw.le)
  have atI : (actions D t)[i]? = some .handle := by
    rw [atGate,ite_eq_left hw] at early same
    unfold atTake at *
    rw [issuer_path D hw,List.getElem?_append_right (by omega),
      show i-(prologue D t).length = 3 by omega]
    rfl
  apply inactive_step atI
  rintro _ _ ⟨_,rfl⟩ y hy z rfl
  simp [handleRead] at hy
  subst z
  rfl

theorem Interior.stop (p : Interior σ D) (before : σ.Earlier 1) :
    Prior σ D false := by
  intro t h hw i lt
  change i < atStop D t at lt
  by_cases early : i < atTake D t + 3
  · exact issuer_start h hw before i early
  exact p.products h hw _ (by omega) lt

theorem Interior.close_prior (p : Interior σ D) (before : σ.Earlier 1) :
    ∀ u, Active D u → Seat u 5 → ∀ j < atClose D u, ¬Pending σ D u j := by
  intro u h st j lt
  by_cases hw : warp u = 12
  · rw [atClose,ite_eq_left hw] at lt
    rcases (Nat.le_of_lt_succ lt).lt_or_eq with low|rfl
    · exact p.stop before u h hw j low
    exact end_progress h before hw (p.stop before)
  have bound : tid u < 416 := st.high
  rcases lt_trichotomy j (atGate D u) with low|rfl|high
  · exact gate_prior h before j low
  · exact gate_done h before st
  exact p.consumer h (by unfold warp at *; omega) _ high lt

theorem close_before (p : Interior σ D) (before : σ.Earlier 1)
    (h : Active D t) (hw : warp t = 12) : ∀ i ≤ atStop D t+1, ¬Pending σ D t i := by
  have st := seat hw.le
  intro i le
  rw [show atStop D t + 1 = atClose D t by rw [atClose,ite_eq_left hw]] at le
  rcases le.lt_or_eq with lt|rfl
  · exact p.close_prior before t h st i lt
  exact close_done h before st (p.close_prior before)


theorem fence_clear (D : Setup S) (hw : warp t = 12) {k : Nat}
    (fk : k = 2 ∨ k = 3 ∨ k = 7) : ¬Pending σ D t (atStop D t + k) := by
  have act : ∃ f, (actions D t)[atStop D t+k]? = some (fixed ⟨[[.fence f]],[]⟩) := by
    rcases fk with rfl|rfl|rfl
    · exact ⟨.tcAfter,close_at D hw 2⟩
    · exact ⟨.tcBefore,close_at D hw 3⟩
    exact ⟨.tcAfter,close_at D hw 7⟩
  obtain ⟨_,ha⟩ := act
  apply inactive_step ha
  rintro _ _ ⟨rfl,_⟩ y hy z rfl
  simp at hy

theorem broadcast (ha : (actions D t)[i]? = some (.broadcast pc x))
    (pending : Pending σ D t i) : σ.WarpWait t (slot D t i) := by
  obtain ⟨y,hy,b,wait,bad,j,k,d,z,r,ev,hr,atZ,sh⟩ := pending
  cases Option.some.inj (hy.symm.trans ha)
  obtain ⟨_,rfl⟩ := sh
  exact Stall.shuffle_wait wait bad ev hr atZ

private theorem slot_twelve (h : Active D t) (hw : warp t = 12) :
    slot D t (atStop D t + 4) + 2 = ((actions D t).filterMap point).length := by
  have eq := close_slot h (seat hw.le)
  rw [atClose,ite_eq_left hw,ite_eq_left hw] at eq
  have atC : (actions D t)[atStop D t+1]? = some (.barrier t 1596 5 416 true) := close_at D hw 1
  have post : (actions D t)[atStop D t+2]? = some Issuer.after := close_at D hw 2
  have pre : (actions D t)[atStop D t+3]? = some (fixed ⟨[[.fence .tcBefore]],[]⟩) :=
    close_at D hw 3
  rw [show atStop D t+4 = atStop D t+3+1 from rfl,slot_step pre,
    show atStop D t+3 = atStop D t+2+1 from rfl,slot_step post,
    show atStop D t+2 = atStop D t+1+1 from rfl,slot_step atC]
  exact eq

theorem before_broadcast (p : Interior σ D) (before : σ.Earlier 1)
    (h : Active D t) (hw : warp t = 12) (i : Nat) (lt : i < atStop D t + 4) :
    ¬Pending σ D t i := by
  by_cases le : i ≤ atStop D t + 1
  · exact close_before p before h hw i le
  rcases (show i = atStop D t + 2 ∨ i = atStop D t + 3 by omega) with rfl | rfl
  all_goals exact fence_clear D hw (by decide)

theorem before_signal (p : Interior σ D) (before : σ.Earlier 1)
    (h : Active D t) (hw : warp t = 12) : ¬Pending σ D t (atStop D t + 4) := by
  have atB : (actions D t)[atStop D t+4]? = some (.broadcast 1600 (block t%2)) :=
    close_at D hw 4
  intro pending
  refine warp_ready h before atB rfl ?_ (broadcast atB pending)
  intro u hu same j a ha hp slots
  have wu := same.2.2.symm.trans hw
  have eq := slot_twelve h hw
  have all : (actions D t).filterMap point = (actions D u).filterMap point :=
    Main.agree D same
  rw [all] at eq

  have atU : (actions D u)[atStop D u+4]? = some (.broadcast 1600 (block u%2)) :=
    close_at D wu 4
  have eu := Nat.add_right_cancel (eq.trans (slot_twelve hu wu).symm)
  obtain rfl := slot_unique ha hp atU rfl (slots.trans eu)
  intro k lt
  exact before_broadcast p before hu wu k (by omega)

theorem signals (p : Interior σ D) (before : σ.Earlier 1)
    (t : S.Thread) (h : Active D t) (hw : warp t = 12) :
    ∀ i ≤ atStop D t + 5, ¬Pending σ D t i := by
  intro i le
  by_cases lt : i ≤ atStop D t + 3
  · exact before_broadcast p before h hw i (by omega)
  rcases (show i = atStop D t + 4 ∨ i = atStop D t + 5 by omega) with rfl|rfl
  · exact before_signal p before h hw
  have ha : (actions D t)[atStop D t+5]? = some
      (.signal (sharedBytes (Issuer.other t) 296 8) .cluster .release 0) :=
    close_at D hw 5
  apply inactive_step ha
  rintro m r ⟨⟨_,rfl⟩,_⟩ y hy z rfl
  simp [signalRecord] at hy
  subst z
  rfl

theorem before_free (p : Interior σ D) (before : σ.Earlier 1)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (emb : ∀ u, Active D u →
      (schedule (actions D) (finish D) u).Embedding σ.H u (actions D u) (pos u)) :
    Prior σ D true := by
  intro t h hw j lt
  change j < atStop D t + 8 at lt
  by_cases early : j ≤ atStop D t + 5
  · exact signals p before t h hw j early
  rcases (show j = atStop D t + 6 ∨ j = atStop D t + 7 by omega) with rfl|rfl
  · exact handshake h before hw prot emb (signals p before)
  exact fence_clear D hw (by decide)

theorem issuer_length (D : Setup S) (hw : warp t = 12) :
    (actions D t).length = atStop D t + 10 := by
  rw [issuer_path D hw,Issuer.program]
  simp only [List.length_append,List.length_cons,List.length_nil,atStop,atTake,
    show (Issuer.start t).length = 3 by rfl,show (Issuer.close t).length = 9 by rfl]
  omega

open private consumer from Kernels.FA4Backward.Main.ForwardClose in
theorem all_exit (h : Active D t) :
    ∃ f, actions D t = f ++ [fixed exitRecord] := by
  by_cases low : warp t < 12
  · obtain ⟨_,_,_,eq,_⟩ := consumer h low
    rw [eq]
    exact ⟨_,(List.append_assoc _ [_] _).symm⟩
  by_cases hw : warp t = 12
  · rw [issuer_path D hw,Issuer.program]
    refine ⟨prologue D t ++ (firstAction t :: (Issuer.start t ++ Issuer.leg D t ++ Issuer.close t)),?_⟩
    simp only [List.append_assoc,List.cons_append]
  rw [actions,role,ite_eq_right (show ¬warp t < 4 by omega),ite_eq_right low,ite_eq_right hw]
  split
  · exact ⟨prologue D t ++ (firstAction t :: Load.program D t),
      by rw [List.append_assoc,List.cons_append]⟩
  split
  · exact ⟨prologue D t ++ (firstAction t :: Relay.program D t),
      by rw [List.append_assoc,List.cons_append]⟩
  exact ⟨prologue D t ++ [firstAction t],by rw [List.append_assoc]; rfl⟩

theorem no_last (h : Active D t) (p : Pending σ D t i) : i+1 < (actions D t).length := by
  obtain ⟨a,ha,_⟩ := id p
  have lt := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨f,eq⟩ := all_exit h
  rw [eq,List.length_append,List.length_singleton] at lt ⊢
  by_contra! bad
  have atI : (actions D t)[i]? = some (fixed exitRecord) := by
    rw [eq,List.getElem?_append_right (by omega),show i-f.length = 0 by omega]
    rfl
  exact not_exit atI p

theorem Interior.no_pending (p : Interior σ D) (before : σ.Earlier 1)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (emb : ∀ u, Active D u →
      (schedule (actions D) (finish D) u).Embedding σ.H u (actions D u) (pos u))
    (h : Active D t) (i : Nat) : ¬ Pending σ D t i := by
  intro pending
  have lt := no_last h pending
  by_cases hw : warp t = 12
  · rw [issuer_length D hw] at lt
    have ready := before_free p before prot emb
    rcases lt_or_eq_of_le (show i ≤ ending true D t by
      change i ≤ atStop D t + 8; omega) with early|rfl
    · exact ready t h hw i early pending
    exact end_progress h before hw ready pending

  by_cases low : warp t < 12
  · have st := seat (t:=t) low.le
    rcases lt_or_eq_of_le (show i ≤ atClose D t by rw [atClose,ite_eq_right hw]; omega)
      with early|rfl
    · exact p.close_prior before t h st i early pending
    exact close_done h before st (p.close_prior before) pending
  have prior : atTake D t ≤ i := le_of_not_gt (fun e => prior_common h before i e pending)
  rw [actions,role,ite_eq_right (show ¬warp t < 4 by omega),ite_eq_right low,
    ite_eq_right hw] at lt
  split at lt
  · next wa =>
    rw [List.length_append,List.length_cons,List.length_append,List.length_singleton] at lt
    exact p.load h wa _ prior (by unfold atTake; omega) pending
  split at lt
  · next wa =>
    rw [List.length_append,List.length_cons,List.length_append,List.length_singleton] at lt
    exact p.relay h wa _ prior (by unfold atTake; omega) pending
  rw [List.length_append,List.length_cons,List.length_singleton] at lt
  unfold atTake at prior
  omega

theorem progress (p : Interior σ D) (before : σ.Earlier 1)
    (prot : (plan D σ.H pos).Protocol Word.mode σ.H.X)
    (emb : ∀ u, Active D u →
      (schedule (actions D) (finish D) u).Embedding σ.H u (actions D u) (pos u))
    (h : Active D t) : σ.Done t ∧ σ.Finished t := by
  have done : σ.Done t := by
    by_contra miss
    obtain ⟨j,stopped,_⟩ := unfinished h before (emb t h) miss
    exact p.no_pending before prot emb h j stopped
  obtain ⟨_,sim⟩ := (paths D).run h
  obtain ⟨f,eq⟩ := all_exit h

  have one (a : Act) : (schedule (actions D) (finish D) t).meetings a ≤ 1 := by
    change (point a).toList.length ≤ 1
    cases point a <;> simp
  have exit : fixed exitRecord ∈ actions D t := by rw [eq]; simp
  exact ⟨done,(Stall.completed D (uniform D σ.sound) h.launch sim done one
    ⟨_,exit,fun _ _ sh => sh.1.1⟩).1⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.progress
