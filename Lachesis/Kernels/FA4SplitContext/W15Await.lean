import Kernels.FA4SplitContext.W15Quota
import Kernels.FA4SplitContext.W15Adjust

/-! # Parity waits at the cut of a putative stall

The successful test need not be visible but the preceding test
instruction is visible on every stalled wait. It places the initial
state in the admitted part. The last-write argument then applies at
each of eight bytes using the same count of visible arrivals. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {σ : Stall c S p f a} {i j k m : Nat} {r : Record} {b : σ.E}
  {v y : Val} {empty odd : Bool}

theorem answered (G : Setup σ.H) (ht : t.1.val = 1)
    (blocked : σ.X.Blocked σ.D σ.G b) (wait : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) 1
      (.acc ⟨Tile.shared t.2.1.val (offset empty) 8,
        .read (.strong .acquire .cta) (.wait (.parity odd)) v⟩))
    (test : ownAt σ.H.runs t i 0 0 = some
      (.acc ⟨Tile.shared t.2.1.val (offset empty) 8,
        .read (.strong .relaxed .cta) (.test (.parity odd)) y⟩))
    (ok : Cond.eval (.parity odd) (.mbar (MbState.after (capacity empty).1
      (arrivals σ.H t.2.1.val empty).card)) = some true) : False := by
  have hx := (Tile.limits σ.H ht).1
  obtain ⟨w,hw⟩ := σ.before_wait wait ev (j:=0) (.inr ⟨rfl,by decide⟩) test
  obtain ⟨z,hz,_⟩ := G.ready _ hx empty w (.inr ⟨_,_,_,_,_,_,ht,rfl,hw⟩)
  have hm := mailbox G hx hz
  have fp : σ.X.fp b = Tile.shared t.2.1.val (offset empty) 8 := by
    rw [fp_own ev]
    simp only [Ev.fp,Tile.shared,List.map_map]
    rfl
  have solved : σ.X.AnswersLast σ.G b := by
    refine ⟨.mbar (MbState.after (capacity empty).1 (arrivals σ.H t.2.1.val empty).card),
      rfl,?_,?_,?_⟩
    · obtain ⟨l,hl,hz'⟩ := hz.first_byte
      obtain ⟨w,ww,hit,last⟩ := (hm.last σ.ok hz').1
      exact ⟨w,l,by rw [In,fp]; exact hl,ww,hit,last⟩
    · intro u l here wr hit last
      have hz' : σ.H.X.In z l := by rw [In,hz.fp]; rwa [In,fp] at here
      exact (hm.last σ.ok hz').2 _ wr hit last
    simp [acc?,ev,Op.withVal,Op.answers,ok]
  exact solved.not_blocked blocked

theorem full_answer (D : Domains σ.H) (G : Setup σ.H) (ht : t.1.val = 1)
    (blocked : σ.X.Blocked σ.D σ.G b) (wait : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) 1
      (.acc ⟨Tile.shared t.2.1.val 2368 8,
        .read (.strong .acquire .cta) (.wait (.parity false)) v⟩))
    (test : ownAt σ.H.runs t i 0 0 = some
      (.acc ⟨Tile.shared t.2.1.val 2368 8,
        .read (.strong .relaxed .cta) (.test (.parity false)) y⟩))
    (posted : ∃ e, Arrived σ.H t.2.1.val false e) : False := by
  obtain ⟨e,he⟩ := posted
  have enough := Finset.card_pos.mpr (show (arrivals σ.H t.2.1.val false).Nonempty from
    ⟨e,mem_arrivals.mpr he⟩)
  have size := le_antisymm (full_count σ.frame D G t.2.1.val) (show 1 ≤ _ from enough)
  apply answered (empty:=false) G ht blocked wait ev test
  rw [size]
  rfl

theorem empty_answer (G : Setup σ.H) (ht : t.1.val = 1)
    (blocked : σ.X.Blocked σ.D σ.G b) (wait : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) 1
      (.acc ⟨Tile.shared t.2.1.val 2376 8,
        .read (.strong .acquire .cta) (.wait (.parity odd)) v⟩))
    (test : ownAt σ.H.runs t i 0 0 = some
      (.acc ⟨Tile.shared t.2.1.val 2376 8,
        .read (.strong .relaxed .cta) (.test (.parity odd)) y⟩))
    (count : if odd then (arrivals σ.H t.2.1.val true).card < 512
      else (arrivals σ.H t.2.1.val true).card = 512) : False := by
  apply answered (empty:=true) G ht blocked wait ev test
  cases odd
  · change (arrivals σ.H t.2.1.val true).card = 512 at count
    rw [count]
    rfl
  change (arrivals σ.H t.2.1.val true).card < 512 at count
  simp [Cond.eval,MbState.after,capacity,Nat.div_eq_of_lt count]

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.full_answer
#print axioms Lachesis.FA4SplitContext.W15.empty_answer
