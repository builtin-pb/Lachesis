import Kernels.FA4SplitContext.W15RegOnce
import Kernels.FA4SplitContext.W15Heap

/-! # Warp 15's contribution to the group at PC 180 -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Flow Prepare
open Dispatch (Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {i k x g : Nat} {y : Ev Location}
  {step : Entry Location}

theorem Effect.adjusts (h : Effect c p t step y)
    (ev : H.X.ev w = .own t (t,i) k y)
    (hit : H.X.In w (some 1,.wg x g)) :
    t.2.1.val=x ∧ t.2.2.val/128=g ∧ RegisterEvent H t 180 w := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.wg x g) := inferInstance
  cases h with
  | quiet fp _ => simp [In,fp_own ev,fp] at hit
  | arg =>
    rw [In,fp_own ev,lone.mem] at hit
    simp [Ev.fp,Tile.field,Dispatch.paramBytes] at hit
  | input _ fit =>
    rw [In,word_fp fit ev] at hit
    simp at hit
  | warp _ fp | bar fp =>
    rw [In,fp_own ev,fp,lone.mem] at hit
    simp [History.meet,History.bar] at hit
  | arrive | receive | store | wait =>
    try unfold publishAt at ev
    rw [In,shared_fp ev] at hit
    obtain ⟨_,_,bad⟩ := shared_byte hit
    cases bad
  | inc =>
    unfold update at ev
    rw [In,word_fp (x:=.counter) (b:=0) le_rfl ev] at hit
    simp at hit
  | adj =>
    rw [In,fp_own ev,lone.mem] at hit
    simp [Ev.fp] at hit
    exact ⟨hit.1.symm,hit.2.symm,_,_,_,ev⟩


theorem register_lane (F : Frame H) (D : Domains H) (G : Setup H)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t) :
    RegisterLane H t 180 := by
  constructor
  · intro u _ _ who _ hit
    obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who
    exact effect.adjusts ev hit
  · obtain ⟨_,iss⟩ := H.issued.1 t
    rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
      obtain ⟨j,hj,answer⟩ := ticket F D G live
      obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) iss
      have ok : Exact P := finished F D G ht warp P hb lo hi hj answer
      exact fun _ _ => ok.paid_once pres (fun _ => Effects.live H ht) (order ..)
    obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp idle) iss
    have ok : Exact P := resting F D ht warp P idle
    exact fun _ _ => ok.paid_once pres (fun _ => Effects.idle H ht) (idle_order ..)
  intro done
  obtain ⟨_,run,ex⟩ := done.run (done.not_cancels H.no_cancel) t
  have first : adjustment t ∈ Tile.opening c t := by
    simp [adjustment,Tile.opening,Tile.prologue]

  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨j,hj,answer⟩ := ticket F D G live
    obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) run.issues
    have ok : Exact P := finished F D G ht warp P hb lo hi hj answer
    exact ok.paid pres ex (List.mem_append_left _ first)
  obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp idle) run.issues
  have ok : Exact P := resting F D ht warp P idle
  exact ok.paid pres ex (List.mem_append_left _ first)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.register_lane
