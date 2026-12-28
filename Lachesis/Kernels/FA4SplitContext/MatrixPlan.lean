import Kernels.FA4SplitContext.MatrixOffers
import Kernels.FA4SplitContext.MatrixPacket
import Kernels.FA4SplitContext.MatrixControl

/-! # Every W12 meeting, including those following a packet load -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

def agendaEnd (u : List OfferAt) := 6 + u.length + closeOffers.length

def inactiveOffers (c : FA4SplitContext.Call) := acquireOffers ++ scanOffers c
def activeOffers (c : FA4SplitContext.Call) (x b : Nat) :=
  inactiveOffers c ++ choiceOffers c b ++ (firstOffers 0 ++ roundOffers 0 (iterations c x b))

private theorem ending {accept : List (Entry Location) → Prop} (H : History c S p f a) :
    Script H t (agenda (u ++ closeOffers) accept) (agendaEnd u) (6+u.length)
      (close (S.prog.env t) t.2.1.val) := by
  refine Tracks.close _ _ ?_
  intro i o get
  have eq : 6 + u.length + i - 6 = u.length+i := by omega
  simp only [agenda,if_neg (show ¬ 6 + u.length + i < 6 by omega),eq,
    List.getElem?_append_right (show u.length ≤ u.length+i by omega),Nat.add_sub_cancel_left,get]
  exact ⟨rfl,rfl⟩

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (ht : t.1.val = 1) (zero : H.Forced t (read 1364 (shared t.2.1.val 312 4) 0))

include F D ht zero

theorem idle_plan :
    Script H t (agenda (inactiveOffers c ++ closeOffers) (fun _ => True))
      (agendaEnd (inactiveOffers c)) 0 (resting c p t) := by
  have init := ((Tracks.acquire ht zero).append (Tracks.scan F D ht)).startup
    (v:=closeOffers) (accept:=fun _ => True) ht
  have plan := init.append (Script.load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩)))
    (pc:=1517) (ending (t:=t) H))
  simpa only [inactiveOffers,resting,opening,boot,List.cons_append,List.append_assoc] using plan

include G R

set_option maxHeartbeats 900000 in
theorem live_plan (hb : b < c.batch) (hi : t.2.1.val < c.tickets (b+1)) :
    Script H t (agenda (activeOffers c t.2.1.val b ++ closeOffers) (Received t.2.1.val))
      (agendaEnd (activeOffers c t.2.1.val b)) 0 (working c p f t b) := by
  have slots := (Tracks.acquire ht zero).append (Tracks.scan F D ht)
  have reads := (Tracks.choices (b:=b) ht H).append (Tracks.offsets F R ht hb)
  let chosen := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)
  have body := Tracks.visit (H:=H) (t:=t) (winner:=chosen) (x:=t.2.1.val)
    (i:=0) (k:=0) (n:=iterations c t.2.1.val b)
  have init := ((slots.append reads).append body).startup
    (v:=closeOffers) (accept:=Received t.2.1.val) ht
  rw [List.append_nil] at init
  have after : Script H t (agenda (activeOffers c t.2.1.val b ++ closeOffers) (Received t.2.1.val))
      (agendaEnd (activeOffers c t.2.1.val b)) (6+(activeOffers c t.2.1.val b).length)
      (pickup t.2.1.val c.batch 0 ++ close (S.prog.env t) t.2.1.val) :=
    .observe (.step (packet F D G ht (hi.trans_le (c.tickets_mono hb)) rfl) (.arrive (ending H)))
  simpa only [working,activeOffers,inactiveOffers,opening,boot,chosen,List.append_assoc,
    List.cons_append] using init.append after

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.idle_plan
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.live_plan
