import Kernels.FA4Backward.Main.PulseRelay
import Kernels.FA4Backward.Main.PulseTickets

/-! # Final dV, dK, dQ and the close handshake in warp twelve -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle Load.Feed

theorem tail (h : Active D t) (hw : issuing t) (hi : i+1 = work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (a1446 D t i) := by
  have last : work D t-1 = i := by omega
  have lo : i < work D t := by omega
  have mid : ¬i < work D t-1 := by omega
  unfold a1446
  refine Tagged.append ?_ (Tagged.cons (.inr ((drained152 hw hi).label
    (i:=(i+2)%2) (by decide) ?_ (produce_parity (i+1)))) (Tagged.clear (Off.one .fence)))
  refine Tagged.append ?_ (label_report (p:=336) hw (by decide) (i:=i)
    (fun el _ hr => ticket336 h hw el lo hr) (fun el => ?_))
  refine Tagged.append ?_ (label_report (p:=144) hw (by decide) (i:=i)
    (fun el _ hr => ticket144 h hw el lo hr) (fun el => ?_))
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one ((seen152 hw lo).label (by decide) ?_ (produce_parity i)))
  refine Tagged.append ?_ (Tagged.one ((seen352 hw hi.le (by omega)).label
    (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (Tagged.one ((seen96 hw hi.le (by omega)).label
    (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (label_report (p:=120) hw (by decide) (i:=0)
    (fun el _ hr => ticket120 h hw el hr) (fun el => ?_))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=312) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one ((seen88 hw hi.le).label (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=304) (by decide))))
  refine label_report (p:=112) hw (by decide) (i:=0)
    (fun el _ hr => ticket112 h hw el hr) (fun el => ?_)
  all_goals
    simp [at88,at96,at352,at152,wait88,wait96,wait152,Feed.usingTile,tail96,sendAt,
      send,book,page,a1446,reduceCtorEq,mid,last,Nat.add_sub_cancel,← hi,
      List.mem_cons,List.not_mem_nil,or_false,lt_self_iff_false,↓reduceIte,List.length_append,
      List.length_cons,List.length_nil]
    try simp only [reportWidth (D:=D) (t:=t) (by assumption)]
    all_goals omega

theorem peer_ticket (h : Active D t) (hw : warp t = 12) :
    Ticket D t 296 (Issuer.other t) 0 (lane t) := by
  refine ⟨⟨⟨h,by decide,show lane t < 32 by unfold lane; omega,
    fun e => False.elim (by revert e; decide),?_,hw,rfl⟩,
    h.tiles.1,fun _ => rfl,fun e => False.elim (e (by decide))⟩,trivial⟩
  change block t = peer (Issuer.other t)
  unfold peer base Issuer.other Issuer.rank
  omega

theorem close (h : Active D t) (hw : warp t = 12) :
    Labeled D t ((lead D t).length +
      (Issuer.start t ++ Issuer.leg D t).length) (Issuer.close t) := by
  unfold Issuer.close
  refine Tagged.cons (.inl .relinquish) (Tagged.cons (.inl .bar)
    (Tagged.cons (.inl .fence) (Tagged.cons (.inl .fence) (Tagged.cons (.inl .broadcast)
      (Tagged.cons (.inr ?_) (Tagged.cons (.inr (.once (p:=296) (by decide)))
        (Tagged.clear (Off.cons .fence (Off.one .dealloc)))))))))
  have bound : lane t < 32 := by unfold lane; omega
  have he : (lead D t).length +
      (Issuer.start t ++ Issuer.leg D t).length + 1 + 1 + 1 + 1 + 1 =
      sendAt D t 296 0 (lane t) := by
    simp only [sendAt,send,↓reduceIte,List.length_append,Nat.zero_add]
    omega
  rw [he]
  exact .post (peer_ticket h hw) rfl (credit bound) (.inr rfl)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.tail
#print axioms Lachesis.Backward.Main.Pulse.close
