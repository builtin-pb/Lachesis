import Kernels.FA4Backward.Main.PulseTickets

/-! # Internal messages of one steady product interval -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle Load.Feed

private theorem score (h : Active D t) (hw : issuing t) (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (a1114 D t i) := by
  have mid : i < work D t-1 := by omega
  have lo : i < work D t := by omega
  unfold a1114
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=312) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one ((seen88 hw hi.le).label
    (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=304) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=8) (by decide)))
  refine Tagged.append ?_ (label_report (p:=64) hw (by decide) (i:=i+1)
    (fun el _ hr => ticket64 h hw el hi hr) ?_)
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one ((seen152 hw lo).label
    (by decide) ?_ (produce_parity i)))
  exact Tagged.clear (Off.one (Off.waitAt (p:=0) (by decide)))
  all_goals
    try intro el
  all_goals
    simp [at88,wait88,at152,wait152,Feed.usingTile,mid,sendAt,send,book,page,
      List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false,↓reduceIte,
      Nat.add_one_ne_zero,List.length_append,List.length_cons,List.length_nil]
    <;> omega

private theorem derivative (h : Active D t) (hw : issuing t) (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1) + (a1114 D t i).length) (a1208 D t i) := by
  have mid : i < work D t-1 := by omega
  have lo : i < work D t := by omega
  unfold a1208
  refine Tagged.append ?_ (label_report (p:=336) hw (by decide) (i:=i)
    (fun el _ hr => ticket336 h hw el lo hr) ?_)
  refine Tagged.append ?_ (label_report (p:=144) hw (by decide) (i:=i)
    (fun el _ hr => ticket144 h hw el lo hr) ?_)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one ((seen352 hw hi.le (by omega)).label
    (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (Tagged.one ((seen96 hw hi.le (by omega)).label
    (by decide) ?_ (consume_parity i)))
  refine Tagged.append ?_ (label_report (p:=80) hw (by decide) (i:=i+1)
    (fun el _ hr => ticket80 h hw el hi hr) ?_)
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  exact Tagged.clear (Off.one (Off.waitAt (p:=16) (by decide)))
  all_goals
    try intro el
  all_goals
    simp [at96,at352,wait96,steady96,mid,hi,Nat.add_sub_cancel,sendAt,send,book,page,
      List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false,↓reduceIte,Nat.add_one_ne_zero,
      a1208,List.length_append,List.length_cons,List.length_nil]
    try simp only [reportWidth (D:=D) (t:=t) (by assumption)]
    all_goals omega

theorem middle (h : Active D t) (hw : issuing t) (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (turn D t i) := by
  unfold turn a1398
  refine Tagged.append (Tagged.append (score h hw hi) (derivative h hw hi)) ?_
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=24) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.kv)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  exact Tagged.one ((seen72 hw (show i+2 ≤ work D t from hi)).label (by decide)
    (by simp only [at72,wait72,joined,show i+2-1=i+1 by omega,List.length_append,Nat.add_assoc]) (consume_parity (i+1)))

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.middle
