import Kernels.FA4SplitContext.CopyTable


/-! # Copy warp meetings after the split index -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Matrix
open W15 (Role Table Script OfferAt)
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {b x h j pair n lo hi prev : Nat} {es : List (Entry Location)}
  {u v : List OfferAt} {winner : Fin 32} {k fk : KLaunch}

def bodyOffers (n : Nat) :=
  polls [1046,1054,1065,1076,1089,1094,1105,1116,1134,1140,1151,1162,1185,1191,1198] ++
    repeats n

set_option maxRecDepth 12000 in
theorem body_plan :
    Tracks H t (bodyOffers (hi-1-lo))
      (copies (S.prog.env t) winner c k fk x b pair h prev lo hi) := by
  have proxy : Tracks H t [] (acquireAt c x b prev) := by
    unfold acquireAt
    split
    · exact .nil
    exact .fence .nil
  simp only [copies,List.append_assoc]
  exact (kv_polls (pc:=1043)).append ((key_polls (pc:=1054)).append
    ((q_polls (pc:=1087)).append ((query_polls (pc:=1094)).append
    ((q_polls (pc:=1132)).append ((query_polls (pc:=1140)).append
    (proxy.append ((kv_polls (pc:=1182)).append ((value_polls (pc:=1191)).append
    loop_polls))))))))

def midOffers (n : Nat) := polls [990,995,996,1012] ++ bodyOffers n

def tailOffers := polls [1309,1354]

theorem drain_plan :
    Tracks H t (polls [1354]) (drain (S.prog.env t) (shared x) winner j 0) := by
  refine .observe (.observe (.observe (.observe (.observe (.observe (.swap ?_))))))
  split
  · intro K m _
    refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) .leave
    rintro _ ⟨_,rfl⟩; simp
  exact fun _ _ _ => .leave

theorem tail_plan (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch) :
    Script H t (agenda c t.2.1.val b (u++tailOffers))
      (startAt b+u.length+tailOffers.length) (startAt b+u.length)
      (finish c (S.prog.env t) winner t.2.1.val j) := by
  refine .observe (.step (packet F D G ht live rfl) (.arrive (.observe ?_)))
  exact last (v:=tailOffers) ((credit (pc:=1309)).append drain_plan)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.tail_plan
