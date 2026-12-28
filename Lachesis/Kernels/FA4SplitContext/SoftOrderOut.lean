import Kernels.FA4SplitContext.SoftFeedSync
import Kernels.FA4SplitContext.SoftOrderElection
import Kernels.FA4SplitContext.CorrChainOrder

/-! # The two outgoing paths

Every load is complete before the next score write. For a probability
store, the lower or upper release orders it before the corresponding PV
read and before any later score write. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j d k m : Nat} {t : S.Thread}
  {g : Groups H} {A : Book H B x u} {h : Link.Lane x u t} {e q w : H.E}

private theorem lower (A : Book H B x u) (h : Link.Lane x u t) (hj : j<size B)
    (before : H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+10)) 0
        (.fence .tcBefore)) (got : Feed.Received H x u .lower j q) : H.X.BasePath e q := by
  let P := A.script h
  obtain ⟨_,hr,⟨v,rfl⟩,_⟩ := P.visit (lower_signal hj)
  obtain ⟨a,E⟩ := Link.present_stage (k:=0) (fp:=event t 112) (op:=Link.update v)
    (A.present t) hr rfl
  have post : Feed.Post H t 112 j a :=
    ⟨_,v,(Feed.low (A.bound h) (extent B H.contract).1).along P hj,E⟩
  have sync := Feed.carried A.frame A.small A.law (.low h rfl post)
    (.matrix (by intro eq; cases eq) rfl got) (Nat.lt_succ_self _)
  obtain ⟨_,_,_,_,_,W⟩ := got
  have first := path_plain (H.po before E.event (.inl (P.strict (by omega))))
    (.inr ⟨_,_,_,before⟩) (by rw [tcgen05,E.event] <;> rfl)
  exact first.trans (sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc W.event))

private theorem upper (A : Book H B x u) (h : Link.Lane x u t) (hj : j<size B)
    (before : H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+14)) 0
        (.fence .tcBefore)) (got : Feed.Received H x u .upper j q) : H.X.BasePath e q := by
  obtain ⟨s,hs,same,won⟩ := A.elected h
  let P := A.script hs
  obtain ⟨_,hr,⟨v,rfl⟩,_⟩ := P.visit (upper_signal hj won)
  obtain ⟨a,E⟩ := Link.present_stage (k:=0) (fp:=event s 128) (op:=Link.update v)
    (A.present s) hr rfl
  have post : Feed.Post H s 128 j a :=
    ⟨_,v,(Feed.high (A.bound hs) (extent B H.contract).1 won).along P hj,E⟩
  have sync := Feed.carried A.frame A.small A.law (.high hs rfl won post)
    (.matrix (by intro eq; cases eq) rfl got) (Nat.lt_succ_self _)
  obtain ⟨_,_,_,_,_,W⟩ := got
  exact (A.across h hs same hj before E.event).trans
    (sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc W.event))

theorem before_next (site : A.At h j (sourceIndex j m) .tcLd w)
    (M : Recorded H B x u g) (hj : j<size B) (hm : m<2)
    (hk : k<size B) (lt : j<k) (hd : d<12) :
    H.X.BaseCause w (g.qk k d).write := by
  obtain ⟨fence,where_,seen⟩ := loaded_before site hj hm
  obtain ⟨q,got,_,future⟩ := M.lower j hj
  have last := (M.score k hk d hd).issue_write
  exact ((seen.trans (A.lower h hj where_ got)).trans
    (future k hk lt d hd)).base last.1 last.2

private theorem Store.report (s : A.Store h j m w) (hj : j<size B) (hm : m<32)
    (l : ∃ q, Feed.Received H x u .lower j q ∧ H.X.BasePath q e)
    (r : 16 ≤ m → ∃ q, Feed.Received H x u .upper j q ∧ H.X.BasePath q e) :
    H.X.ReportedTo w e := by
  obtain ⟨fence,where_,seen⟩ := stored_before s.at_site hj (by omega)
  rcases lt_or_ge m 16 with lo|hi
  · rw [Nat.div_eq_of_lt lo] at where_
    obtain ⟨q,got,path⟩ := l
    exact (seen.trans (A.lower h hj where_ got)).trans path
  rw [show m/16=1 by omega] at where_
  obtain ⟨q,got,path⟩ := r hi
  exact (seen.trans (A.upper h hj where_ got)).trans path

theorem Store.before_score (s : A.Store h j m w) (M : Recorded H B x u g)
    (hj : j<size B) (hm : m<32) (hk : k<size B) (lt : j<k) (hd : d<12) :
    H.X.BaseCause w (g.qk k d).write := by
  obtain ⟨q,low,_,future⟩ := M.lower j hj
  obtain ⟨b,up,_,late⟩ := M.upper j hj
  have last := (M.score k hk d hd).issue_write
  exact (s.report hj hm ⟨q,low,future k hk lt d hd⟩
    (fun _ => ⟨b,up,late k hk lt d hd⟩)).base last.1 last.2

theorem Store.before_value (s : A.Store h j (8*d+k) w) (M : Recorded H B x u g)
    (hj : j<size B) (hd : d<4) (hk : k<8) : H.X.BaseCause w (g.pv j d).left := by
  obtain ⟨q,low,now,_⟩ := M.lower j hj
  obtain ⟨b,up,late,_⟩ := M.upper j hj
  have prob := M.probability j hj d hd
  exact (s.report hj (by omega) ⟨q,low,now d hd⟩ (fun hi =>
    ⟨b,up,late d hd (by omega)⟩)).base (by rw [obj,acc?,prob] <;> rfl) (by rw [issueOf,prob])

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.Store.before_value
