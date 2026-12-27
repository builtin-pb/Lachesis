import Kernels.DeepSeekRouter.Producer.Delivered
import Kernels.DeepSeekRouter.Gathered
import Kernels.DeepSeekRouter.Memo

/-! # Every producer reached its exit -/

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {E : Election P} {t u : S.Thread} {i m : Nat}

def Complete (E : Election P) : Prop :=
  ∀ t ht, H.Present t ∧ (P t).cut = (E.laneTrace t ht).length

variable (C : E.Complete)
include C

theorem Complete.seen (ht : t.1.val = 0) {a : Access Location Empty .thread}
    (hm : (i,⟨[[.acc a]],[]⟩) ∈ (E.laneTrace t ht).events) :
    (∃ e, H.X.ev e = .own t (t,i) 0 (.acc a)) ∧ i < (P t).cut := by
  obtain ⟨_,lt,r⟩ := (E.path t ht).path.record hm
  rw [← (C t ht).2] at lt
  refine ⟨(C t ht).1 (j:=0) ?_,lt⟩
  rw [ownAt,(P t).agree _ lt,r]
  rfl

private theorem at_meet (ht : t.1.val = 0) (hm : m < rounds t) :
    ownAt H.runs t ((E.laneTrace t ht).meetAt m) 0 0 =
      some (.meet ((S.prog.env t).meet full m)
        ⟨site g m,(E.laneTrace t ht).offer m⟩ ((E.laneTrace t ht).told m).ins) := by
  apply (E.visit ht hm).actual
  rw [(C t ht).2]
  exact ((E.path t ht).path.record ((E.laneTrace t ht).has_meet H ht m hm)).2.1

theorem Complete.offered (ht : t.1.val = 0) (peer : Peers (S:=S) t u) (hm : m < rounds t)
    (q : Fin 32) (hq : lane u = q.val) :
    ((E.laneTrace t ht).told m).ins q =
      some ⟨site g m,(E.laneTrace u (peer.1.trans ht)).offer m⟩ := by
  have atU := at_meet C (peer.1.trans ht) (m:=m) (by rwa [width peer])
  rw [peer.at_place] at atU
  exact (H.issued.2.1 _ _ _ _ _ _ _ (at_meet C ht hm) q _).mpr
    ⟨_,_,_,_,_,atU,Fin.ext (by simpa [Env.lane,History.env_tid] using hq)⟩

theorem Complete.saved (F : Frame H) (ht : t.1.val = 0) (h : group t = 0) (lo : lane t < 8) :
    ((E.laneTrace t ht).detail h).expert = stored ((E.laneTrace t ht).detail h) (lane t) := by
  let d := E.laneTrace t ht
  obtain ⟨⟨e,ev⟩,lt⟩ := C.seen ht (d.has_restore h lo)
  have before := (d.before_read h lo).2
  have small := E.saved_lt F ht h lo (fun u hu old => by
    rw [(C u (hu.1.trans ht)).2,(C t ht).2,
      (E.path u (hu.1.trans ht)).here.mt,(E.path t ht).here.mt,width hu] at old
    exact (Nat.lt_irrefl _ old).elim) ev before.le lt.le
  exact Val.num.inj (E.restore ht h lo ev before lt.le small)

end Lachesis.Router.Producer.Election
