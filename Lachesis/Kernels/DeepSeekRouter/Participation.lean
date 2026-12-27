import Kernels.DeepSeekRouter.Named
import Kernels.DeepSeekRouter.Chain

/-! # Accounting for every operand of an answered meeting

The set of offers is a function of the meeting location, even for
lanes reaching that location at different instruction counts. -/

namespace Lachesis.Router.Meet
open Front Exec Warp
variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {t u : S.Thread} {i j k m n a b p q : Nat} {x y : Told} {site : Nat → Nat}
  {test : Record → Prop} {Q : H.Prefix t test}

theorem Peers.symm (h : Peers (S := S) t u) : Peers (S := S) u t :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem Peers.eq (h : Peers (S := S) t u) (lane : u.2.2.val%32 = t.2.2.val%32) : u = t := by
  obtain ⟨c,l⟩ := h.2
  have e : u.2.2.val = t.2.2.val := by omega
  have f := h.1
  obtain ⟨κ,b,s⟩ := t
  obtain ⟨ι,d,z⟩ := u
  obtain rfl : ι = κ := Fin.ext f
  obtain rfl : d = b := Fin.ext c
  obtain rfl : z = s := Fin.ext e
  rfl

theorem Peers.at_place (h : Peers (S := S) t u) (m : Nat) :
    (S.prog.env u).meet full m = (S.prog.env t).meet full m := by
  rw [History.meet,History.meet,h.1,h.2.1,h.2.2]

structure Visit (Q : H.Prefix t test) (i m p a : Nat) (x : Told) : Prop where
  prior : ∀ j < i, ¬Exited (S.prog.env t) (Q.state j)
  valid : Slot Q i m p a
  shape : Named (S := S) t m p a x (Q.recd i)

theorem visit_of {r : Record} {rs : Actions} (w : Q.toTrack.Path 0 n rs)
    (hit : (i,r) ∈ rs) (name : Named (S := S) t m p a x r)
    (ok : test r) : Visit Q i m p a x := by
  obtain ⟨_,lt,eq⟩ := w.record hit
  subst r
  refine ⟨fun _ h => (w.at_step (Nat.zero_le _) (h.trans lt)).1,
    ⟨(w.at_step (Nat.zero_le _) lt).1,name.good ok,⟨_,name.first⟩,?_⟩,name⟩
  intro l o ins h
  exact ⟨(name.only _ _ _ h).1,(name.only _ _ _ h).2.1⟩

namespace Visit
variable (V : Visit Q i m p a x)
include V

theorem found : Found Q m p a := ⟨_,V.prior,V.valid⟩

theorem actual (h : i < Q.cut) :
    ownAt H.runs t i 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨p,a⟩ x.ins) := by
  rw [ownAt,Q.agree _ h]; exact V.shape.first

theorem earlier (W : Visit Q j n q b y) (lt : m < n) : i < j := by
  by_contra! ge
  have h := monotone (P := Q) (fun _ _ w => V.prior _ w) ge
  rw [V.valid.ordinal,W.valid.ordinal] at h
  exact lt.not_ge h

theorem same {other : Record → Prop} {R : H.Prefix u other} (U : Visit R j m q b y)
    (h : Peers (S := S) t u) (lt : i < Q.cut) (le : j < R.cut) : x.ins = y.ins := by
  have a₁ := V.actual lt
  have a₂ := U.actual le
  rw [h.at_place] at a₂
  funext z
  apply Option.ext
  intro w
  exact (H.issued.2.1 _ _ _ _ _ _ _ a₁ z w).trans (H.issued.2.1 _ _ _ _ _ _ _ a₂ z w).symm

theorem from_sent {o : Offer} (sent : Sent Q m j o) :
    i = j ∧ o = ⟨p,a⟩ := by
  obtain ⟨_,hit⟩ := sent.representative
  exact ⟨(same_step V.valid sent.index sent.le hit V.prior).symm,sent.matches V.found⟩

end Visit

theorem Through.earlier (h : Through Q n) (lt : m ≤ n) : Through Q m :=
  fun w => h (w.trans_le lt)

theorem Through.begins (h : Through Q n) (lt : m < n) : Begins Q m := by
  intro eq r hr seen
  obtain ⟨o,v,first,_⟩ := (h (eq.trans_lt lt) _ hr seen).stand
  exact ⟨_,o,v,first⟩

variable {allow : S.Thread → Record → Prop} {P : ∀ u, H.Prefix u (allow u)}

theorem answered (F : Frame H) (V : Visit (P t) i m p a x)
    (ready : Ready P t site m) (hi : i < (P t).cut)
    (seen : ∀ ⦃z⦄, ownAt H.runs t i 1 0 = some z → ∃ e, H.X.ev e = .own t (t,i) 1 z) :
    Sources P t m x.ins := by
  obtain ⟨e,ev⟩ := seen (z := .acc ⟨[(S.prog.env t).meet full m],
    .read .weak (.wait (.reached ((S.prog.env t).peers full))) (x.own 1)⟩)
    (by rw [ownAt,(P t).agree _ hi,Option.bind_some,V.shape.stages.2]; rfl)
  exact ready.sources F ev (V.actual hi)

end Lachesis.Router.Meet
