import Kernels.FA4SplitContext.PrepareAnswer
import Kernels.FA4SplitContext.PrepareBarPath
import Kernels.MoeDispatch.Meeting

/-! # Barrier zero responds after all arrivals in its phase

Each lane need only have posted stage two. This uses the same
ordinal defined from issued records as in the causal order proof.
Router's argument works here with launch-local isolation. -/

namespace Lachesis.FA4SplitContext
open Front Exec
open Dispatch (Location)
variable {S : Launches} {gate : Call} {p f a : Launched} {t : S.Thread} {i k m pc : Nat}

namespace History

def Posted (H : History gate S p f a) (t : S.Thread) (i k : Nat) : Prop :=
  ∀ {j x}, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x

theorem Posted.cta {H : History gate S p f a} {v : Told} (post : H.Posted t i 2)
    (rec : (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v)) :
    ∃ a, H.X.Arrives ((S.prog.env t).bar 0) 0 (S.prog.env t).ctaSize
      (Lachesis.weight (S.prog.env t)) t a ∧ H.barOrdinal a = H.barIndex t i ∧ H.X.rv a = v.own 2 := by
  obtain ⟨a,ev⟩ := post (j:=0) (x:=.acc ⟨[(S.prog.env t).bar 0],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize
      (Lachesis.weight (S.prog.env t))) none (v.own 2)⟩) (by rw [ownAt,rec]; rfl)
  exact ⟨a,⟨_,_,_,ev⟩,by rw [barOrdinal,ev],by rw [rv,acc?,ev]; rfl⟩

end History

namespace Stall
variable (σ : Stall gate S p f a) {b : σ.E}

theorem before (wait : σ.X.WaitsAt σ.D b) {x j l} (ev : σ.X.ev b = .own t (t,i) k x)
    (lt : j < i ∨ j = i ∧ l < k) : σ.H.Posted t j l :=
  fun {_ _} h => σ.before_wait wait ev lt h

variable {v : Told} {x : Ev Location}

theorem bar_answer {κ : Fin S.launches.length} (G : σ.H.Barriers κ) (ht : t.1.val = κ.val)
    (blocked : σ.X.Blocked σ.D σ.G b)
    (wait : σ.X.WaitsAt σ.D b)
    (rec : (σ.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v))
    (ev : σ.X.ev b = .own t (t,i) 3 x)
    (all : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      ∃ j m pc v, (σ.runs u)[j]? = some (Dispatch.barrier (S:=S) u m pc v) ∧ σ.H.Posted u j 2 ∧
        σ.H.barIndex u j = σ.H.barIndex t i) : False := by
  classical
  let l := (S.prog.env t).bar 0
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l := by
    unfold l; rw [History.bar]; infer_instance
  have hw := σ.H.barWord t G ht
  obtain ⟨a,arr,index,got⟩ := History.Posted.cta (σ.before wait ev (.inr (show i = i ∧ 2 < 3 from ⟨rfl,by decide⟩))) rec
  have phase := hw.phase σ.H.ok arr
  rw [index,got] at phase
  have done (u : S.Thread) (id : σ.H.X.cta u = (t.1.val,t.2.1.val)) :
      ∃ w, σ.H.X.Arrives l 0 (S.prog.env t).ctaSize (Lachesis.weight (S.prog.env u)) u w ∧
        σ.H.barOrdinal w = σ.H.barIndex t i := by
    rw [σ.H.cta_location] at id
    obtain ⟨hk,hx⟩ := Prod.mk.inj id
    obtain ⟨j,_,_,_,rec',post,ord⟩ := all u (Fin.ext hk) hx
    obtain ⟨w,writes,seq,_⟩ := post.cta rec'
    have eq : (S.prog.env u).bar 0 = l := by unfold l; rw [History.bar,History.bar,hk,hx]
    rw [History.bar_size t eq,eq] at writes
    exact ⟨w,writes,seq.trans ord⟩
  obtain ⟨A,ha⟩ := hw.finset
  obtain ⟨w,ww,wl,last⟩ := σ.last_done (A:=A) (l:=l)
    (fun w wr hit => (hw.writes wr hit).imp_right (ha w).mpr)
    (fun w h => by
      obtain ⟨_,arr⟩ := (ha w).mp h
      exact ⟨(BarWord.arr_ev arr).2.1,(BarWord.arr_ev arr).2.2.1⟩)
  obtain ⟨s,wv,_⟩ := hw.wv_bar σ.H.ok ww wl
  have past := hw.last σ.H.ok done (σ.H.cta_location t) ww wl last
  rw [wv,←phase] at past
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,key,_,at_⟩ := Prog.own_name hn ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  rw [ownAt,rec] at at_
  cases j with
  | succ j => simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at at_
  | zero =>
    have action : x = .acc ⟨[l],.read (.strong .acquire .cta)
        (.wait (.past (v.own 2).phase)) (v.own 3)⟩ := (Option.some.inj at_).symm
    rw [action] at ev
    apply σ.answer blocked ww wl last rfl wv
    · intro l'; simp [In,fp_own ev,Ev.fp,lone.byte]
    simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,Val.phase] at past ⊢
    omega

end Stall
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Stall.bar_answer
