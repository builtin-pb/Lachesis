import Kernels.SpeculativeTree.FineStallPosted

/-! # A phase with every CTA arrival cannot be blocked -/

namespace Lachesis.SpeculativeTree.Stall
open Front Exec
open Dispatch (barrier ballot rendezvous)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} (σ : Stall S n calls)
    {t : S.Thread} {i m pc : Nat} {v : Told} {b : σ.E} {x : Ev Location}

theorem bar_answer (blocked : σ.X.Blocked σ.D σ.G b)
    (wait : σ.X.WaitsAt σ.D b)
    (rec : (σ.runs t)[i]? = some (barrier (S:=S) t m pc v))
    (ev : σ.X.ev b = .own t (t,i) 3 x)
    (all : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      ∃ j m pc v, (σ.runs u)[j]? = some (barrier (S:=S) u m pc v) ∧ σ.H.Posted u j 2 ∧
        σ.H.barIndex u j = σ.H.barIndex t i) : False := by
  classical
  let l := (S.prog.env t).bar 0
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l := by
    unfold l; rw [History.bar]; infer_instance
  have hw := σ.H.barWord t
  obtain ⟨a,arr,index,got⟩ := History.Posted.cta (σ.before wait ev (.inr (show i = i ∧ 2 < 3 from ⟨rfl,by decide⟩))) rec
  have phase := hw.phase σ.H.ok arr
  rw [index,got] at phase
  have done (u : S.Thread) (id : σ.H.X.cta u = (t.1.val,t.2.1.val)) :
      ∃ w, σ.H.X.Arrives l 0 (S.prog.env t).ctaSize (weight (S.prog.env u)) u w ∧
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

end Lachesis.SpeculativeTree.Stall
#print axioms Lachesis.SpeculativeTree.Stall.bar_answer
