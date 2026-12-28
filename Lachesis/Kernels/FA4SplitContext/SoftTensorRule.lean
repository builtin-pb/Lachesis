import Kernels.FA4SplitContext.FNumeric
import Kernels.FA4SplitContext.SoftRoles
import Kernels.FA4SplitContext.SoftTensor

/-! # Offers of an already-issued Tensor Memory operation

A returned wait sees all thirty-two arrivals. In a complete graph,
a rejected address would require a disagreeing peer. A stall prefix
contains no failed action. The data returned by a load is independent
of this argument. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : W15.Table} {n m pc addr i j : Nat} {z : State}
  {xs : List (Entry Location)} {x : Entry Location}
  {P : Combine.Path H t xs z n} {r : Record}
  {kind : AsyncOp} {ls : List Location} {w : Nat → Nat} {vs : List Nat}

def IssuedTensor (e : Env Reg Location) (pc m a : Nat) (kind : AsyncOp) (r : Record) :=
  ∃ ops check, (tensor e pc a kind ops check).shape m r

private theorem tensor_answer
    (R : Replies H) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r)
    (shape : IssuedTensor (S.prog.env t) pc m addr kind r)
    (vis : H.Visible t i r)
    (sel : ∀ (k : Nat) ins, (r.own[k]?).bind (·[0]?) = some
      (Ev.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins) →
      Combine.Selected H t m pc (fun _ => addr)) :
    Agrees pc addr r := by
  obtain ⟨ops,check,s,u,hs,hm,record⟩ := shape
  subst pc m
  have first : (r.own[1]?).bind (·[0]?) = some (Ev.meet
      ((S.prog.env t).meet full s.meets) ⟨s.pc,addr⟩ u.ins) := by
    rcases record with rfl|⟨rfl,_⟩ <;> rfl
  have here : ownAt H.runs t i 1 0 = some (Ev.meet
      ((S.prog.env t).meet full s.meets) ⟨s.pc,addr⟩ u.ins) := by
    rw [ownAt,hr]; exact first
  have select := sel 1 u.ins first
  intro l o got h
  obtain ⟨_,_,rfl⟩ := Ev.meet.inj (Option.some.inj (h.symm.trans first))
  rcases record with rfl|⟨rfl,conflict⟩
  · obtain ⟨e,ev⟩ := vis (k:=2) (j:=0) rfl
    change H.X.ev e = .own t (t,i) 2 (.acc ⟨[(S.prog.env t).meet full s.meets],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) (u.own 1)⟩) at ev
    rw [(Tile.units H ht).1] at ev
    intro d
    obtain ⟨v,e',b,k,sm,y,o,ans,hv,hb,hw,laneEq,ha,hx⟩ := W15.lane_joined H ht ev d
    have got := (H.issued.2.1 _ _ _ _ _ _ _ here d o).mpr ⟨v,b,k,0,ans,hx,laneEq⟩
    rw [select hv hb hw hx ⟨e',_,_,ha⟩] at got
    exact got
  exfalso
  rcases R with all|clean
  · have ok : Compatible s.pc (fun _ => addr) u.ins := by
      intro d y hy
      obtain ⟨v,b,k,d',ans,hit,laneEq⟩ := (H.issued.2.1 _ _ _ _ _ _ _ here d y).mp hy
      obtain ⟨hv,hb,hw⟩ := Combine.peer (H:=H) (t:=t) hit
      obtain ⟨e,h⟩ := all v hit
      exact select hv hb hw hit ⟨e,_,_,h⟩
    rw [ok.site (s:=s) rfl,ok.constant] at conflict
    contradiction
  obtain ⟨e,ev⟩ := vis (k:=2) (j:=0) rfl
  exact clean ⟨e,_,_,_,ev⟩

theorem Rule.tensor (kind : AsyncOp)
    (site : K.site m = pc) (arg : K.value m = fun _ => addr)
    (issued : ∀ r, x.shape m r → IssuedTensor (S.prog.env t) pc m addr kind r)
    (get : ∀ ⦃i r⦄, Combine.Point P i j → (H.runs t)[i]? = some r → x.shape m r →
      H.Visible t i r → Agrees pc addr r → x.reply r) : Rule P K m j x where
  predict r sh l o ins hit := by
    rw [site,arg]
    obtain ⟨_,_,s,u,hs,hm,h⟩ := issued r sh
    rcases h with rfl|⟨rfl,_⟩ <;>
      simp [syncEvs,meetEv,hs,hm,History.meet] at hit <;> exact ⟨hit.1,hit.2.1⟩
  answer _ R ht eq _ r hr shape vis sel := by
    rw [site,arg] at sel
    exact get (.inr ⟨eq.symm,rfl⟩) hr shape vis
      (tensor_answer R ht hr (issued _ shape) vis sel)

theorem Rule.readTensor (site : K.site m = pc) (arg : K.value m = fun _ => addr)
    (data : ∀ ⦃i r⦄, Combine.Point P i j → (H.runs t)[i]? = some r →
      (tcRead (S.prog.env t) pc addr ls w).shape m r → H.Visible t i r →
      Agrees pc addr r → ∀ us ∈ r.unit, ∀ k < ls.length,
        (us[k]?).map Access.op = some (.read .weak (.feed .tmem) (.num (w k)))) :
    Rule P K m j (tcRead (S.prog.env t) pc addr ls w) := by
  refine .tensor .tcLd site arg (fun _ h => ⟨_,_,h⟩) ?_
  exact fun _ _ point hr sh vis got => ⟨got,data point hr sh vis got⟩

theorem Rule.writeTensor (site : K.site m = pc) (arg : K.value m = fun _ => addr) :
    Rule P K m j (tcWrite (S.prog.env t) pc addr ls vs) := by
  refine .tensor .tcSt site arg (fun _ h => ⟨_,_,h⟩) ?_
  exact fun _ _ _ _ _ _ got => ⟨got,fun _ _ => trivial⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.Rule.readTensor
