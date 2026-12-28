import Kernels.FA4Backward.Main.ComputeValueEnds

/-! # A cell's allocation and deallocation each have one possible name -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e f : H.E}
  {c r d i k j m : Nat} {pos : S.Thread → Nat → Nat} {q : Record}
  {op : Setup S → S.Thread → Nat}

def Single (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (op : Setup S → S.Thread → Nat) (c k j : Nat) (e : H.E) : Prop :=
  ∀ name : H.E → Name S.Thread Place,
    (∀ z, S.prog.evAt H.runs (name z) = some ((H.X.ev z).mapE name)) →
    ∃ t : S.Thread, Active D t ∧ warp t = 12 ∧ lane t = 0 ∧ block t = c ∧
      name e = .own t (pos t (op D t)) k j

theorem Single.eq (a : Single D H pos op c k j e)
    (b : Single D H pos op c k j f) : e = f := by
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  obtain ⟨t,ht,wt,lt,bt,et⟩ := a name named
  obtain ⟨u,hu,wu,lu,bu,eu⟩ := b name named
  unfold warp at wt wu
  unfold lane at lt lu
  obtain rfl : u = t := Setup.thread_ext (hu.launch.trans ht.launch.symm)
    (bu.trans bt.symm) (by omega)
  exact inj (et.trans eu.symm)

theorem allocation (h : Active D t)
    (ha : (actions D t)[i]? = some (.alloc t))
    (hr : (H.runs t)[pos t i]? = some q)
    (hs : shape t (.alloc t) m q)
    (atI : AtIssue H t (pos t i) e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    GrantCells D H pos c e ∧ Single D H pos Forward.atTake (c/2*2) 3 0 e := by
  have hp : point (.alloc t) = some (.check 761 (Nat.pair 512 (base t + 288))) := rfl
  obtain ⟨hw,eq⟩ := Forward.identify ha hp rfl
  have step : i = Forward.atTake D t := by
    rcases eq with ok|bad|bad
    · exact ok.1
    · cases bad.2.2
    cases bad.2.2
  subst i
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := hs
  obtain ⟨k,j,y,hx,he⟩ := atI.direct hr (by unfold sync; dsimp only; split <;> rfl)
  have loc := own_hit hit he
  obtain ⟨lead,cta,rfl,rfl,rfl⟩ := granted hx loc
  refine ⟨⟨t,h,hw,lead,cta,_,_,he⟩,?_⟩
  intro name named
  obtain ⟨n,b,eq,no,hb⟩ := Prog.own_name named he
  obtain rfl : n = pos t (Forward.atTake D t) := (Prod.mk.inj eq).2.symm
  rw [ownAt,hr] at hb
  obtain rfl := (granted hb loc).2.2.2.1
  exact ⟨t,h,hw,lead,cta,no⟩

theorem deallocation (h : Active D t)
    (ha : (actions D t)[i]? = some (.dealloc t))
    (hr : (H.runs t)[pos t i]? = some q)
    (hs : shape t (.dealloc t) m q)
    (atI : AtIssue H t (pos t i) e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    FreeCells D H pos c e ∧ Single D H pos Forward.atFree c 2 1 e := by
  have hp : point (.dealloc t) = some (.check 1609 (Nat.pair 512 0)) := rfl
  obtain ⟨hw,eq⟩ := Forward.identify ha hp rfl
  have step : i = Forward.atFree D t := by
    rcases eq with bad|bad|ok
    · cases bad.2.2
    · cases bad.2.2
    exact ok.1
  subst i
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := hs
  obtain ⟨k,j,y,hx,he⟩ := atI.direct hr (by unfold sync; dsimp only; split <;> rfl)
  have loc := own_hit hit he
  obtain ⟨lead,cta,rfl,rfl,rfl⟩ := freed_at hx loc
  refine ⟨⟨t,h,hw,lead,cta,_,he⟩,?_⟩
  intro name named
  obtain ⟨n,b,eq,no,hb⟩ := Prog.own_name named he
  obtain rfl : n = pos t (Forward.atFree D t) := (Prod.mk.inj eq).2.symm
  rw [ownAt,hr] at hb
  obtain rfl := (freed_at hb loc).2.2.2.1
  exact ⟨t,h,hw,lead,cta,no⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.allocation
#print axioms Lachesis.Backward.Main.Tensor.deallocation
