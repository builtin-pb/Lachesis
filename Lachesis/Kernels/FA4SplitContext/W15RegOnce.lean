import Kernels.FA4SplitContext.W15RegFile
import Kernels.FA4SplitContext.W15EffectPath

/-! # A lane sees the adjustment at a single script position -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {i j k n : Nat} {v : Val}
  {x : Entry Location} {xs : List (Entry Location)} {z : State} {r : Record}
  {P : Combine.Path H t xs z n}

def adjustment (t : S.Thread) :=
  Tile.adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))

def payment (t : S.Thread) (v : Val) : Ev Location :=
  .acc ⟨[(some 1,.wg t.2.1.val (t.2.2.val/128))],
    .rmw .weak (.wg 180 ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes) none v⟩

theorem Effect.at_adjustment (h : Effect c p t x (payment t v)) :
    x = adjustment t := by
  generalize eq : payment t v = y at h
  cases h with
  | quiet _ non => exact (non _ eq.symm).elim
  | adj tag => exact tag
  | warp _ fp => rw [← eq] at fp; simp [payment,Ev.fp,History.meet] at fp
  | bar fp => rw [← eq] at fp; simp [payment,Ev.fp,History.bar] at fp
  | arg | input | wait | receive | store | arrive | inc =>
    simp [payment,publishAt,update] at eq


theorem paid_at {m} (shape : (adjustment t).shape m r)
    (hit : (r.own[k]?).bind (·[j]?) = some (payment t v)) : k=2 ∧ j=0 := by
  obtain ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ := shape
  · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    have le : k < 3 := (List.getElem?_eq_some_iff.mp hs).1
    interval_cases k <;> simp [syncEvs] at hs <;> subst st
    · have h := List.mem_of_getElem? hj
      simp [payment,meetEv] at h
    · have h := List.mem_of_getElem? hj
      simp [payment] at h
    have le := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨rfl,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ le)⟩
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit

  have mem : payment t v ∈ (StepOut.fail ⟨[[meetEv (S.prog.env t) s full 0 u.ins]],[]⟩).own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  simp [payment,StepOut.fail,meetEv] at mem

theorem Exact.register_paid (good : Exact P) (pres : H.Present t)
    (valid : ∀ x ∈ xs, Effects c p t x)
    (hit : ownAt H.runs t i k j = some (payment t v)) :
    Marks P i (adjustment t) ∧ k=2 ∧ j=0 := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
  have mem : payment t v ∈ r.own.flatten := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨x,hx,h,_,shape⟩ := good.effect pres valid hr mem
  obtain rfl := h.at_adjustment
  exact ⟨hx,paid_at shape hit⟩


theorem Exact.paid_once (good : Exact P) (pres : H.Present t)
    (valid : ∀ x ∈ xs, Effects c p t x) (ord : Ordered xs)
    (hw : RegisterEvent H t 180 w) (hd : RegisterEvent H t 180 d) : w=d := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e} (pay : RegisterEvent H t 180 e) :
      ∃ i, Marks P i (adjustment t) ∧ name e = .own t i 2 0 := by
    obtain ⟨i,k,v,ev⟩ := pay
    obtain ⟨q,j,eq,tag,ho⟩ := Prog.own_name hn ev
    obtain rfl : i=q := (Prod.mk.inj eq).2
    obtain ⟨mark,rfl,rfl⟩ := good.register_paid pres valid ho
    exact ⟨_,mark,tag⟩
  obtain ⟨i,hi,wi⟩ := one hw
  obtain ⟨j,hj,dj⟩ := one hd
  have eq : i=j := le_antisymm
    (le_of_not_gt (fun gt => (lt_irrefl _ ((positions hj hi ord).mp gt))))
    (le_of_not_gt (fun gt => (lt_irrefl _ ((positions hi hj ord).mp gt))))
  subst j
  exact inj (wi.trans dj.symm)


theorem Exact.paid (good : Exact P) (pres : H.Present t)
    (ended : Exited (S.prog.env t) z) (here : adjustment t ∈ xs) :
    ∃ e, RegisterEvent H t 180 e := by
  obtain ⟨A⟩ := good.checked.complete pres ended
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp here
  obtain ⟨r,hr,shape,reply⟩ := A.visit hi
  obtain ⟨s,u,hs,_,rfl|⟨rfl,fail⟩⟩ := shape
  · obtain ⟨e,ev⟩ := pres (j:=0) (k:=2) (i:=A.pos i) (x:=payment t (u.own 2))
      (by rw [ownAt,hr]; rfl)
    exact ⟨e,_,_,_,ev⟩
  have got := reply _ _ u.ins rfl
  have agree : Compatible 180 (fun _ => 0) u.ins := fun j _ h =>
    Option.some.inj (h.symm.trans (got j))
  rw [agree.site hs] at fail
  contradiction

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Exact.paid_once
