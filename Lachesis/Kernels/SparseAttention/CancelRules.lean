import Kernels.SparseAttention.CancelWord
import Kernels.SparseAttention.CancelReuse
import Proofs.Kit.Cut
import Proofs.Kit.Matrix.Handoff

/-! # What a returned wait has heard

All seats of every prior phase reach the waiter. Both sides are at home
in the same CTA, even when the update is a unit's completion signal. -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Shield Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
  {start : Thread k → Nat} {C : Clock H start} {i j n p m c : Nat} {a e q : H.E}
  {b : Bool} {v : Val}

theorem rules (C : Clock H start) (c : Nat) : (C.plan c).Rules H.X := by
  classical
  refine ⟨H.graph.finite_noninitial,fun _ _ => trivial,fun _ => trivial,fun _ => trivial,
    ?_,fun _ => word,?_,?_,?_,?_,?_,fun h => reuse h,fun h _ => floor h⟩
  · intro b
    change (mode b).Valid
    cases b <;> exact ⟨by decide,by decide,by decide⟩
  · rintro b n p a ⟨_,_,_,h⟩
    exact h.bound
  · rintro b n p a a' ⟨t,i,ht,h⟩ ⟨u,j,hu,h'⟩
    exact h.unique h' (Fin.ext (ht.trans hu.symm))
  · rintro b n p m p' a ⟨_,_,_,h⟩ ⟨_,_,_,h'⟩
    exact h.index h'
  · rintro b n p a ⟨_,_,_,h⟩
    exact h.upd
  · rintro b n q ⟨t,i,v,_,_,he⟩
    exact .inl ⟨show (mode b).named = false by cases b <;> rfl,_,_,_,_,_,_,he⟩

private theorem signal_home {s : H.E} {x o c : Nat}
    (he : H.X.ev a = .unit s (.signal (mb c o) (.mb 0 (-16)) v))
    (hs : H.X.ev s = .own t (t,i) 0 (.issue (.tryCancel x))) : H.X.ctaOf a = c := by
  obtain ⟨_,_,_,_,_,_,_,hsp,hh,_⟩ := H.graph
  have hsh : H.X.space (sm c o) = .shared := by rw [hsp]; rfl
  have hho : H.X.home (sm c o) = c := by rw [hh]; rfl
  have hfp : mb c o = sm c o :: ((List.range 7).map fun j => sm c (o+(j+1))) := by
    unfold mb smBytesAt
    simp [List.range_succ_eq_map]
  have ht : H.X.thOf a = some t := by unfold thOf; rw [he]; simp only [hs]
  unfold ctaOf
  rw [ht,he]
  simp only [Access.signal,hfp]
  rw [List.find?_cons_of_pos (by simpa using hsh),Option.map_some,Option.getD_some,hho]

theorem Seat.strong (h : C.Seat t i n a b p) (hc : t.1.val = u.1.val)
    (he : H.X.ev q = .own u (u,j) 1 (waited u.1 (offset b) m v)) : H.X.MorallyStrong a q := by
  have hq : H.X.ctaOf q = u.1.val := H.graph.own_cta he
  have ha : H.X.ctaOf a = u.1.val := by
    rw [← hc]
    cases h with
    | pledge _ _ h | note _ _ h => exact H.graph.own_cta h
    | signal _ _ hs h => exact signal_home h hs
  have hfp := h.fp
  rw [hc] at hfp
  have hfq : H.X.fp q = mb u.1 (offset b) := by simp [Exec.fp,he,waited,Ev.fp]
  have hp : H.X.proxy a = .generic := by
    cases h with
    | pledge _ _ h | note _ _ h => exact proxy_own h (by simp [arrival])
    | signal _ _ _ h => simp [Exec.proxy,h,Access.signal,Op.obj,Upd.obj,Op.operand?]
  have hs : H.X.scope? a = some .cta ∨ H.X.scope? a = some .cluster := by
    cases h with
    | pledge _ _ h | note _ _ h => exact .inl (by simp [scope?,Exec.acc?,h,arrival,Op.scope?])
    | signal _ _ _ h => exact .inr (by simp [scope?,Exec.acc?,h,Access.signal,Op.scope?])
  refine ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨fun l => by rw [Exec.In,Exec.In,hfp,hfq],.inl ?_⟩⟩
  · rcases hs with hs|hs <;> simp [ScopeIncludes,hs,cluOf,hq,ha]
  · simp [ScopeIncludes,scope?,Exec.acc?,he,waited,Op.scope?,hq,ha]
  · rw [hp,proxy_own he (by simp [waited])]
  · have addr : H.X.address a = (ids (Thread k) Nat Nat Loc).host.address (H.X.fp a) := by
      cases h with
      | pledge _ _ h | note _ _ h => simp [Exec.address,h,Exec.fp,arrival,Ev.fp]
      | signal _ _ _ h => simp [Exec.address,h,Exec.fp,Access.signal]
    rw [addr,hfp]
    simp [Exec.address,he,waited,Ev.fp]

theorem from_seat (wait : (C.plan c).wait b m q) (hn : n < m) (hp : p < (mode b).slots) :
    ∃ (t : Thread k) (i : Nat) (a : H.E), t.1.val = c ∧ C.Seat t i n a b p ∧
      H.X.Before a q ∧ H.X.BasePath a q := by
  have hh := ((C.rules c).good H.ok q).wait wait
  obtain ⟨a,⟨t,i,ht,h⟩,hb,obs⟩ := hh.reached n hn p hp
  obtain ⟨u,j,_,hu,_,he⟩ := wait
  obtain ⟨ho,hs⟩ := obs (h.strong (ht.trans hu.symm) he)
  exact ⟨_,_,_,ht,h,hb,Obs.path H.ok ho hs⟩

end Lachesis.SparseAttention.CLC.Clock
