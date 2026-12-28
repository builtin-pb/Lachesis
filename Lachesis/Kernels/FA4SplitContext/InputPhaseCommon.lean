import Kernels.FA4SplitContext.CorrLowObject
import Kernels.MegaMoeEightGpus.Ring2.Window

/-! # Update validity and phase windows for the forward mbarriers

Repeated slots use their own exchange protocol. For a slot that never receives
more than the initial count of arrivals, every update still reads phase zero. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)

def Valid (H : History c S p f a) (e : H.E) : Prop :=
  (∀ y ∈ H.X.acc? e, y.2.defined) ∧
  ((H.X.rv e).phase ≥ 1 →
    ∃ w, (∃ y ∈ H.X.acc? w, y.2.query ∧ y.2.answers) ∧ H.X.SameFp w e ∧
      (H.X.rv w).phase = (H.X.rv e).phase ∧ H.X.BaseOrBefore w e ∧
      ¬∃ s l f, H.X.rf s l w ∧ ¬H.X.Reads f ∧ H.X.co s f ∧ H.X.co f e)

theorem update (h : Low.Sender H x o e) :
    ∃ n tx, Ring2.Modifies H.X e (.mb n tx) := by
  rcases h with ⟨_,_,n,tx,v,_,_,_,st⟩|⟨_,_,_,_,n,tx,v,_,_,_,ev,_⟩
  · refine ⟨n,tx,Ring2.Update.modifies ?_ rfl⟩
    exact ⟨.thread,.release,.cta,some .ret,v,by rw [acc?,st.event]; rfl,trivial⟩
  refine ⟨n,tx,Ring2.Update.modifies ?_ rfl⟩
  exact ⟨.unit,.release,.cluster,none,v,by rw [acc?,ev]; rfl,trivial⟩

theorem changed (h : Low.Sender H x o e) (ne : H.X.wv e ≠ H.X.rv e) :
    ∀ y ∈ H.X.acc? e, y.2.defined := by
  obtain ⟨n,tx,u⟩ := update h
  apply u.defined
  have v := u.value
  cases he : (Upd.mb n tx).eval (H.X.rv e) with
  | none => rw [he] at v; exact (ne v).elim
  | some => rfl

theorem protocol {α : Type} {P : Ring2.Plan α H.E} {port : α}
    (rules : P.Rules H.X) (arr : P.Arr port e) (send : Low.Sender H x o e) : Valid H e := by
  obtain ⟨n,tx,u⟩ := update send
  refine ⟨?_,rules.in_window H.ok arr (.inl ⟨n,tx,u.update⟩)⟩
  obtain ⟨_,_,a⟩ := arr
  exact ((rules.good H.ok e).arr a).defined

theorem first_word {A : Finset H.E} {cap : MbCount} (h : Low.Sender H x o e)
    (one : H.X.MbWord A z cap) (mem : e ∈ A) (count : A.card ≤ cap.val) : Valid H e := by
  have rv := (rank_state H.ok one e mem).1
  refine ⟨changed h ?_,fun pos => ?_⟩
  · rw [(one.arr e mem).2.2.2.2,rv,MbState.after_succ cap.2.1]
    intro eq
    have := MbState.after_inj cap.2.1 (Val.mbar.inj eq)
    omega
  have zero : (H.X.rv e).phase=0 := by
    rw [rv]
    exact Nat.div_eq_of_lt ((MbWord.rank_lt_card mem H.ok).trans_le count)
  omega

include F D G R

theorem word (ok : Low.slot o) (h : Low.Sender H x o e) :
    ∃ z, H.X.MbObj (traffic H x o) z (Low.site o).2 ∧ H.X.fp z=shared x o 8 := by
  obtain ⟨_,_,u⟩ := update h
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) ∈
      shared x o 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,z,hz,_⟩ := Low.read F (barriers F) ok u.reads (.inl u.obj) mem
    (by rwa [In,h.reading.2.2])
  exact ⟨z,object F D G R ok hz,hz.fp⟩

theorem once (ok : Low.slot o) (h : Low.Sender H x o e)
    (steps : ∀ ⦃w⦄, Low.Sender H x o w →
      H.X.wv w = (Upd.mbStep 1 0 (H.X.rv w)).getD (H.X.rv w))
    (count : (traffic H x o).card ≤ (Low.site o).2.val) : Valid H e := by
  obtain ⟨z,obj,fp⟩ := word F D G R ok h
  have one : H.X.MbWord (traffic H x o) z (Low.site o).2 := by
    refine ⟨obj,?_⟩
    intro w mem
    have send := traffic_iff.mp mem
    obtain ⟨rd,wr,eq⟩ := send.reading
    exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,eq,fp],steps send⟩
  exact first_word h one (traffic_iff.mpr h) count

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.once
