import Kernels.FA4SplitContext.InputPhaseTx
import Kernels.FA4SplitContext.CopyClassInfo

/-! # At most four contributions before the optional rearm of Q1 -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x o n s : Nat} {e w z : H.E}
variable {A : Finset H.E}
open Loader (Runner)

private theorem first
    (obj : H.X.MbObj A z ⟨1,by decide⟩)
    (arr : ∀ a ∈ A, H.X.Reads a ∧ H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.SameFp a z ∧ Query.Payment H a)
    (size : A.card ≤ 4) (one : A.sum (Query.count H) ≤ 1) :
    H.X.TxWord A z ⟨1,by decide⟩ (Query.count H) (Query.delta H) (fun _ => 0) := by
  obtain ⟨ok,last,_⟩ := q_rules (da:=Query.count H) (dt:=Query.delta H) (fun _ _ => rfl) size one
  refine ⟨obj,arr,fun u S sub => ok S (sub.trans (Finset.filter_subset _ _)),
    ?_,fun _ _ u hu => (Nat.not_lt_zero u hu).elim,fun _ _ _ _ hlt => (Nat.lt_irrefl 0 hlt).elim⟩
  intro u S sub ha ht
  have eq := last S (sub.trans (Finset.filter_subset _ _)) ha ht
  exact Finset.eq_of_subset_of_card_le sub
    ((Finset.card_filter_le _ _).trans (le_of_eq (congrArg Finset.card eq.symm)))

private theorem rearm {q : H.E} {v : Val} {fp : List Location}
    (obj : H.X.MbObj (insert w A) z ⟨1,by decide⟩)
    (arr : ∀ a ∈ insert w A, H.X.Reads a ∧ H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.SameFp a z ∧ Query.Payment H a)
    (size : A.card ≤ 4) (one : A.sum (Query.count H) ≤ 1)
    (price : Query.count H w=1)
    (wait : H.X.ev q=.own t (t,n) 1 (.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩))
    (same : H.X.SameFp q z) (po : H.X.po q w) :
    H.X.TxWord (insert w A) z ⟨1,by decide⟩ (Query.count H) (Query.delta H)
      (fun d => if d=w then 1 else 0) := by
  obtain ⟨ok,last,_⟩ := q_rules (da:=Query.count H) (dt:=Query.delta H) (fun _ _ => rfl) size one
  obtain ⟨fa,ft,co⟩ := before_rearm (da:=Query.count H) (dt:=Query.delta H) H.ok obj arr ok last wait same po
  have price_tx : Query.delta H w=49152 := by rw [Query.delta,price];rfl
  have ne : w ∉ A := fun hw => H.ok.wf.co_irrefl w (co w hw)
  let round (a : H.E) : Nat := if a=w then 1 else 0
  have zero : (insert w A).filter (round · = 0) = A := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_insert]
    exact ⟨fun ⟨m,r⟩ => m.resolve_left (by rintro rfl;simp [round] at r),
      fun ha => ⟨.inr ha,if_neg (by rintro rfl;exact ne ha)⟩⟩
  have rest (u : Nat) : (insert w A).filter (round · = u+1) ⊆ {w} := by
    intro x hx
    have eq := (Finset.mem_filter.mp hx).2
    unfold round at eq
    split at eq
    · exact Finset.mem_singleton.mpr (by assumption)
    omega
  change H.X.TxWord _ _ _ _ _ round
  refine ⟨obj,arr,?_,?_,?_,?_⟩
  · rintro (_|u) S sub
    · rw [zero] at sub
      exact ok S sub
    rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl <;>
      simp [price_tx,price,MbState.txOk]
  · rintro (_|u) S sub a d
    · rw [zero] at sub ⊢
      exact last S sub a d
    rcases Finset.subset_singleton_iff.mp (sub.trans (rest u)) with rfl|rfl
    · simp at a
    simp [price_tx] at d
  · intro a ha u hu
    have eq : u=0 := by unfold round at hu;split at hu <;> omega
    rw [eq,zero]
    exact ⟨fa,ft⟩
  intro a ha b hb lt
  unfold round at lt
  split_ifs at lt <;> try omega
  rename_i ha' hb'
  subst b
  exact co a ((Finset.mem_insert.mp ha).resolve_left ha')

theorem initial (send : Low.Sender H x o e)
    (obj : H.X.MbObj (traffic H x o) z ⟨1,by decide⟩)
    (loc : H.X.fp z=shared x o 8)
    (charges : ∀ w ∈ traffic H x o, Query.Payment H w)
    (size : (traffic H x o).card ≤ 4) (one : (traffic H x o).sum (Query.count H) ≤ 1) : Valid H e := by
  refine tx_valid (first obj ?_ size one) send (traffic_iff.mpr send) (by simp)
  intro w hw
  obtain ⟨rd,wr,fp⟩ := (traffic_iff.mp hw).reading
  exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,fp,loc],charges _ hw⟩

theorem active_query (L : Runner H B t) (U : H.Units) (hs : s<2)
    (send : Low.Sender H t.2.1.val (8*s) e) : Valid H e := by
  have ok : Low.slot (8*s) := by unfold Low.slot;omega
  obtain ⟨z,obj,loc⟩ := word L.lane.frame L.lane.inputs L.lane.setup L.lane.receipts ok send
  have cap : (Low.site (8*s)).2=⟨1,by decide⟩ := by interval_cases s <;> rfl
  rw [cap] at obj
  obtain ⟨i,j,sites⟩ := Query.positions c p f t B.b
  let X := traffic H t.2.1.val (8*s)
  have all (w : H.E) (hw : w ∈ X) : Query.Early L.path i s w ∨ Query.Later L.path j s w :=
    Query.entries L.lane U L.ok sites hs hw
  have pay (w) (hw : w ∈ X) : Query.Payment H w := by
    rcases all w hw with (h|⟨_,_,h⟩)|⟨h,_⟩ <;> exact h.1
  change H.X.MbObj X z _ at obj
  by_cases done : ∀ e ∈ X, Query.Early L.path i s e
  · obtain ⟨size,one⟩ := Query.bounds done
    exact initial send obj loc pay size one
  push Not at done
  obtain ⟨w,hw,late⟩ := done
  obtain ⟨charge,a,n,raw,step,po⟩ := (all w hw).resolve_left late
  have first : ∀ e ∈ X.erase w, Query.Early L.path i s e := by
    intro e he
    obtain ⟨ne,he⟩ := Finset.mem_erase.mp he
    exact (all e he).resolve_right fun h => ne (h.1.unique charge)
  obtain ⟨size,one⟩ := Query.bounds first
  have arr : ∀ w ∈ X, H.X.Reads w ∧ H.X.Writes w ∧ ¬H.X.IsInit w ∧
      H.X.SameFp w z ∧ Query.Payment H w := by
    intro w hw
    obtain ⟨rd,wr,fp⟩ := (traffic_iff.mp hw).reading
    exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,fp,loc],pay _ hw⟩
  have there : H.X.SameFp a z := fun _ => by rw [In,In,W15.shared_fp step,loc]
  have mem : e ∈ X := traffic_iff.mpr send
  rw [←Finset.insert_erase hw] at obj arr mem
  refine tx_valid (rearm obj arr size one charge.2.1 step there po) send mem ?_
  intro pos
  have same : e=w := by split at pos <;> first | assumption | omega
  subst e
  exact ⟨if_pos rfl,fun _ _ ne => if_neg ne,_,_,_,_,_,step,there,po⟩

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.active_query
