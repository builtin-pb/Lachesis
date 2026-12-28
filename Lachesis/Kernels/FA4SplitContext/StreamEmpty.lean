import Kernels.FA4SplitContext.StreamEmptyStep
import Kernels.FA4SplitContext.StreamSource
import Proofs.Kit.Matrix.Data

/-! # Empty forward accesses in an execution
The unit name of a clipped copy also names its source. With no
bytes to obtain from a write, that read returns a number.
-/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e z : H.E}

namespace Foot

private theorem map {R T : Type} {p : Perf} {op : Op R p} (f : R → T) :
    Marked (op.mapR f) ↔ Marked op := by
  cases op with
  | rmw _ u _ _ => cases u <;> rfl
  | _ => rfl

private theorem marked {op : Σ p, Op H.E p}
    (eq : H.X.acc? e = some op) (upd : H.X.mbUpdate e) : Marked op.2 := by
  obtain ⟨p,op⟩ := op
  cases op <;> simp [mbUpdate,upd?,eq] at upd
  rename_i s u b v
  cases u <;> simp [Marked] at upd ⊢

private theorem clipped {name : H.E → Name S.Thread Location}
    {r : Record} {i n : Nat} {ls : List (Access Location Nat .unit)}
    {op : Op Nat .unit} {b : Access Location H.E .unit}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hr : (H.runs t)[i]? = some r) (hu : r.unit[n]? = some ls)
    (ev : H.X.ev e = .unit z b) (eq : b.op.mapR name = op.mapR (.unit t i n))
    (kind : Clipped ls op) :
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed=false) := by
  obtain ⟨fp,op'⟩ := b
  cases kind with
  | read =>
    cases op' <;> simp [Op.mapR] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨.unit_read ev,by simp [Writes,acc?,ev,Op.writes]⟩
  | write =>
    cases op' <;> simp [Op.mapR] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨.unit_write ev,fun _ => by simp [wv,acc?,ev,Val.owed]⟩
  | @copy j v src =>
    cases op' <;> simp [Op.mapR] at eq
    rename_i a
    obtain ⟨_,⟨fp',op'⟩,see,_,he⟩ := Prog.unit_ev hn eq hr
      (b0:=⟨[],.read .weak (.feed .src) v⟩) (by rw [hu];exact src)
    cases op' <;> simp [Op.mapR] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨m,hm⟩ : ∃ m, H.X.rv a = .num m := by
      refine (H.ok.wf.rv_wf a (by simp [Reads,acc?,see,Op.reads])).number fun w l rf => ?_
      have hit := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
      simp [In,fp_unit see] at hit
    exact ⟨.copy ev,fun _ => by simp [wv,acc?,ev,hm,Val.owed]⟩

private theorem hit {fp : List Location} {x : Nat}
    (eq : H.X.fp e = fp.map (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte)
    (h : ∃ j, atByte x j ∈ fp) : ∃ j, H.X.In e (atByte x j) := by
  obtain ⟨j,hj⟩ := h
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  refine ⟨j,?_⟩
  rw [In,eq]
  exact lone.mem.mpr hj

theorem check (ht : t.1.val=1) (who : H.X.thOf e=some t) (hm : H.X.IsMemOp e) :
    (H.X.mbUpdate e → ∃ j, H.X.In e (atByte t.2.1.val j)) ∧
    (H.X.fp e=[] → H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed=false)) := by
  cases ev : H.X.ev e with
  | init => simp [thOf,ev] at who
  | own u q k y =>
    simp only [thOf,ev,Option.some.injEq] at who
    subst u
    obtain ⟨b,rfl⟩ : ∃ b, y=.acc b := by
      cases y <;> simp [IsMemOp,Reads,Writes,acc?,ev] at hm ⊢
    obtain ⟨i,m,rfl,raw⟩ := H.own ev
    obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp idx
    obtain ⟨non,place⟩ := (shape H ht hr).1 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
    constructor
    · intro upd
      apply hit (fp_own ev)
      apply place
      exact (map (Empty.elim : Empty → H.E)).mp (marked (op:=⟨.thread,b.op.mapR Empty.elim⟩) (by simp [acc?,ev]) upd)
    intro eq
    exact (non (by simpa [fp_own ev,Ev.fp] using eq)).elim
  | unit z b =>
    obtain ⟨u,_,_,_,_,_,mark⟩ := H.issuer ev
    simp only [thOf,ev,mark,Option.some.injEq] at who
    subst u
    obtain ⟨name,_,_,hn,_⟩ := H.graph
    obtain ⟨_,_,_,_,_,⟨fp,op⟩,_,hr,hb,link,eq⟩ := Prog.unit_name hn ev
    obtain ⟨_,_,_,named,_⟩ := Prog.own_name hn mark
    cases named.symm.trans link
    obtain ⟨ls,hu,hj⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨place,nil⟩ := (shape H ht hr).2 ls (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hj)
    simp only [Access.mk.injEq] at eq
    constructor
    · intro upd
      apply hit (fp_unit ev)
      rw [eq.1]
      apply place
      have yes := (map name).mpr (marked (op:=⟨.unit,b.op⟩) (by simp [acc?,ev]) upd)
      change Marked (b.op.mapR name) at yes
      rw [eq.2] at yes
      exact (map _).mp yes
    intro he
    exact clipped hn hr hu ev eq.2 (nil (by simpa [fp_unit ev,eq.1] using he))

end Foot

variable (V : Verification H)
include V in
theorem empty (ht : t.1.val=1) (who : H.X.thOf e=some t) (hm : H.X.IsMemOp e)
    (eq : H.X.fp e=[]) : H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed=false) :=
  (Foot.check ht who hm).2 eq

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.empty
