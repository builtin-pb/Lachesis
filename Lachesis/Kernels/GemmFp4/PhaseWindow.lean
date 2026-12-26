import Kernels.GemmFp4.UpdateAt
import Kernels.GemmFp4.Ring.Window

/-! # Every mbarrier update after phase zero follows a successful query of its phase -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ} {m : Nat} {r : StepOut Loc}

private theorem mapR_update {A B : Type} {p : Perf} {ls : List Loc} {o : Op A p} {f : A → B} :
    UpdateAt ls (o.mapR f) ↔ UpdateAt ls o := by
  cases o with
  | rmw _ u _ _ => cases u <;> rfl
  | _ => rfl

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)

include a h hr hx ad

theorem record_cases (P : StepOut Loc → Prop) (silent : P ⟨[],[]⟩)
    (act : ∀ {p : Spot} {s z : Flow.State}, Made t (wins ℓ t) p →
      Flow.Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z → r.fails = false → P r)
    (row : (runs t)[m]? = some r) : P r := by
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have ans := (checked_prefix a h hr.issued (Window.full hx) ad t ⟨[],List.append_nil _⟩ le_rfl x).1
  have longer : m < (tape t (wins ℓ t)).length :=
    lt.trans_le (thread_checked h a t _ x ans).1
  have slot := List.getElem?_eq_getElem longer
  have good := (slot_steps h a t (wins ℓ t) x ans _ lt.le _ slot).2 lt
  obtain ⟨r',row',v,ok,_⟩ := good
  obtain rfl := Option.some.inj (row'.symm.trans row)
  have at_ := (follows h a t (wins ℓ t) x).1 _ _ slot fun j before b hit => by
    rw [Nat.zero_add]
    exact (slot_steps h a t (wins ℓ t) x ans _ (before.trans lt).le _ hit).2 (before.trans lt)
  rw [Nat.zero_add] at at_
  by_cases op : (tape t (wins ℓ t))[m].op.isSome
  · exact act ⟨_,List.mem_of_getElem? slot,op,rfl⟩ (did_call h a (List.mem_of_getElem? slot) op at_ v) ok
  have quiet := at_.2
  simp only [Option.not_isSome_iff_eq_none] at op
  simp only [op] at quiet
  rw [quiet.2 _ _ v]; exact silent

theorem record_updates (row : (runs t)[m]? = some r) : Updates r :=
  record_cases a h hr hx ad Updates (by simp [Updates]) (fun made run ok => updates h made run ok) row

theorem access_update {e : E} {x : Σ p, Op E p} (act : X.acc? e = some x) :
    UpdateAt (X.fp e) x.2 := by
  obtain ⟨name,_,_,named,_⟩ := id hx
  cases ev : X.ev e with
  | init => simp [acc?,ev] at act
  | own t q k y =>
    obtain ⟨i,j,rfl,_,here⟩ := Prog.own_name named ev
    obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp here
    cases y with
    | acc b =>
      obtain ⟨st,outer,inner⟩ := Option.bind_eq_some_iff.mp hit
      simp only [acc?,ev,Option.some.injEq] at act
      subst x
      rw [Exec.fp,ev]
      exact mapR_update.mpr ((record_updates a h hr hx ad row).1 st
        (List.mem_of_getElem? outer) b (List.mem_of_getElem? inner))
    | _ => simp [acc?,ev] at act
  | unit i b =>
    obtain ⟨t,m,k,j,r,b',_,row,hit,_,hb⟩ := Prog.unit_name named ev
    obtain ⟨us,outer,inner⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Access.mk.injEq] at hb
    simp only [acc?,ev,Option.some.injEq] at act
    subst x
    rw [Exec.fp,ev]
    change UpdateAt b.fp b.op
    rw [← mapR_update (f := name),hb.1,hb.2,mapR_update]
    exact (record_updates a h hr hx ad row).2 us (List.mem_of_getElem? outer) b' (List.mem_of_getElem? inner)

theorem no_unwaited : ¬X.UnwaitedPhase := by
  obtain ⟨name,inj,_,named,_⟩ := id hx
  have rules := (Window.full hx).rules a h hr ad named inj (fun _ => le_rfl)
  apply rules.no_window ad
  intro e mb
  have wr : X.Writes e ∧ X.obj e ∧ ∃ u o, o < 104 ∧ X.In e (octet u o) := by
    unfold Exec.mbUpdate Exec.upd? at mb
    split at mb
    · rename_i he
      have low := access_update a h hr hx ad he
      rcases mb with ⟨_,_,eq⟩|eq <;> cases eq
      all_goals exact ⟨by unfold Exec.Writes; split; trivial; rw [he]; rfl,by rw [Exec.obj,he]; rfl,low⟩
    rcases mb with ⟨_,_,eq⟩|eq <;> cases eq
  obtain ⟨wr,obj,u,o,lo,mem⟩ := wr
  have ni : ¬X.IsInit e := by rintro ⟨_,_,ev⟩; simp [Exec.obj,acc?,ev] at obj
  rcases (Window.full hx).written a h hr ad named lo ni wr mem with ⟨no,_⟩|⟨w,_,arr⟩
  · rw [no] at obj; cases obj
  exact ⟨_,arr⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.no_unwaited
