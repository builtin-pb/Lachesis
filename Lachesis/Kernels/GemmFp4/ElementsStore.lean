import Kernels.GemmFp4.ElementsArithmetic

/-! # Which four words each lane stores -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp Exec Stage
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {c V : Nat}
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x w : E} {o o' : AsyncOp} {r r' : StepOut Loc}


section
set_option maxRecDepth 100000
/-- The loads of `alpha` and of a strip are calls. -/
theorem _root_.Lachesis.GemmFp4.Role.Ok.loading {r : Role} (ok : r.Ok) :
    (r.legs.logs.all fun l => l.log.all fun a => !([157,734].contains a.pc) || a.op.isSome) = true := by
  by_roles ok
end


private theorem stored_at {env : Env Reg Loc} {s z : State} {addr : Nat}
    {where_ : Nat → List Loc} {f : Nat → Nat}
    (at_ : env.elems (.sp .shared) 4 4 addr = some ((List.range 4).map where_))
    (run : Took env s (.st .weak (.sp .shared) 4 (.imm addr) ((List.range 4).map fun j => .imm (f j))) r z)
    (hi : i < 4) :
    (r.own[0]?).bind (·[i]?) = some (.acc ⟨where_ i,.write .weak (f i % 2^32)⟩) := by
  obtain ⟨_,_,step⟩ := run
  have args : ((List.range 4).map fun j => Src.imm (f j)).mapM (s.val env) =
      some ((List.range 4).map f) := by simp [List.range_succ,List.mapM_cons,TState.val]
  simp only [Instr.step,TState.val,List.length_map,List.length_range,at_,args,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨rfl,_⟩ := step
  interval_cases i <;> rfl

variable {X : Flow.Tape ((ℓ.prog text.program).env t) (runs t)}
  (trace : ∀ (m : Nat) (c : Slot), (tape t (wins ℓ t))[m]? = some c →
    c.At ((ℓ.prog text.program).env t) (X.st m) ∧ c.Good X m)

include adm h trace
theorem Passed.did (a : Passed t p m) (line : p.pc ∈ [157,734]) :
    ∃ r, Did runs t p m r ∧ Took ((ℓ.prog text.program).env t) (X.st m) (callAt t p (data (X.st m))) r (X.st (m+1)) := by
  obtain ⟨c,hc,rfl⟩ := a
  have op : c.op.isSome := by
    obtain ⟨l,place,S,b,hb,_,_,_,rfl⟩ := tape_slot (List.mem_of_getElem? hc)
    obtain ⟨eq,_,_,_,_,hl⟩ := S.one b.pc
    have := List.all_eq_true.mp (List.all_eq_true.mp (Contract.kind_role t (wins ℓ t)).loading l hl) b hb
    simp only [Entry.slot,eq] at line
    rw [List.contains_iff_mem.mpr line] at this
    exact this
  obtain ⟨site,r,row,valid,_⟩ := trace m c hc
  have took := did_call h adm (List.mem_of_getElem? hc) op site valid
  exact ⟨r,⟨row,⟨c,hc,op,rfl⟩,_,_,took⟩,took⟩

include key total
/-- **The word a store puts** is its register's. -/
theorem stored_word (D : Did runs t (strips V q) m r) (hq : rows[c]? = some q) (hi : i < 4) :
    ∃ w, Stage.Kept G runs nm t V c i m w ∧ (∃ x, G.ev w = .own t (t,m) 0 x) ∧ G.wv w = .num (data (X.st m) (halved (4*c+i) + 2) % 2^32) := by
  obtain ⟨V',hV,e,low,_⟩ := (made_out (p := strips V q) (List.mem_append_left _ (List.mem_of_getElem? hq))).mp D.made
  obtain rfl := (strips_inj e).1
  have lane := low_warp h low
  have hc : c < 4 := (List.getElem?_eq_some_iff.mp hq).1
  have call : ∀ x, callAt t (strips V q) x = keep (rank t) t.2.val (V % 8 % 4) c ((List.range 4).map fun i => halved (4*c+i) + 2) x := by
    interval_cases c <;> cases Option.some.inj hq <;> exact fun _ => rfl
  obtain ⟨b,hb,op,spot⟩ := D.slot
  obtain ⟨site,_,row,valid,_⟩ := trace m b hb
  obtain rfl := Option.some.inj (row.symm.trans D.row)
  have run := did_call h adm (List.mem_of_getElem? hb) op site valid
  rw [spot,call,show V % 8 % 4 = V % 4 by omega] at run
  have small := rowAt_in (V := V) hc lane
  have at_ := h.elems (t := t) (w := 4) (m := 4) (o := rowAt V t.2.val c) .own
    (by decide) (by unfold stagedAt at small; omega) (by decide) small.2.2
  unfold keep at run
  rw [List.map_map] at run
  simp only [Nat.mul_comm _ 4] at at_
  have hit := stored_at (f := fun j => data (X.st m) (halved (4*c+j) + 2)) at_ run hi
  obtain ⟨w,name,ev⟩ := D.own key total (k := 0) (j := i) (x := .acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak (data (X.st m) (halved (4*c+i) + 2) % 2^32)⟩)
    hit
  exact ⟨w,⟨hV,low,hi,⟨_,_,hq,D⟩,name,_,ev⟩,⟨_,ev⟩,by simp [Exec.wv,Exec.acc?,ev,Op.mapR]⟩


end Lachesis.GemmFp4.Elements
