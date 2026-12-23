import Proofs.Snapshot.Fp4Gemm.StallHead
import Proofs.Snapshot.Fp4Gemm.HandlePast

/-! # The plain stores past the gate lie in the staging area

An instruction's own writes are steps of objects, but for a store's, an initialization's and the address the allocation stores.
Past the gate the last two do not occur, and a store's address is the staging area's in every world. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

/-- An event that is no plain write. -/
def fits {L : Type} : Ev L → Bool
  | .acc a => !a.op.writes || a.op.obj
  | _ => true

/-- A record's own writes are steps of objects. -/
def Bound {L : Type} (st : List (List (Ev L))) : Prop := ∀ g ∈ st, ∀ x ∈ g, fits x = true

section
variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {i : Instr Nat}

theorem Bound.append {a b : List (List (Ev L))} (ha : Bound a) (hb : Bound b) : Bound (a ++ b) := fun g hg =>
  (List.mem_append.mp hg).elim (ha g) (hb g)

theorem Bound.sync {x : Nat} {ord : Bool} {mt : Meet} : Bound (syncEvs e s x ord mt) := by
  simp [Bound,syncEvs,fits,meetEv,Op.writes,Op.obj,Upd.obj]

private theorem met {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {t : Option State}
    (h : meetStep e s i x ord mt rest t ok = some (r,z)) (b : Bound rest) : Bound r.own := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h
  · exact Bound.sync.append b
  · simp [Bound,meetEv,fits]

private theorem tc {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (h : tcStep e s i x mt rest after = some (r,z)) (b : ∀ l, rest () = some l → Bound l) (a : Bound after) : Bound r.own := by
  obtain ⟨l,hl,⟨_,rfl,_⟩ | ⟨_,rfl,_⟩⟩ := tcStep_cases h
  · refine Bound.sync.append (Bound.append ?_ a)
    split at hl
    · exact b l hl
    · cases hl; exact fun _ h => by cases h
  · simp [Bound,meetEv,fits]

private theorem peers {la : L} {blk : Bool} {o : Cond} {w : Val} : Bound (e.peerWait la blk o w) := by
  unfold Env.peerWait
  split <;> simp [Bound,fits,Op.writes]

/-- Instructions whose own writes are plain. -/
def stores : Instr Nat → Bool | .st .. | .mbInit .. | .alloc .. => true | _ => false

set_option maxHeartbeats 2000000 in
theorem bound (known : Static.plain i) (no : stores i = false) (run : Took e s i r z) : Bound r.own := by
  have silent : Bound ([] : List (List (Ev L))) := fun _ h => by cases h
  have issues {A : Type} {us : List A} {k : AsyncOp} : Bound [us.map fun _ => (.issue k : Ev L)] := by simp [Bound,fits]
  unfold Static.plain at known
  rw [Bool.or_eq_true] at known
  obtain ⟨c,h⟩ := run
  rcases known with known | known
  swap
  · split at known <;> try cases known
    all_goals
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      cases_type* And Exists
      subst_vars
      first | exact silent | exact issues
  revert known no
  fun_cases uses i <;> intro known no <;> (try cases known; done) <;> (try cases no; done)
  all_goals
    simp only [Instr.step,loadStep,iter,runBody,tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  all_goals try cases_type* And Exists
  all_goals try subst_vars
  all_goals first
    | exact silent
    | exact issues
    | (simp [Bound,fits,Op.writes,Op.obj,Upd.obj]; done)
    | exact Bound.append (a := [_]) (by simp [Bound,fits]) (met ‹_› silent)
    | exact met ‹_› (by simp [Bound,barEvs,fits,Op.writes,Op.obj,Upd.obj])
    | exact tc ‹_› (fun l hl => by simp [Option.bind_eq_some_iff] at hl; cases_type* And Exists; subst_vars; simp [Bound,fits,Op.writes,Op.obj,Upd.obj]) peers
    | exact tc ‹_› (fun l hl => by cases hl; simp [Bound,fits,Op.writes,Op.obj,Upd.obj]) peers
    | (rename_i h
       split at h <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h <;> cases_type* And Exists <;> subst_vars <;>
         exact silent)
end

/-- **Past its gate a thread's plain stores lie in the staging area.** -/
theorem strays {ℓ : KLaunch} (h : Host ℓ) : Strays ℓ := by
  intro runs E G v win t g m c hc spot told le e l pos thread obj writes at_
  obtain ⟨t',k,st,x,ev⟩ := thread
  obtain ⟨m',j,rfl,name,occ⟩ := Prog.own_name v.index.atName ev
  rw [name] at pos
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
  obtain ⟨r,row,inside⟩ := Option.bind_eq_some_iff.mp occ
  obtain ⟨q,hq,hj⟩ := Option.bind_eq_some_iff.mp inside
  cases x <;> simp only [Exec.Writes,ev,Exec.acc?,Option.any,reduceCtorEq] at writes
  rename_i a
  rw [Warp.writes_mapR] at writes
  have mem : l ∈ a.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using at_
  have hit : Touch r l true := .own (List.mem_of_getElem? hq) (List.mem_of_getElem? hj) mem writes
  obtain ⟨b,i,site,_,run⟩ := hit.issued ((v.run t').step row)
  have plain := List.all_eq_true.mp plain_lines _ (List.mem_of_getElem? (show program.body[_]? = some (b,i) from site))
  have store : stores i = true := by
    by_contra no
    have := bound plain (by simpa using no) run _ (List.mem_of_getElem? hq) _ (List.mem_of_getElem? hj)
    simp only [fits,writes,Bool.not_true,Bool.false_or] at this
    refine obj ?_
    rw [Exec.obj,Exec.acc?,ev]
    cases a with
    | mk fp op => cases op with
      | rmw => simpa [Op.mapR,Op.obj] using this
      | read => cases writes
      | _ => simp [Op.obj] at this
  obtain ⟨b',i',site',act⟩ := h.beyond (v.run t') (v.start t') hc spot told le (List.getElem?_eq_some_iff.mp row).1
  cases (show program.body[_]? = some (b,i) from site).symm.trans site'
  have loud : mute i = false ∧ calm i = false := by
    unfold stores at store; split at store <;> first | exact ⟨rfl,rfl⟩ | cases store
  split at act
  · rw [loud.2] at act; cases act
  obtain ⟨w,a',len,q',o,u,aim,val,names,cl,area⟩ := act.resolve_left (by simp [loud.1])
  have own : w = .sp .shared := by
    unfold stores at store
    split at store <;> first | (cases store; done) | (unfold aims at aim; split at aim <;> first | (cases aim; rfl) | contradiction)
  subst own
  cases names
  obtain ⟨_,m,same⟩ := h.struck aim val .own (clear_fits cl) run hit
  obtain rfl := same rfl
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp m
  have := area rfl
  exact ⟨_,by omega,by omega,rfl⟩

end Lachesis.Fp4
