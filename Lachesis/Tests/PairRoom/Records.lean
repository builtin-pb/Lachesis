import Tests.PairRoom.Layout
import Tests.PairRoom.Paths

/-!
# The cluster barrier and allocator accesses of the four threads

Keep just the arrivals, waits and allocator writes, each at its
position in the record. A grant of the even CTA updates the pair's word
once, at stage two, and so does each CTA's free.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

set_option maxHeartbeats 800000

/-- Only writes count on the allocators. A free can also wait there for its peer. -/
def watch : Ev Loc → Bool
  | .acc a => a.fp.any fun l => match l with
    | .cround .. => true
    | .alloc .. => a.op.writes
    | _ => false
  | _ => false

def watched (r : StepOut Loc) := (positions [r]).filter fun p => watch p.2.2.2

def arrives (n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.cround 0 n],.rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none v⟩

def waits (n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[.cround 0 n],.read (.strong .acquire .cluster) (.wait (.reached 4)) v⟩

/-- The pair's allocators. -/
abbrev word : Loc := .alloc 0 2

def grant (b : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[word],.rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩

def free (c a : Nat) (v : Val) : Ev Loc :=
  .acc ⟨[word],.rmw .weak (.dealloc c a 8) none v⟩

def Events (t : Fin 4) (n : Nat) (r : StepOut Loc) : Line → Prop
  | .arrive => ∃ v, watched r = [(0,2,0,arrives n v)]
  | .wait => ∃ v, watched r = [(0,2,0,waits n v)]
  | .alloc _ => if t.val/2 = 0 then ∃ b v, ((Cond.room 8).eval v = some true → v.fits b 8) ∧ watched r = [(0,2,0,grant b v)]
    else watched r = []
  | .free a => ∃ v, watched r = [(0,2,0,free (t.val / 2) a v)]
  | .exit => watched r = []

def CleanRecord (test : Sample) (r : StepOut Loc) : Prop := r.unit = [] ∧ ∀ x ∈ r.own.flatten, Regular test x.fp

private def Record (test : Sample) (t : Fin 4) (s : TState Reg) (l : Line) (r : StepOut Loc) :=
  CleanRecord test r ∧ (Rejected (test.core.env t) s r ∨ r.fails = false ∧ Events t (s.clu / 2) r l)

private theorem clear {xs : List Loc} (hx : Data test xs) (op : Op Empty .thread) :
    watch (.acc ⟨xs,op⟩) = false := by
  rw [watch,List.any_eq_false]
  intro x h
  have he := hx.2 x h
  cases x <;> first | exact Bool.false_ne_true | exact (he rfl).elim

variable {t : Fin 4} {s z : TState Reg} {l : Line} {r : StepOut Loc}

private theorem rejected (h : Rejected (test.core.env t) s r) : Record test t s l r :=
  ⟨by obtain ⟨_,_,_,rfl⟩ := h; simp [CleanRecord,meetEv,Ev.fp,single,empty],.inl h⟩

private theorem size (test : Sample) : ∀ u : Fin 4, (test.core.env u).cluSize = 4 := by cases test <;> native_decide

private theorem request_step {a} (ck : Checked test t (.alloc a))
    {told : Told} {pick : Pick}
    (h : Instr.step (test.core.env t) s told pick (.alloc (.shared a) (.imm 256)) = some (r,z)) :
    Record test t s (.alloc a) r := by
  have ⟨_,hm,_,ha,hp⟩ := layout test t
  have ⟨rank,side⟩ := side_all test t
  simp only [Instr.step,TState.val,show nUnits 256 = some 8 by decide,ha,side,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
  obtain ⟨dst,hby,ss,hss,h⟩ := h
  have data := ck _ rfl dst hby
  obtain ⟨rs,hrs,h⟩ := tcStep_cases h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨bad,rfl,rfl⟩
  case inr => exact rejected ⟨_,_,bad,rfl⟩
  rcases (show t.val / 2 = 0 ∨ t.val / 2 = 1 by omega) with even | odd
  · rw [even] at hp rank side
    simp only [Env.sides,hp,rank,side,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
      List.map_cons,List.map_nil,Nat.zero_mod,beq_self_eq_true,↓reduceIte] at hss
    subst hss
    simp only [even,leads_all,↓reduceIte,Nat.reduceBEq,Bool.false_eq_true,Option.bind_eq_some_iff,
      Option.guard_eq_some'] at hrs
    obtain ⟨_,fits,cs,hcs,hrs⟩ := hrs
    have cells : Data test cs.flatten := by
      simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,mapM_some_self] at hcs
      obtain ⟨xs,⟨ls,hl,rfl⟩,_,⟨ys,⟨bs,hb,hy⟩,_,rfl,rfl⟩,rfl⟩ := hcs
      obtain rfl := Option.some.inj (hl.symm.trans hb)
      simpa using paired_span even hl hy
    simp only [Option.pure_def,Option.some.injEq] at hrs
    subst rs
    refine ⟨?_,.inr ⟨?_,?_⟩⟩
    · by_cases blk : pick.num 1 = 0 <;> simp [CleanRecord,hp,blk,syncEvs,meetEv,Ev.fp,single,cells.1,data.1]
    · by_cases blk : pick.num 1 = 0 <;> simp [StepOut.fails,hp,blk,syncEvs,meetEv]
    · rw [Events,ite_eq_left even]
      refine ⟨pick.num 0,told.own 2,fits,?_⟩
      by_cases blk : pick.num 1 = 0 <;> simp [watched,blk,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,hp,grant,
        List.filter_cons,clear cells,clear data,pairOf] <;> simp [watch,Op.writes]
  · simp only [odd,leads_all,↓reduceIte,Nat.reduceBEq,Option.pure_def,Option.some.injEq] at hrs
    subst rs
    refine ⟨?_,.inr ⟨?_,?_⟩⟩
    · simp [CleanRecord,hp,syncEvs,meetEv,Ev.fp,single,data.1]
    · simp [StepOut.fails,hp,syncEvs,meetEv]
    · rw [Events,ite_eq_right (by omega)]
      simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,hp,
        List.filter_cons,clear data,pairOf]; simp [watch,Op.writes]

private theorem release {a} {told : Told} {pick : Pick}
    (h : Instr.step (test.core.env t) s told pick (.dealloc (.imm a) (.imm 256)) = some (r,z)) :
    Record test t s (.free a) r := by
  have ⟨_,hm,_,ha,hp⟩ := layout test t
  simp only [Instr.step,TState.val,show nUnits 256 = some 8 by decide,ha,(side_all test t).2,
    Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨rs,hrs,h⟩ := tcStep_cases h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨bad,rfl,rfl⟩
  case inr => exact rejected ⟨_,_,bad,rfl⟩
  simp only [leads_all,↓reduceIte,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hrs
  obtain ⟨cs,hcs,rfl⟩ := hrs
  have cells := unpaired_span hcs
  refine ⟨?_,.inr ⟨?_,told.own 2,?_⟩⟩ <;> cases blk : pick.num 0 != 0
  all_goals simp [CleanRecord,StepOut.fails,watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,hm,free,Ev.fp,single,
    cells.1,List.filter_cons,clear cells,Env.peerWait,hp]
  all_goals simp [watch,Op.writes]

private theorem record (ck : Checked test t l) {told : Told} {pick : Pick}
    (h : Instr.step (test.core.env t) s told pick l.instr = some (r,z)) : Record test t s l r := by
  cases l with
  | alloc => exact request_step ck h
  | free => exact release h
  | exit =>
    cases Option.some.inj h
    simp [Record,CleanRecord,Events,Ev.fp,empty,StepOut.fails,watched,positions,posFrom,List.zipIdx_cons,watch]
  | arrive | wait =>
    simp only [Line.instr,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h'⟩ := h
    rcases meetStep_cases h' with ⟨_,rfl,rfl⟩ | ⟨bad,rfl,rfl⟩
    · refine ⟨by simp [CleanRecord,syncEvs,meetEv,Ev.fp,single],.inr ⟨by simp [StepOut.fails,syncEvs,meetEv],told.own 2,?_⟩⟩
      simp [watched,positions,posFrom,List.zipIdx_cons,syncEvs,meetEv,(layout test t).2.1,
        (layout test t).2.2.1,arrives,waits,size,watch,Op.writes]
    · exact rejected ⟨_,_,by rw [(Bool.and_true _).symm.trans bad]; rfl,rfl⟩

theorem clean_record (hv : Valid (test.core.env t) s r z) : CleanRecord test r := by
  unfold Valid at hv
  split at hv
  · rename_i _ _ line
    obtain ⟨l,eq,ck⟩ := checked (List.mem_of_getElem? line)
    cases eq
    obtain ⟨_,_,h⟩ := hv
    rw [step_unguarded] at h
    exact (record ck h).1
  · exact hv.elim

private theorem kept {runs : Fin 4 → List (StepOut Loc)} (hr : test.core.Runs runs) {i}
    (at_ : (runs t)[i]? = some r) (line : (test.script t)[i]? = some l) :
    r.fails = false ∧ Events t ((before test t i).clu / 2) r l := by
  obtain ⟨s,hs⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run hs
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have code := code_at test t line
  rw [← (prefix_pc hr x lt).2] at code
  have ck : Checked test t l := by
    obtain ⟨l',eq,ck⟩ := checked (List.mem_of_getElem? code)
    cases l <;> cases l' <;> simp [Line.instr] at eq <;> first | exact ck | subst_vars; exact ck
  obtain ⟨_,_,h⟩ := valid_line code (x.step at_)
  rw [← (path hr x lt.le).2]
  exact (record ck h).2.resolve_left (accepted hr at_)

theorem events {runs : Fin 4 → List (StepOut Loc)} (hr : test.core.Runs runs) {i}
    (at_ : (runs t)[i]? = some r) (line : (test.script t)[i]? = some l) :
    Events t ((before test t i).clu / 2) r l := (kept hr at_ line).2

/-- Every warp has one lane, so a meeting holds its own offer alone: `Met` of records holds of their prefixes. -/
private theorem met_prefix {runs issued : Fin 4 → List (StepOut Loc)} (hm : test.core.Met issued)
    (pre : ∀ t, ∃ tail, issued t = runs t ++ tail) : test.core.Met runs := by
  have lanes : ∀ u : Fin 4, (test.core.env u).lane = 0 := by cases test <;> native_decide
  have own {t i k j x} (h : ownAt runs t i k j = some x) : ownAt issued t i k j = some x := by
    obtain ⟨_,e⟩ := pre t
    cases hr : (runs t)[i]? with
    | none => simp [ownAt,hr] at h
    | some r =>
      simp only [ownAt,hr,Option.bind_some] at h
      simp [ownAt,e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1,hr,h]
  intro t i k j l x ins at_ q o
  constructor
  · intro h
    obtain ⟨u,_,_,_,_,_,eq⟩ := (hm _ _ _ _ _ _ _ (own at_) q o).1 h
    obtain rfl := (lanes u).symm.trans eq
    have here : ins 0 = some x := (hm _ _ _ _ _ _ _ (own at_) 0 x).2 ⟨t,i,k,j,ins,own at_,lanes t⟩
    cases Option.some.inj (h.symm.trans here)
    exact ⟨t,i,k,j,ins,at_,lanes t⟩
  · rintro ⟨u,_,_,_,_,hy,hu⟩
    exact (hm _ _ _ _ _ _ _ (own at_) q o).2 ⟨u,_,_,_,_,own hy,hu⟩

theorem defined (test : Sample) : ¬test.core.Undefined := by
  intro bad
  obtain ⟨runs,⟨t,s,run,halt⟩,issued,hb,⟨_,hm,hs⟩,-⟩ := bad.first
  have pre (u) : ∃ tail, issued u = runs u ++ tail := let ⟨_,tail,_,e,_⟩ := hb u; ⟨tail,e⟩
  have take : (fun u => (issued u).take (runs u).length) = runs := by
    funext u; obtain ⟨_,e⟩ := pre u; simp [e]
  have hr : test.core.Runs runs :=
    ⟨fun u => let ⟨s,_,r,_⟩ := hb u; ⟨s,r⟩,met_prefix hm pre,take ▸ Prog.scheduled_take hs _⟩
  obtain ⟨x,rfl⟩ := Flow.of_run run
  obtain ⟨open_,stuck⟩ | ⟨r,mem,fails⟩ := halt
  · have lt := lt_of_le_of_ne (path hr x le_rfl).1 ((remaining hr run).not.mp open_)
    have line := List.getElem?_eq_getElem lt
    obtain ⟨pc,_,⟨⟨r,z⟩,hs⟩,_⟩ := at_line line
    apply stuck r z
    rw [(path hr x le_rfl).2,Valid,pc,code_at test t line]
    exact ⟨_,_,hs⟩
  · obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    have lt := (prefix_pc hr x (List.getElem?_eq_some_iff.mp at_).1).1
    cases (kept hr at_ (List.getElem?_eq_getElem lt)).1.symm.trans fails

#print axioms defined

end Lachesis.PairRoom.Sample
