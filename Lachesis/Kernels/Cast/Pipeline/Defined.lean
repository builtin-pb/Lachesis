import Kernels.Cast.Pipeline.Bars
import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Later

/-! # No rendezvous of scripted threads fails

The threads of a warp make their rendezvous at the same lines, each once and in the order of the text, so the lanes of
an instance are at one line. What a shuffle or a `bar.sync` asks beside is that the lanes it reads have come, as they
have in any execution that lets the lane past its wait. -/

namespace Lachesis.Pipeline
open Front Flow Exec Warp

/-- The act may keep its thread waiting. -/
def Act.waits {X : Type} : Act X → Bool
  | bar | shuffle .. | wait _ => true
  | _ => false

theorem Act.Record.free {L : Type} {e : Env Nat L} {s : State} {y : Nat} {r : StepOut L} {a : Act Nat} (h : a.Record e s y r)
    (go : a.waits = false) : ∀ st ∈ r.own, ∀ c, Ev.acc c ∈ st → c.op.blocks = false := by
  cases a <;> simp only [Act.Record] at h
  case bar | shuffle | wait => cases go
  all_goals
    try cases_type* And Exists
    subst_vars
    simp [tileRec,storeRec,Op.blocks]

/-- The lines at which a script meets the thread's warp. -/
def meetings (w : Script Term) : List Nat := (w.filter (·.2.meets)).map Prod.fst

variable {ℓ : KLaunch} {d : KDecoded} {runs issued : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

namespace Story
variable (S : Story ℓ d runs) {t : Thread ℓ} {i : Nat} {r : StepOut Loc} {o : Offer} {ins : Offers} {l : Loc}

/-- A thread's rendezvous is at a line of its script, and its count is of those below. -/
theorem meets (live : (S.tape t).Live i) (row : (runs t)[i]? = some r) (m : MeetR r l o ins) :
    ((S.tape t).st i).pc ∈ meetings (S.w t) ∧ o.site = ((S.tape t).st i).pc ∧
      l = .meet t.1 (t.2/32) full ((meetings (S.w t)).filter (· < ((S.tape t).st i).pc)).length := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨g,z,site,facts⟩ := stepFacts ((S.tape t).step row)
  obtain ⟨mask,on,word,line,-⟩ := facts.meet _ _ _ m
  have full_mask : z.mask = some (.imm full) := by
    have pl : plain z := List.all_eq_true.mp S.lines _ (List.mem_of_getElem? site)
    unfold plain at pl
    split at pl
    · rfl
    · cases mask
    · obtain rfl := beq_iff_eq.mp pl; rfl
    · unfold Instr.quiet at pl; split at pl <;> simp_all only [Bool.false_eq_true,Option.isNone_iff_eq_none,Option.isSome_none]
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt live
  have am : a.meets = true := by
    have := (at_.clock lt).symm.trans facts.meets
    cases h : a.meets with
    | true => rfl
    | false => simp [h,on,mask] at this
  refine ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem.resolve_left (by rintro rfl; cases am),am⟩,rfl⟩,line,?_⟩
  rw [word,maskAt_full full_mask,(S.follows t).clock live,env_meet]
  simp only [meetings,List.filter_map,List.length_map,List.filter_filter,Function.comp_def,Bool.and_comm]

/-- **No rendezvous fails** in runs whose instances hold their own records alone. The runs may be the beginnings of the
records issued in an execution that goes on past a failure. -/
theorem clean (whole : ℓ.nthreads % 32 = 0) (hd : Warp.Apart ℓ d)
    (live : ∀ t i, i < (runs t).length → (S.tape t).Live i)
    (one : ∀ t u : Thread ℓ, t.1 = u.1 → t.2.val/32 = u.2.val/32 → meetings (S.w t) = meetings (S.w u))
    (sub : ∀ t, runs t <+: issued t) (later : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t))
    (met : (ℓ.prog d).Met issued) (hx : (ℓ.prog d).Executes issued G) (ad : G.Admitted)
    (own : ∀ i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ u i' k' j' y ins',
      ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length) :
    ∀ r ∈ runs t, r.fails = false := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  by_contra bad
  rw [Bool.not_eq_false] at bad
  have row := List.getElem?_eq_getElem hi
  have step := (S.tape t).step row
  obtain ⟨g,z,site,-⟩ := stepFacts step
  obtain ⟨-,x,mt,-,why⟩ := fault_cause site (List.all_eq_true.mp S.lines _ (List.mem_of_getElem? site)) step bad
  have m : ((runs t)[i].own[0]?).bind (·[0]?) = some (.meet (((ℓ.prog d).env t).meet full ((S.tape t).st i).meets) ⟨((S.tape t).st i).pc,x⟩ mt.ins) := by
    rcases why with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> rfl
  obtain ⟨here,-,word⟩ := S.meets (live t i hi) row ⟨0,0,m⟩
  rw [word] at m
  have ev := show ownAt runs t i 0 0 = some (.meet _ ⟨_,x⟩ mt.ins) by rw [ownAt,row]; exact m
  have ev' := (ownAt_prefix sub).1 ev
  rcases why with ⟨-,q,o,hq,off⟩|⟨all,q,hq⟩
  · obtain ⟨u,i',k',j',y,at_,-⟩ := (met _ _ _ _ _ _ _ ev' q o).mp hq
    obtain ⟨r',row',at_⟩ := Option.bind_eq_some_iff.mp ((ownAt_prefix sub).2 (own _ _ _ _ _ _ ev _ _ _ _ _ _ at_) at_)
    obtain ⟨there,line,word'⟩ := S.meets (live u i' (List.getElem?_eq_some_iff.mp row').1) row' ⟨_,_,at_⟩
    obtain ⟨hc,hw,-,count⟩ := Loc.meet.inj word'
    have same : meetings (S.w t) = meetings (S.w u) := one t u (Fin.ext hc) hw
    rw [← same] at there count
    have pc := rank_inj ((List.Pairwise.filter _ (S.follows t).up).map _ fun _ _ h => h) here there count
    obtain ⟨g',z',site',facts⟩ := stepFacts ((S.tape u).step row')
    obtain ⟨-,-,-,-,arg,-⟩ := facts.meet _ _ _ ⟨_,_,at_⟩
    rw [env_code,← pc] at site'
    cases site.symm.trans site'
    obtain ⟨rfl,ne⟩ := off (line.trans pc.symm)
    exact ne (Option.some.inj (arg rfl)).symm
  · have wait : ((runs t)[i].own[1]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog d).env t).meet full ((S.tape t).st i).meets],.read .weak
        (.wait (.reached (((ℓ.prog d).env t).peers full))) (mt.own 1)⟩) := by rw [all]; rfl
    rw [word] at wait
    obtain ⟨b,hb⟩ := hx.own_event ((ownAt_prefix sub).1 (show ownAt runs t i 1 0 = some _ by rw [ownAt,row]; exact wait))
    have := instance_full hd later met hx.upTo (covered hx) ad ev' hb q (by
      rw [lane_launched]; have := t.2.isLt; omega) (full_names q)
    rw [hq] at this
    cases this

#print axioms clean
end Story
end Lachesis.Pipeline
