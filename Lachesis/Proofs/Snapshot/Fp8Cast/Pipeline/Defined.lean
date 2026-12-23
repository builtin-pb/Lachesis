import Proofs.Snapshot.Fp8Cast.Pipeline.Bars
import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Later

/-! # No rendezvous of scripted threads fails

The threads of a warp make their rendezvous at the same lines, each once and in the order of the text, so the lanes of
an instance are at one line. What a shuffle or a `bar.sync` asks beside is that the lanes it reads have come, as they
have in any execution that lets the lane past its wait. -/

namespace Lachesis.Pipeline
open Front Flow Exec Warp

/-- No rendezvous, `bar.sync 0`, or a shuffle by a constant distance. -/
def plain : Instr Nat → Bool
  | .bar (.imm 0) (.imm 0) .sync | .shfl .down _ _ _ (.imm _) (.imm 31) _ => true
  | i => i.mask.isNone

private theorem stray {p : Offer → Bool} {ins : Offers} (no : ins.all p = false) : ∃ q o, ins q = some o ∧ p o = false := by
  obtain ⟨q,-,hq⟩ := List.all_eq_false.mp no
  cases ho : ins q with
  | none => simp [ho] at hq
  | some o => exact ⟨q,o,ho,by simpa [ho] using hq⟩

/-- **How a rendezvous fails**: the lane meets one at another line or barrier, and leaves its meeting alone; or it waits
for all, and none has come where it reads. -/
theorem fault_cause {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat}
    (code : e.code[s.pc]? = some (g,i)) (pl : plain i) (hv : Valid e s r s') (bad : s'.fault = true) :
    ∃ x mt, r.own = [[meetEv e s x mt.1]] ∧
        (∃ q o, mt.1 q = some o ∧ (o.site = s.pc → i = .bar (.imm 0) (.imm 0) .sync ∧ o.arg ≠ 0)) ∨
      r.own = syncEvs e s x false mt ∧ ∃ q, mt.1 q = none := by
  have clean := hv.fault
  obtain ⟨g',i',_,_,code',mask,m,-,-⟩ := step_fault hv bad
  cases code.symm.trans code'
  obtain ⟨-,_,_,code',facts⟩ := stepFacts hv
  cases code.symm.trans code'
  obtain ⟨c,hc⟩ := took code (facts.meet _ _ _ m).2.1 clean hv
  unfold plain at pl
  split at pl
  · obtain ⟨mt,u,v⟩ := c
    have hc : meetStep e s (.bar (.imm 0) (.imm 0) .sync) 0 false mt (barEvs (e.bar 0) (0,none) 0 e.ctaSize (weight e) true u v)
        (some s) (ArgOk 0 mt.1) = some (r,s') := by
      simpa [Instr.step,TState.barId,TState.val,Env.barCount] using hc
    rcases meetStep_cases hc with ⟨-,-,rfl⟩|⟨no,rfl,-⟩
    · exact Bool.noConfusion (clean.symm.trans bad)
    refine ⟨0,mt,.inl ⟨rfl,?_⟩⟩
    rcases Bool.and_eq_false_iff.mp no with no|no <;> obtain ⟨q,o,hq,ne⟩ := stray no
    · exact ⟨q,o,hq,fun eq => absurd eq (by simpa using ne)⟩
    · exact ⟨q,o,hq,fun _ => ⟨rfl,by simpa using ne⟩⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
    obtain ⟨x,-,_,-,_,-,hc⟩ := hc
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Bool.and_true] at hc
    obtain ⟨_,-,_,-,_,-,hc⟩ := hc
    split at hc <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
    · refine ⟨_,c,.inr ⟨List.append_nil _,?_⟩⟩
      by_contra! all
      obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp (all ⟨_,_⟩)
      rw [ho] at bad
      exact Bool.noConfusion (clean.symm.trans bad)
    · rename_i no
      obtain ⟨q,o,hq,ne⟩ := stray (Bool.not_eq_true _ |>.mp no)
      exact ⟨_,c,.inl ⟨rfl,q,o,hq,fun eq => absurd eq (by simpa using ne)⟩⟩
  · rw [Option.isNone_iff_eq_none.mp pl] at mask
    cases mask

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
theorem meets (row : (runs t)[i]? = some r) (m : MeetR r l o ins) :
    ((S.tape t).st i).pc ∈ meetings (S.w t) ∧ o.site = ((S.tape t).st i).pc ∧
      l = .meet t.1 (t.2/32) ((meetings (S.w t)).filter (· < ((S.tape t).st i).pc)).length := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨-,g,z,site,facts⟩ := stepFacts ((S.tape t).step row)
  obtain ⟨mask,on,word,line,-⟩ := facts.meet _ _ _ m
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt
  have am : a.meets = true := by
    cases hf : ((S.tape t).st (i+1)).fault with
    | true => exact (at_.fault row hf).1
    | false =>
      have := (at_.clock lt hf).symm.trans (facts.meets hf)
      cases h : a.meets with
      | true => rfl
      | false => simp [h,on,mask] at this
  refine ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem.resolve_left (by rintro rfl; cases am),am⟩,rfl⟩,line,?_⟩
  rw [word,(S.follows t).clock ((S.tape t).live_of_lt lt),env_meet]
  simp only [meetings,List.filter_map,List.length_map,List.filter_filter,Function.comp_def,Bool.and_comm]

/-- **No rendezvous fails** in runs whose instances hold their own records alone. The runs may be the beginnings of the
records issued in an execution that goes on past a failure. -/
theorem clean (whole : ℓ.nthreads % 32 = 0) (pl : (d.body.all fun l => plain l.2) = true)
    (one : ∀ t u : Thread ℓ, t.1 = u.1 → t.2.val/32 = u.2.val/32 → meetings (S.w t) = meetings (S.w u))
    (sub : ∀ t, runs t <+: issued t) (later : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t))
    (met : (ℓ.prog d).Met issued) (hx : (ℓ.prog d).Executes issued G) (ad : G.Admitted)
    (own : ∀ i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ u i' k' j' y ins',
      ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length) :
    ((S.tape t).st (runs t).length).fault = false := by
  by_contra bad
  rw [Bool.not_eq_false] at bad
  obtain ⟨i,hi⟩ : ∃ i, (runs t).length = i + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
    rw [z,(S.tape t).start] at bad; cases bad
  rw [hi] at bad
  have row := List.getElem?_eq_getElem (show i < (runs t).length by omega)
  have step := (S.tape t).step row
  obtain ⟨-,g,z,site,-⟩ := stepFacts step
  obtain ⟨x,mt,why⟩ := fault_cause site (List.all_eq_true.mp pl _ (List.mem_of_getElem? site)) step bad
  have m : ((runs t)[i].own[0]?).bind (·[0]?) = some (.meet (((ℓ.prog d).env t).meet ((S.tape t).st i).meets) ⟨((S.tape t).st i).pc,x⟩ mt.1) := by
    rcases why with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> rfl
  obtain ⟨here,-,word⟩ := S.meets row ⟨0,0,m⟩
  rw [word] at m
  have ev := show ownAt runs t i 0 0 = some (.meet _ ⟨_,x⟩ mt.1) by rw [ownAt,row]; exact m
  have ev' := (ownAt_prefix sub).1 ev
  rcases why with ⟨-,q,o,hq,off⟩|⟨all,q,hq⟩
  · obtain ⟨u,i',k',j',y,at_,-⟩ := (met _ _ _ _ _ _ _ ev' q o).mp hq
    obtain ⟨r',row',at_⟩ := Option.bind_eq_some_iff.mp ((ownAt_prefix sub).2 (own _ _ _ _ _ _ ev _ _ _ _ _ _ at_) at_)
    obtain ⟨there,line,word'⟩ := S.meets row' ⟨_,_,at_⟩
    obtain ⟨hc,hw,count⟩ := Loc.meet.inj word'
    have same : meetings (S.w t) = meetings (S.w u) := one t u (Fin.ext hc) hw
    rw [← same] at there count
    have pc := rank_inj ((List.Pairwise.filter _ (S.follows t).up).map _ fun _ _ h => h) here there count
    obtain ⟨-,g',z',site',facts⟩ := stepFacts ((S.tape u).step row')
    obtain ⟨-,-,-,-,arg⟩ := facts.meet _ _ _ ⟨_,_,at_⟩
    rw [env_code,← pc] at site'
    cases site.symm.trans site'
    obtain ⟨rfl,ne⟩ := off (line.trans pc.symm)
    exact ne (Option.some.inj (arg rfl)).symm
  · have wait : ((runs t)[i].own[1]?).bind (·[0]?) = some (.acc ⟨[((ℓ.prog d).env t).meet ((S.tape t).st i).meets],.read .weak
        (.wait (.reached ((ℓ.prog d).env t).peers)) mt.2.2⟩) := by rw [all]; rfl
    rw [word,peers whole] at wait
    obtain ⟨b,hb⟩ := hx.own_event ((ownAt_prefix sub).1 (show ownAt runs t i 1 0 = some _ by rw [ownAt,row]; exact wait))
    have := instance_full whole later met hx.upTo (covered hx) ad ev' hb q
    rw [hq] at this
    cases this

end Story
end Lachesis.Pipeline
