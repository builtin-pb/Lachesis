import Proofs.Kit.Warp.Cut
import Proofs.Kit.Warp.Dealloc
import Proofs.Kit.Warp.Faults
import Proofs.Kit.Warp.Visits

/-!
# Disagreement at a final deallocation

All lanes that reach a disputed deallocation stop there. A later attempt
offers the same address. It can neither join an ordinary meeting at a higher
count nor return from its own wait, since that would require the lane with
the conflicting offer. Thus no retry supplies an ordinary record.
-/

namespace Lachesis.Warp

open Front Prog Flow

variable {ℓ : KLaunch} {d : KDecoded} {C : Cert}
  {pre runs issued tail : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ v, Tape ((ℓ.prog d).env v) (runs v)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j i' k' j' m p : Nat} {l : Loc}
  {o o' : Offer} {ins ins' : Offers}

private theorem agree (hm : (ℓ.prog d).Met issued)
    (h : ownAt issued t i k j = some (.meet l o ins)) (ok : ArgOk p ins)
    (h' : ownAt issued u i' k' j' = some (.meet l o' ins')) : o'.arg = p := by
  have he := (hm _ _ _ _ _ _ _ h ((ℓ.prog d).env u).lane o').2 ⟨_,_,_,_,_,h',rfl⟩
  have hh := List.all_eq_true.mp ok _ (List.mem_finRange ((ℓ.prog d).env u).lane)
  simpa [he] using hh

private theorem prior {c w n : Nat} {s : State} (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (pre t) s)
    (h : Visit (pre t) i (.meet c w n)) (hlt : m < n) : ∃ j < i, Visit (pre t) j (.meet c w m) := by
  obtain ⟨_,_,_,_,he⟩ := h.at_event
  obtain ⟨q,_,hq⟩ := meets_ge hr (meetIn_of_ownAt he)
  obtain ⟨rfl,rfl,rfl⟩ := Loc.meet.inj hq
  exact (earlier (env := (ℓ.prog d).env t) (fun a b he => (Loc.meet.inj he).2.2)
    hr h).2 m (Nat.zero_le _) hlt

private theorem retry {state : Fin ℓ.nctas × Fin ℓ.nthreads → State}
    (hw : ℓ.nthreads % 32 = 0)
    (run : ∀ v, Run ((ℓ.prog d).env v) ((ℓ.prog d).env v).start (pre v) (state v))
    (eq : ∀ v, issued v = pre v ++ tail v) (later : ∀ v, Later ((ℓ.prog d).env v) (state v) (tail v))
    (endpoint : ∀ v, runs v = pre v → (tape v).st (runs v).length = state v)
    (live : ∀ v, runs v ≠ pre v → ((tape v).st (runs v).length).fault = false)
    (hL : ∀ v, Later ((ℓ.prog d).env v) ((ℓ.prog d).env v).start (issued v))
    (hm : (ℓ.prog d).Met issued) (hx : (ℓ.prog d).Executes issued G) (ha : G.Admitted)
    (hr : (ℓ.prog d).Runs runs) (small : ∀ v, runs v <+: pre v)
    (closed : ∀ v i k j y ins, ownAt issued v i k j = some (.meet (.meet t.1 (t.2.val/32) m) y ins) →
      i < (runs v).length)
    (retire : ∀ v i, i ≤ (runs v).length → ((tape v).st i).fault = false →
      ∀ g a n, d.body[((tape v).st i).pc]? = some (g,.dealloc a n) →
      ∀ y : State, y.pc = ((tape v).st i).pc+1 → y.fault = false → y.regs = ((tape v).st i).regs →
        ∀ rs, Later ((ℓ.prog d).env v) y rs → ∀ r ∈ rs, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩)
    (h : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins))
    (h' : ownAt runs u i' k' j' = some (.meet (.meet t.1 (t.2.val/32) m) o' ins'))
    (sites : ∀ {v i k j y z}, ownAt runs v i k j = some (.meet (.meet t.1 (t.2.val/32) m) y z) →
      o.site = y.site)
    {g a n} (hc : d.body[o.site]? = some (g,.dealloc a n)) (ne : o.arg ≠ o'.arg)
    {name} (hn : ∀ e, (ℓ.prog d).evAt issued (name e) = some ((G.ev e).mapE name))
    {b} (hs : Supplies issued G name (t,p) b) (le : (pre t).length ≤ p) (lt : b.2 < (pre b.1).length)
    {r} (hit : (issued t)[p]? = some r) (active : ¬(r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩)) : False := by
  have sub (v) : pre v <+: issued v := ⟨_,(eq v).symm⟩
  have before := (ownAt_prefix small).1 h
  have before' := (ownAt_prefix small).1 h'
  have stop : ∀ {v i k j y z}, ownAt pre v i k j = some (.meet (.meet t.1 (t.2.val/32) m) y z) →
      i+1 = (pre v).length ∧ (state v).meets = m ∧ (state v).fault = true ∧
        ∀ r ∈ tail v, (r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) ∨
          ∃ s q, Valid ((ℓ.prog d).env v) s r q ∧ d.body[s.pc]? = some (g,.dealloc a n) ∧
            argOf ((ℓ.prog d).env v) s (.dealloc a n) = some y.arg := by
    intro v idx k j y z atPre
    have bound := closed _ _ _ _ _ _ ((ownAt_prefix sub).1 atPre)
    have atRun := (ownAt_prefix small).2 bound atPre
    have site := sites atRun
    obtain ⟨r,hi,hkj⟩ := Option.bind_eq_some_iff.mp atRun
    have code : ((ℓ.prog d).env v).code[y.site]? = some (g,.dealloc a n) := by rw [← site]; exact hc
    obtain ⟨pc,word,arg,fault⟩ := dealloc_fault ((tape v).step hi) ⟨k,j,hkj⟩ code (by
      rintro b w ⟨k',j',he⟩ ok
      have ev : ownAt runs v idx k' j' = some (.meet (.meet t.1 (t.2.val/32) m) ⟨y.site,b⟩ w) := by
        simpa [ownAt,hi] using he
      have met := (ownAt_prefix sub).1 ((ownAt_prefix small).1 ev)
      exact ne ((agree hm met ok ((ownAt_prefix sub).1 before)).trans
        (agree hm met ok ((ownAt_prefix sub).1 before')).symm))
    have last := (tape v).fault_last (i := idx+1) bound (by rw [fault])
    have full : runs v = pre v := by
      by_contra ne
      have clean := live v ne
      rw [←last,fault] at clean
      contradiction
    have final : state v = { (tape v).st idx with fault := true } := by rw [←endpoint v full,←last,fault]
    have hc' : d.body[((tape v).st idx).pc]? = some (g,.dealloc a n) := by rw [pc,← site]; exact hc
    have fall := retire v idx bound.le ((tape v).fault_free bound) _ _ _ hc'
    refine ⟨last.trans (congrArg List.length full),by rw [final]; exact (Loc.meet.inj word).2.2.symm,
      by rw [final],?_⟩
    intro r mem
    have hl := later v
    rw [final] at hl
    rcases dealloc_later (s := { (tape v).st idx with fault := true }) hc' fall hl mem with quiet |
        ⟨s,q,hpc,hreg,_,hv⟩
    · exact .inl quiet
    exact .inr ⟨s,q,hv,by rw [hpc]; exact hc', (dealloc_arg _ _ _ hreg).trans arg⟩
  obtain ⟨_,count,fault,attempt⟩ := stop before
  have inTail := hit
  rw [eq,List.getElem?_append_right le] at inTail
  obtain ⟨s,q,hv,code,operand⟩ := (attempt _ (List.mem_of_getElem? inTail)).resolve_left active
  have higher {v} (hmr : MeetR r (.meet t.1 (t.2.val/32) s.meets) ⟨s.pc,o.arg⟩ v) : m < s.meets := by
    obtain ⟨z,hz,hw⟩ := (issued_meets (run t) (later t)).2 _ _ _
      (meetIn_of_mem (List.mem_of_getElem? inTail) hmr)
    rw [count,fault] at hz
    exact hz.trans_eq (Loc.meet.inj hw).2.2.symm
  rcases dealloc_step code hv with ⟨empty,_⟩ | ⟨x,v,hx',failed | ok⟩
  · exact active (.inl empty)
  all_goals obtain rfl := Option.some.inj (hx'.symm.trans operand)
  · obtain ⟨rfl,_⟩ := failed
    have hlt := higher (v := v) ⟨0,0,rfl⟩
    obtain ⟨_,_,_,e,k,j,y,z,atB⟩ := hs.single hn ha hit (by intro _ e; cases e)
    cases e
    obtain ⟨j',hj,visit'⟩ := prior (run b.1) (visit ((ownAt_prefix sub).2 lt atB)) hlt
    obtain ⟨_,_,_,_,atB'⟩ := visit'.at_event
    have := (stop atB').1
    omega
  obtain ⟨ok,w,met,wait,_⟩ := ok
  have hlt := higher (v := v) ⟨0,0,met⟩
  have meet : ownAt issued t p 0 0 = some (meetEv ((ℓ.prog d).env t) s o.arg v) := by
    simpa [ownAt,hit] using met
  rw [peers hw,env_meet] at wait
  obtain ⟨e,he⟩ := hx.own_event (t := t) (i := p) (k := 1) (j := 0) (by simpa [ownAt,hit] using wait)
  obtain ⟨cta,warp⟩ := (visit h').location hr
  obtain ⟨_,_,_,_,⟨z,k,_,_,_,j,y,v',other⟩,_⟩ := joined hw hL hx.upTo (covered hx) ha he cta warp
  obtain ⟨_,count',fault',attempt'⟩ := stop before'
  obtain ⟨r',hz,hkj⟩ := Option.bind_eq_some_iff.mp other
  have later' : (pre u).length ≤ z := by
    by_contra! hlt'
    rw [eq,List.getElem?_append_left hlt'] at hz
    obtain ⟨_,bound,word⟩ := (issued_meets (run u) (later u)).1 _ _ _
      (meetIn_of_mem (List.mem_of_getElem? hz) ⟨k,j,hkj⟩)
    rw [count',fault'] at bound
    have := (Loc.meet.inj word).2.2
    simp only [Bool.toNat_true] at bound
    omega
  have same := agree hm meet ok (show ownAt issued u z k j =
      some (.meet (.meet t.1 (t.2.val/32) s.meets) y v') from Option.bind_eq_some_iff.mpr ⟨r',hz,hkj⟩)
  rw [eq,List.getElem?_append_right later'] at hz
  rcases attempt' _ (List.mem_of_getElem? hz) with (rfl | rfl) | ⟨s',q',hv',code',operand'⟩
  · simp at hkj
  · cases k <;> cases j <;> simp at hkj
  obtain ⟨_,g',i'',hc'',facts⟩ := stepFacts hv'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc''.symm.trans code'))
  have arg := (facts.meet _ _ _ ⟨k,j,hkj⟩).2.2.2.2 rfl
  exact ne (same.symm.trans (Option.some.inj (arg.symm.trans operand')))


/-- A supplier after a failure cannot come from a lane whose only live
failure is at a final deallocation. Agreement and the fall-through proof
are needed only on the chosen tapes of the meeting-closed cut. -/
theorem ordinary_of_dealloc (hw : ℓ.nthreads % 32 = 0)
    (regular : ∀ {p g z}, d.body[p]? = some (g,z) → z.mask.isSome → C.line true d.body.length p g z)
    (paths : ∀ {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
      {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
      (tape : ∀ v, Tape ((ℓ.prog d).env v) (runs v)), (ℓ.prog d).Runs runs →
      (∀ v, runs v <+: issued v) →
      (∀ v, Later ((ℓ.prog d).env v) ((ℓ.prog d).env v).start (issued v)) →
      (ℓ.prog d).Executes issued G → G.Admitted → (ℓ.prog d).Met issued → (ℓ.prog d).Scheduled issued →
      (∀ v, ∃ ys, issued v = runs v ++ ys ∧ Later ((ℓ.prog d).env v) ((tape v).st (runs v).length) ys) →
      (∀ v, runs v ≠ issued v → Interrupted tape v) →
      (∀ t, ((tape t).st (runs t).length).fault = false →
        NoStep ((ℓ.prog d).env t) ((tape t).st (runs t).length) →
        ∃ g a n, d.body[((tape t).st (runs t).length).pc]? = some (g,.dealloc a n)) ∧
      (∀ v i, i ≤ (runs v).length → ((tape v).st i).fault = false →
        ∀ g a n, d.body[((tape v).st i).pc]? = some (g,.dealloc a n) →
        ∀ y : State, y.pc = ((tape v).st i).pc+1 → y.fault = false → y.regs = ((tape v).st i).regs →
          ∀ rs, Later ((ℓ.prog d).env v) y rs → ∀ r ∈ rs, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) ∧
      (∀ {v i k j u i' k' j' l o o' ins ins'},
        ownAt runs v i k j = some (.meet l o ins) → ownAt runs u i' k' j' = some (.meet l o' ins') →
        o.site = o'.site ∧ (Checked d.body o.site = true →
          (∀ g a n, d.body[o.site]? = some (g,.dealloc a n) →
            (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg))) :
    (ℓ.prog d).Undefined → (ℓ.prog d).OrdinaryFailure := by
  rintro ⟨pre,stuck,issued,hb,hm,hs,E,G,hx,ha⟩
  choose state tail run eq later using hb
  have post (v) : Later ((ℓ.prog d).env v) (state v) (tail v) := by
    rcases later v with h | h
    · rw [h]; exact ⟨_,rfl⟩
    · exact h.2
  rcases stuck.cut_warps run eq (fun v ne => ((later v).resolve_left ne).1) post hm hs hx ha with
    ordinary |
      ⟨name,hn,⟨t,p⟩,b,sup,le,lt,runs,hr,small,full,closed,tape,endpoint,live,rest,blocked⟩
  · exact ordinary
  exfalso
  have sub (v) : pre v <+: issued v := ⟨_,(eq v).symm⟩
  have incl (v) := (small v).trans (sub v)
  have hL (v) := issued_later (run v) (eq v) (later v)
  obtain ⟨progress,retire,same⟩ := paths tape hr incl hL hx ha hm hs rest blocked
  have bound : p < (issued t).length := Needs.in_bounds hn (.inr sup) (lt.trans_le (sub _).length_le)
  obtain ⟨r,hit⟩ : ∃ r, (issued t)[p]? = some r := ⟨_,List.getElem?_eq_getElem bound⟩
  have active : ¬ (r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) := by
    rintro (rfl | rfl)
    · exact sup.nonempty hn hit
    · obtain ⟨_,_,_,e,_⟩ := sup.single hn ha hit (by intro _ e; cases e)
      contradiction
  have inTail := hit
  rw [eq,List.getElem?_append_right le] at inTail
  have stuck := (later t).resolve_left (by intro h; simp [h] at inTail)
  have no := stuck.1
  have last := stuck.2
  rw [←endpoint t full] at no last
  cases hf : ((tape t).st (runs t).length).fault with
  | false =>
    obtain ⟨g,a,n,hc⟩ := progress t hf no
    have fall := retire t _ le_rfl hf g a n hc
    obtain ⟨_,_,_,_,fault,_⟩ := (dealloc_later hc fall last (List.mem_of_getElem? inTail)).resolve_left active
    exact Bool.false_ne_true (hf.symm.trans (fault no))
  | true =>
    cases len : (runs t).length with
    | zero => rw [len,(tape t).start] at hf; contradiction
    | succ i =>
      rw [len] at hf
      have hi := List.getElem?_eq_getElem (show i < (runs t).length by omega)
      obtain ⟨k,j,o,ins,meet,err⟩ :=
        fault_cases hw hr regular (fun h h' => same h h') hi ((tape t).step hi) hf
      rcases err with ⟨g,a,n,u,i',k',j',o',v,hc,other,ne⟩ | ⟨k',j',sem,w,q,wt,missing,_⟩
      · exact retry hw run eq post endpoint live hL hm hx ha hr small
          (fun _ _ _ _ _ _ h => closed _ _ _ _ _ _ _ _ _ _ _ _ _ meet h)
          retire meet other (fun h => (same meet h).1) hc (fun h => ne (congrArg (fun z => (Nat.unpair z).2) h))
          hn sup le lt hit active
      · obtain ⟨_,he⟩ := hx.own_event ((ownAt_prefix incl).1 wt)
        have := instance_full hw hL hm hx.upTo (covered hx) ha ((ownAt_prefix incl).1 meet) he q
        simp [missing] at this

#print axioms ordinary_of_dealloc

/-- Reduce strict undefinedness to an ordinary failure when every live
failure is at a final deallocation and every deallocation falls through to
a silent exit. The cut only has to agree with the execution on parameters. -/
theorem ordinary_of_inputs (admits : ℓ.Admits d)
    (nodup : (d.V.vars.map (·.name)).Nodup) (nowrite : d.body.all (fun gi => !writesParam gi.2) = true)
    (hw : ℓ.nthreads % 32 = 0) (cert : C.ok true true d.body d.sregs = true) (blk : Blk ℓ)
    (paths : ∀ rs, (ℓ.prog d).Runs rs → Inputs ℓ d rs →
      (∀ v (x : Tape ((ℓ.prog d).env v) (rs v)), (x.st (rs v).length).fault = false →
        NoStep ((ℓ.prog d).env v) (x.st (rs v).length) →
        ∃ g a n, d.body[(x.st (rs v).length).pc]? = some (g,.dealloc a n)) ∧
      ∀ v (x : Tape ((ℓ.prog d).env v) (rs v)) i, i ≤ (rs v).length → (x.st i).fault = false →
        ∀ g a n, d.body[(x.st i).pc]? = some (g,.dealloc a n) →
        ∀ y : State, y.pc = (x.st i).pc+1 → y.fault = false → y.regs = (x.st i).regs →
          ∀ tail, Later ((ℓ.prog d).env v) y tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) :
    (ℓ.prog d).Undefined → (ℓ.prog d).OrdinaryFailure := by
  refine ordinary_of_dealloc (C := C) hw (fun line _ => line_of_ok cert line) ?_
  intro runs issued E G tape hr incl hL hx ha _ _ _ _
  have hp : Inputs ℓ d runs := param_steps admits nodup nowrite incl hL hx ha
  obtain ⟨progress,retire⟩ := paths runs hr hp
  exact ⟨fun t => progress t (tape t),fun v => retire v (tape v),fun h h' => meet_sites cert blk hr hp h h'⟩

#print axioms ordinary_of_inputs

end Lachesis.Warp
