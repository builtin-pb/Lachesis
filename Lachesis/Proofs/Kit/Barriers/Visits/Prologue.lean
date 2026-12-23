import Proofs.Kit.Flow.Tape
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Barriers.Program.Transfer
import Proofs.Kit.Barriers.Visits.Election

/-!
# Agreement in an entry interval

A one-way, straight-line initial interval can be checked even when the
rest of the program needs an input which has not yet been justified.
No premise about parameters, memory, or later meetings is used here.
-/

namespace Lachesis.Warp

open Front Flow

variable {d : KDecoded} {ℓ : KLaunch} {n p : Nat} {c : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {g : Guard Reg} {i : Instr Reg}

/-- Each incoming edge of an instruction in the interval is a
fall-through. The start is never revisited. -/
def prologue (d : KDecoded) (n : Nat) (c : Cert) : Bool :=
  n ≤ d.body.length && c.ok false true (d.body.take n) d.sregs &&
    d.body.zipIdx.all fun ((g,i),p) =>
      (p ≥ n || g.isNone && c.cv p) &&
      (succs p g i).all fun q => q ≥ n || q == p+1

namespace prologue

variable (checked : prologue d n c)

include checked in
theorem line (hp : p < n) (hc : d.body[p]? = some (g,i)) :
    g = none ∧ c.cv p ∧ c.line false (d.body.take n).length p g i := by
  simp only [prologue,Bool.and_eq_true,List.all_eq_true] at checked
  have hit := (checked.2 ((g,i),p) (List.mk_mem_zipIdx_iff_getElem?.2 hc)).1
  simp only [decide_eq_true_eq,not_le.mpr hp,Bool.or_eq_true,Bool.and_eq_true,
    Option.isNone_iff_eq_none,false_or] at hit
  exact ⟨hit.1,hit.2,line_of_ok checked.1.2 (by rwa [List.getElem?_take_of_lt hp])⟩

include checked in
private theorem prev {j : Nat} (x : Tape ((ℓ.prog d).env t) (runs t))
    (hj : j+1 < (runs t).length) (hp : (x.st (j+1)).pc < n) :
    (x.st (j+1)).pc = (x.st j).pc + 1 := by
  have step := x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj))
  obtain ⟨_,g,i,hc,h⟩ := stepFacts step
  simp only [prologue,Bool.and_eq_true,List.all_eq_true] at checked
  rcases nextPc_mem (h.pc (x.fault_free hj)) with mem | out
  · have hit := (checked.2 ((g,i),_) (List.mk_mem_zipIdx_iff_getElem?.2 hc)).2 _ mem
    exact beq_iff_eq.mp ((Bool.or_eq_true _ _).mp hit |>.resolve_left (by simpa using hp))
  · rw [env_code] at out
    have : n ≤ d.body.length := of_decide_eq_true checked.1.1
    omega

private theorem same_registers {s v s' v' : State} {r r' : StepOut Loc}
    (hc : d.body[s.pc]? = some (none,i))
    (hl : c.line false n s.pc none i) (cv : c.cv s.pc)
    (eq : s.pc = v.pc) (em : s.meets = v.meets) (a : RAgree c s v)
    (pair : Mates ((ℓ.prog d).env t) ((ℓ.prog d).env u))
    (hx : Valid ((ℓ.prog d).env t) s r s') (hy : Valid ((ℓ.prog d).env u) v r' v')
    (fx : s'.fault = false) (fy : v'.fault = false)
    (same : ∀ l o o' ins ins', MeetR r l o ins → MeetR r' l o' ins' → ins = ins')
    (nonempty : ∀ l o ins, MeetR r l o ins → ∃ q o', ins q = some o') :
    s'.meets = v'.meets ∧ RAgree c s' v' := by
  obtain ⟨_,g,i',hc',H⟩ := stepFacts hx
  obtain ⟨_,g',j,hj,J⟩ := stepFacts hy
  rw [env_code,hc] at hc'
  rw [env_code,← eq,hc] at hj
  cases hc'; cases hj
  refine ⟨by rw [H.meets fx,J.meets fy,em]; rfl,?_⟩
  by_cases load : ∃ sem k ds a, i = .ld sem (.sp .param) k ds a
  · obtain ⟨sem,k,ds,b,rfl⟩ := load
    intro x
    by_cases wr : x ∈ Instr.dsts (.ld sem (.sp .param) k ds b)
    · simp only [Cert.line,cv,ite_true,Bool.and_eq_true,List.all_eq_true] at hl
      have hx := hl.1.2 _ wr
      cases h : c.M x <;> simp [Cert.outM,h,maskLE,Agree] at hx ⊢
    · rw [H.regs fx x wr,J.regs fy x wr]
      exact a x
  · refine keeps (PV := fun _ _ _ => 0) hl cv pair rfl eq.symm em a hc hx hy fx fy same nonempty ?_ ?_
    · intro g sem k ds a he
      rw [env_code,hc] at he
      cases he
      exact (load ⟨_,_,_,_,rfl⟩).elim
    · intro g sem k ds a he
      rw [env_code,← eq,hc] at he
      cases he
      exact (load ⟨_,_,_,_,rfl⟩).elim

private theorem appears {r l o ins} {j : Nat}
    (hj : (runs t)[j]? = some r) (m : MeetR r l o ins) : MeetIn (runs t) l o ins := by
  obtain ⟨a,b,h⟩ := m
  exact meetIn_of_ownAt (k := a) (j := b) (i := j) (by rw [ownAt,hj]; exact h)

include checked in
theorem agree (block : Blk ℓ) (met : (ℓ.prog d).Met runs)
    (ct : t.1.val = u.1.val) (wp : t.2.val/32 = u.2.val/32)
    (x : Tape ((ℓ.prog d).env t) (runs t)) (y : Tape ((ℓ.prog d).env u) (runs u))
    {j k : Nat} (hj : j < (runs t).length) (hk : k < (runs u).length)
    (hp : (x.st j).pc < n) (hq : (x.st j).pc = (y.st k).pc) :
    (x.st j).meets = (y.st k).meets ∧ RAgree c (x.st j) (y.st k) := by
  induction j generalizing k with
  | zero =>
    rw [x.start] at hp hq ⊢
    cases k with
    | zero =>
      rw [y.start]
      have ok := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checked).1 |>.2
      have h := start_sync (d := {d with body := d.body.take n}) ok block ct wp
      exact ⟨h.1,h.2.1⟩
    | succ k =>
      rw [prev checked y hk (hq ▸ hp)] at hq
      contradiction
  | succ j ih =>
    have px := prev checked x hj hp
    cases k with
    | zero =>
      rw [px,y.start] at hq
      contradiction
    | succ k =>
      have py := prev checked y hk (hq ▸ hp)
      have before : (x.st j).pc < n := by omega
      have peq : (x.st j).pc = (y.st k).pc := by omega
      have rx := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj)
      have ry := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk)
      obtain ⟨hm,ha⟩ := ih (Nat.lt_of_succ_lt hj) (Nat.lt_of_succ_lt hk) before peq
      obtain ⟨_,g,i,hc,_⟩ := stepFacts (x.step rx)
      obtain ⟨rfl,cv,hl⟩ := line checked before hc
      exact same_registers hc hl cv peq hm ha (mates ct wp) (x.step rx) (y.step ry)
        (x.fault_free hj) (y.fault_free hk)
        (fun _ _ _ _ _ h h' => met_eq met (appears rx h) (appears ry h'))
        (fun _ _ _ h => met_own met (appears rx h))

end prologue

end Lachesis.Warp

/-! ## Successful indexed broadcasts used by the operand projection -/

namespace Lachesis.Warp.prologue

open Front Flow

variable {d : KDecoded} {ℓ : KLaunch} {n : Nat} {c : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {g : Guard Reg} {r : StepOut Loc}
  {dst q : Reg} {a b mask : Src Reg} {mt : Meet}

private theorem site {e : Env Reg Loc} {s s' : State} {i : Instr Reg} {x : Nat}
    {rest : List (List (Ev Loc))} {so : Option State} {ok ord : Bool}
    (step : meetStep e s i x ord mt rest so ok = some (r,s'))
    (live : s'.fault = false) {j o} (h : mt.1 j = some o) : o.site = s.pc := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step <;> cases step
  case isFalse => contradiction
  rename_i yes
  have atSite := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp yes).1 j (List.mem_finRange j)
  simpa [h] using atSite

/-- The source need only have *offered*. Its own check may fail. -/
theorem supplied (hm : (ℓ.prog d).Met runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) {j : Nat}
    (hj : (runs t)[j]? = some r)
    (hc : d.body[((tape t).st j).pc]? = some (g,.shfl .idx dst q a b (.imm 31) mask))
    (hs : Instr.step ((ℓ.prog d).env t) ((tape t).st j) (.shfl .idx dst q a b (.imm 31) mask) mt =
        some (r,(tape t).st (j+1)))
    (live : ((tape t).st (j+1)).fault = false) :
    let s := (tape t).st j
    ∃ (u : Fin ℓ.nctas × Fin ℓ.nthreads), ∃ k x, k < (runs u).length ∧
      t.1.val = u.1.val ∧ t.2.val / 32 = u.2.val / 32 ∧
      s.pc = ((tape u).st k).pc ∧ s.meets = ((tape u).st k).meets ∧
      g.eval ((ℓ.prog d).env u) ((tape u).st k) = some true ∧
      ((tape u).st k).val ((ℓ.prog d).env u) a = some x ∧
      ((tape t).st (j+1)).regs = ((s.set dst (bits x 0 32)).set q 1).regs := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
  obtain ⟨x,hx,_,_,v,hv,step⟩ := hs
  obtain rfl : 31 = v := Option.some.inj hv
  rw [shflSrc_idx_last (by decide) (by decide)] at step
  obtain ⟨⟨k,i,h⟩,s0,hs0,he⟩ := meetStep_unfaulted step live
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hs0
  have record : ownAt runs t j k i = some (.meet (((ℓ.prog d).env t).meet ((tape t).st j).meets)
      ⟨((tape t).st j).pc,x % 2^32⟩ mt.1) := by simpa [ownAt,hj] using h
  obtain ⟨u,j',k',i',ins,h',_⟩ := (hm _ _ _ _ _ _ _ record _ o).mp ho
  obtain ⟨r',hr',m⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,g',I,hu,f⟩ := stepFacts ((tape u).step hr')
  obtain ⟨_,fires,hl,hs',arg⟩ := f.meet _ _ _ ⟨k',i',m⟩
  rw [env_meet,env_meet,Loc.meet.injEq] at hl
  have eq := (site step live ho).symm.trans hs'
  rw [env_code,← eq,hc] at hu
  cases hu
  have va := arg rfl
  obtain ⟨y,hy,ey⟩ := Option.map_eq_some_iff.mp va
  rw [← ey] at he
  exact ⟨u,j',y,(List.getElem?_eq_some_iff.mp hr').1,hl.1,hl.2.1,eq,hl.2.2,fires,hy,by simpa [bits] using he⟩

theorem broadcast (hp : prologue d n c) (hb : Blk ℓ) (hm : (ℓ.prog d).Met runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) {j : Nat}
    (hj : (runs t)[j]? = some r)
    (entry : ((tape t).st j).pc < n)
    (hc : d.body[((tape t).st j).pc]? = some (g,.shfl .idx dst q a b (.imm 31) mask))
    (hs : Instr.step ((ℓ.prog d).env t) ((tape t).st j) (.shfl .idx dst q a b (.imm 31) mask) mt =
        some (r,(tape t).st (j+1)))
    (live : ((tape t).st (j+1)).fault = false) :
    let s := (tape t).st j
    ∃ x, s.val ((ℓ.prog d).env t) a = some x ∧
      ((tape t).st (j+1)).regs = ((s.set dst (bits x 0 32)).set q 1).regs := by
  obtain ⟨u,j',x,hk,ct,wp,eq,_,_,hvx,he⟩ := supplied hm tape hj hc hs live
  obtain ⟨rfl,cv,ok⟩ := line hp entry hc
  have uniform : c.srcU a := by
    simp only [Cert.line,cv,ite_true,Bool.and_eq_true] at ok
    exact (Bool.and_eq_true _ _).mp ok.1.1 |>.2
  have agree' := (agree hp hb hm ct wp (tape t) (tape u)
    (List.getElem?_eq_some_iff.mp hj).1 hk entry eq).2
  rw [← val_eq (mates ct wp).window agree' uniform] at hvx
  exact ⟨x,hvx,he⟩

end Lachesis.Warp.prologue

namespace Lachesis.Flow.Barriers

open Front

/-- Only indexed broadcasts used by the register transfer require input
agreement. Find a straight entry interval covering all such sites. -/
private def prefixLength (d : KDecoded) (p : Program) : Nat :=
  (d.body.zipIdx.filterMap fun ((_,i),j) =>
    if (p.sites[j]?.any (·.active)) && (i matches .shfl .idx _ _ _ (.imm 0) (.imm 31) _) then
      some (j+1) else none).foldr max 0

def broadcasts (d : KDecoded) (p : Program) : Bool :=
  let n := prefixLength d p
  let code := d.body.take n
  n == 0 || Warp.prologue d n (Warp.infer false true code d.sregs (Warp.nregsOf code))

private theorem in_entry {d : KDecoded} {p : Program} {i g z dst q a mask}
    (hc : d.body[i]? = some (g,.shfl .idx dst q a (.imm 0) (.imm 31) mask))
    (hs : p.sites[i]? = some z) (ha : z.active) : i < prefixLength d p := by
  have ge (xs : List Nat) (h : i+1 ∈ xs) : i < xs.foldr max 0 := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact lt_of_lt_of_le (ih h) (le_max_right _ _)
  apply ge
  apply List.mem_filterMap.mpr
  exact ⟨_,List.mk_mem_zipIdx_iff_getElem?.2 hc,by simp [hs,ha]⟩

variable {d : KDecoded} {ℓ : KLaunch} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {g : Guard Nat} {i : Instr Nat} {inp : Inputs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {k : Nat} {z : Site}
  {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}

theorem known_reply
    (elec : Warp.Elections ℓ d runs wins) (winner : inp.elected = wins t)
    (mapped : ∀ {a b}, ((ℓ.prog d).env t).mapa a 0 = some b → b = a)
    (hk : k < (runs t).length) (live : ((tape t).st (k+1)).fault = false)
    (hc : d.body[((tape t).st k).pc]? = some (g,i))
    (hg : g.eval ((ℓ.prog d).env t) ((tape t).st k) = some true)
    (echo : ∀ {dst q a mask}, i = .shfl .idx dst q a (.imm 0) (.imm 31) mask →
      ∃ x, ((tape t).st k).val ((ℓ.prog d).env t) a = some x ∧
        ((tape t).st (k+1)).regs = ((((tape t).st k).set dst (bits x 0 32)).set q 1).regs) :
    Reply ((ℓ.prog d).env t) inp ((tape t).st k) i ((tape t).st (k+1)) := by
  have record := List.getElem?_eq_getElem hk
  obtain ⟨mt,step⟩ := took hc hg ((tape t).fault_free hk) ((tape t).step record)
  unfold Reply
  split
  · cases mt
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨x,hx,y,hy,b,hb,_,h⟩ := step
    have : y = 0 := (Option.some.inj hy).symm
    subst y
    rw [← h,mapped hb]
    exact ⟨x,hx,rfl⟩
  · obtain ⟨x,_,_,_,regs⟩ := elec record hc step live
    refine ⟨x,?_⟩
    rw [winner,regs]
    cases wins t <;> rfl
  · exact echo rfl
  · trivial

theorem reply (checked : broadcasts d p) (block : Warp.Blk ℓ) (met : (ℓ.prog d).Met runs)
    (elec : Warp.Elections ℓ d runs wins) (winner : inp.elected = wins t)
    (mapped : ∀ {a b}, ((ℓ.prog d).env t).mapa a 0 = some b → b = a)
    (hk : k < (runs t).length) (live : ((tape t).st (k+1)).fault = false)
    (hc : d.body[((tape t).st k).pc]? = some (g,i))
    (hs : p.sites[((tape t).st k).pc]? = some z) (ha : z.active)
    (hg : g.eval ((ℓ.prog d).env t) ((tape t).st k) = some true) :
    Reply ((ℓ.prog d).env t) inp ((tape t).st k) i ((tape t).st (k+1)) := by
  apply known_reply elec winner mapped hk live hc hg
  rintro dst q a m rfl
  have record := List.getElem?_eq_getElem hk
  obtain ⟨mt,step⟩ := took hc hg ((tape t).fault_free hk) ((tape t).step record)
  have inside := in_entry hc hs ha
  have ok := ((Bool.or_eq_true _ _).mp checked).resolve_left (by rw [beq_iff_eq]; omega)
  exact Warp.prologue.broadcast ok block met tape record inside hc step live

end Lachesis.Flow.Barriers
