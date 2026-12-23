import Proofs.Snapshot.Fp8Cast.Acts
import Proofs.Snapshot.Fp8Cast.Issued
import Proofs.Snapshot.Fp8Cast.Pipeline.Defined
import Proofs.Kit.Warp.Inputs
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Flush

/-! # Every thread has a next line

The host's flag at `noop` is read before any wait and written by no line, so all threads read what the host put there:
all cast, or none does. Then every line a thread comes to names bytes the launch holds, and the threads of a warp meet
at the same lines, so no rendezvous fails. -/

namespace Lachesis.Cast
open Front Flow Pipeline Project

/-! ## The flag as a float -/

/-- A 32-bit number that `fsetp.eq` finds equal to 1 has the bits of 1. -/
theorem isOne_iff {y : Nat} (lt : y < 2^32) : isOne y = true ↔ y = Cast.one := by
  refine ⟨fun h => ?_,by rintro rfl; decide +kernel⟩
  have one_ : Float.f32.ex false Cast.one = .num false (2^23) 1 (-23) := by decide +kernel
  have h : Float.Rel.holds ⟨false,true,false,false⟩ ((Float.f32.ex false y).cmp (Float.f32.ex false Cast.one)) = true := by
    unfold isOne at h; simp only [AluOp.apply] at h
    split at h <;> [assumption; cases h]
  have fin : (Float.f32.ex false y).fin = true := by
    rw [one_] at h
    cases e : Float.f32.ex false y with
    | num => rfl
    | nan => rw [e] at h; cases h
    | inf s => rw [e] at h; cases s <;> cases h
  rw [Float.f32_cmp fin (by rw [one_]; rfl)] at h
  obtain ⟨s,hs,-,he⟩ := Float.f32_raw (w := y) rfl (Float.f32_magnitude fin)
  have eq : ((Float.f32.ex false y).toRat : ℝ) = 1 := by
    have : ((Float.f32.ex false y).toRat : ℝ) = (Float.f32.ex false Cast.one).toRat := by
      cases o : compare ((Float.f32.ex false y).toRat : ℝ) (Float.f32.ex false Cast.one).toRat with
      | eq => exact compare_eq_iff_eq.mp o
      | lt | gt => rw [o] at h; cases h
    rw [this,one_,Float.num_value]; norm_num
  rw [he,Float.num_value] at eq
  generalize y % 2^31 = b at *
  generalize hE : b / 2^23 = e at *
  have fr : b % 2^23 < 2^23 := Nat.mod_lt _ (by decide)
  generalize hF : b % 2^23 = f at *
  generalize hm : (if e = 0 then 0 else 2^23) + f = m at eq
  have pos : 0 ≤ (m:ℝ) * 2^((max e 1 : Nat) - (150:ℤ)) := by positivity
  cases s with
  | true => simp at eq pos; linarith
  | false =>
    simp only [Bool.false_eq_true,ite_false,one_mul,Nat.cast_one,div_one] at eq
    have small : (m:ℝ) < 16777216 := by exact_mod_cast (by split_ifs at hm <;> omega : m < 16777216)
    rcases Nat.lt_trichotomy e 127 with l|rfl|g
    · have : (2:ℝ)^((max e 1 : Nat) - (150:ℤ)) ≤ 2^(-24:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      generalize (2:ℝ)^((max e 1 : Nat) - (150:ℤ)) = z at this eq pos
      norm_num at this; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) m)]
    · norm_num at eq
      have : m = 2^23 := by exact_mod_cast (by linarith : (m:ℝ) = 2^23)
      simp at hm
      change y % 2^32 = 0 + b at hs; change y = 1065353216; omega
    · have : (2:ℝ)^(-22:ℤ) ≤ 2^((max e 1 : Nat) - (150:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have big : (8388608:ℝ) ≤ m := by exact_mod_cast (by split_ifs at hm <;> omega : 8388608 ≤ m)
      generalize (2:ℝ)^((max e 1 : Nat) - (150:ℤ)) = z at this eq pos
      norm_num at this; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) m)]

/-! ## The code -/

section Code
set_option maxRecDepth 100000

theorem plain_lines : (program.body.all fun l => plain l.2) = true := by by_reduction
theorem early : Warp.earlyInputs 6 program.body = true := by by_reduction
private theorem usual : (program.body.all fun l => match l.2 with | .tryCancel .. | .ldNc .. => false | _ => true) = true := by by_reduction
private theorem ninth : program.body[9]? = some (none,.ld .weak (.sp .global) 4 [10] (.disp 9 64 0)) := by by_reduction

private theorem reads_flag : (kinds.all fun k => k.noop == .absent || (script k).contains (9,.load (.sp .global) 4 (.disp (.var 5) 64 0))) = true := by
  by_reduction
private theorem has_bars : (kinds.all fun k => k.noop == .skip || (bars k.amax).all fun p => (script k).contains (p,.bar)) = true := by
  by_reduction
/-- Where a thread meets its warp depends on the launch and on whether it is of warp 0. -/
private theorem crews : (kinds.all fun k => meetings (script k) == meetings (script ⟨k.noop,true,k.amax,true,true,k.first,true,true⟩)) = true := by
  by_reduction

end Code

theorem no_cancel (ℓ : KLaunch) (t : Thread ℓ) : ((ℓ.prog program).env t).NoCancel :=
  fun g a m c mem => Bool.false_ne_true (List.all_eq_true.mp usual (g,.tryCancel a m c) mem)

theorem no_nc (ℓ : KLaunch) (t : Thread ℓ) (g k ds a) : (g,Instr.ldNc k ds a) ∉ ((ℓ.prog program).env t).code :=
  fun mem => Bool.false_ne_true (List.all_eq_true.mp usual (g,.ldNc k ds a) mem)

/-! ## All cast, or none -/

variable {ℓ : KLaunch} {runs issued : Thread ℓ → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- **A thread leaves early just where the host asks for no cast.** -/
theorem skips (h : Host ℓ) (t : Thread ℓ) : (kindOf ℓ t (asked ℓ)).noop = .skip ↔ Skipped ℓ program := by
  by_cases pass : noop ℓ = 0
  · simp [kindOf,pass,Skipped]
  obtain ⟨lt,bytes⟩ := h.asked_bytes pass
  have : (kindOf ℓ t (asked ℓ)).noop = .skip ↔ asked ℓ = one := by
    rw [← isOne_iff lt]; simp only [kindOf,pass,ite_false]; split <;> simp_all
  rw [this]
  constructor
  · refine fun eq => ⟨pass,fun j lt => ?_⟩
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (h.float (.inl (h.flag (noop ℓ,4) (by simp [float?,pass]))) j lt)
    rw [hl,Option.map_some,bytes j lt l hl,eq,bits,pow_mul]; rfl
  · refine fun skip => bytesNum_eq (fun j v hv => ?_) (by simp [one])
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hv
    rw [List.length_map,List.length_range] at lt
    have := skip.2 j lt
    obtain ⟨l,hl,eq⟩ := Option.map_eq_some_iff.mp this
    simp only [List.getElem_map,List.getElem_range,gl,hl,Option.getD_some]
    rw [eq,bits,pow_mul]; rfl

/-- What an execution tells of the runs, and a stalled one too: a load of a parameter gives the argument, and the flag is
the host's in every thread. -/
structure Told (ℓ : KLaunch) (runs : Thread ℓ → List (StepOut Loc)) : Prop where
  inputs : Warp.Inputs ℓ program runs
  kind : ∀ t (x : Tape ((ℓ.prog program).env t) (runs t)), kindOf ℓ t (value x 9) = kindOf ℓ t (asked ℓ)

/-- From an execution that holds every thread's load of the flag. -/
private theorem told (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (tracked : Tracked ℓ issued)
    (part : (ℓ.prog program).ExecutesUpTo issued G) (ad : G.Admitted)
    (present : ∀ t (x : Tape ((ℓ.prog program).env t) (runs t)) i fp v, (x.st i).pc = 9 →
      (runs t)[i]? = some ⟨[[.acc ⟨fp,.read .weak .ret v⟩]],[]⟩ → ∃ e, G.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩)) :
    Told ℓ runs := by
  refine ⟨inputs,fun t x => ?_⟩
  by_cases pass : noop ℓ = 0
  · simp [kindOf,pass]
  congr 1
  change Script.names x 2000 (given ℓ t) 9 = _
  rcases Script.names_cases x 2000 (given ℓ t) 9 with eq|⟨i,lt,pc⟩
  · exact eq
  have row := List.getElem?_eq_getElem lt
  have clean : (x.st (i+1)).fault = false := by
    by_contra bad
    obtain ⟨_,_,_,_,site,mask,-⟩ := Warp.step_fault (x.step row) (by simpa using bad)
    rw [pc] at site
    cases site.symm.trans ninth
    cases mask
  have F := follows h inputs x
  have mem := List.all_eq_true.mp reads_flag _ (kind_mem ℓ t (value x 9))
  have : (kindOf ℓ t (value x 9)).noop ≠ .absent := by simp only [kindOf,pass,ite_false]; split <;> simp
  simp only [Bool.or_eq_true,beq_iff_eq,this,false_or,List.contains_iff_mem] at mem
  obtain ⟨j,hj,pc,at_⟩ := F.passed mem ⟨lt,clean⟩ (pc ▸ forward_lt (by rw [Warp.env_code]; exact goes_forward) (x.step row) clean)
  have row := List.getElem?_eq_getElem (show j < (runs t).length by omega)
  obtain ⟨fp,v,hb,hv,eq⟩ := at_.record row (Tape.Live.earlier (x := x) (show x.Live (i+1) from ⟨lt,clean⟩) hj).2
  have five := value_args h inputs x 5 (by decide)
  rw [float_eval x 5 (by rw [five]; exact arg_lt h 6),five] at hb
  rw [eq] at row
  obtain ⟨e,he⟩ := present t x j fp v pc row
  obtain ⟨n,rfl,hn⟩ := flag_read h pass tracked part ad he hb
  exact hv.trans hn

/-- **What an admitted execution tells** of runs whose records it issues, others past a failure among them. -/
theorem Host.told (h : Host ℓ) (sub : ∀ t, runs t <+: issued t)
    (later : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (issued t))
    (hx : (ℓ.prog program).Executes issued G) (ad : G.Admitted) : Told ℓ runs := by
  choose z run using later
  choose x start _ using fun t => trace_of_run (run t)
  refine Cast.told h (Warp.param_steps h.admits all_names no_param_writes sub (fun t => ⟨z t,run t⟩) hx ad)
    ⟨x,start,fun t i r z row v => Warp.param_step h.admits all_names no_param_writes (fun t => ⟨_,run t⟩) hx.upTo ad row v
      fun _ _ _ _ _ _ _ _ _ _ own => hx.own_event own⟩ hx.upTo ad fun t _ i fp v _ row =>
    hx.own_event (t := t) (i := i) (k := 0) (j := 0) ((ownAt_prefix sub).1 (by simp [ownAt,row]))

/-- **A stall tells as much**: the flag is loaded before a thread's first wait. -/
theorem Host.told_stall (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) {D : E → Prop}
    (hang : G.HangAt D) : Told ℓ runs := by
  classical
  have inputs : Warp.Inputs ℓ program runs := Warp.param_steps_hang h.admits all_names no_param_writes early hr hx hang
  obtain ⟨H,res,ad,-⟩ := hang.2.2.2.2.2
  choose z run using hr.1
  choose x _ using fun t => of_run (run t)
  refine Cast.told h inputs ⟨fun t => ⟨(x t).st,fun _ _ row => .inl ((x t).step row)⟩,fun t => (x t).start,
    fun t i r z row v => inputs row v ((x t).prior (List.getElem?_eq_some_iff.mp row).1.le)⟩ (hx.performs (hx.before hang) res) ad ?_
  intro t x i fp v pc row
  obtain ⟨e,he⟩ := hx.own_event (t := t) (i := i) (k := 0) (j := 0) (x := .acc ⟨fp,.read .weak .ret v⟩) (by simp [ownAt,row])
  suffices D e from ⟨⟨e,this⟩,res.own he⟩
  by_contra out
  obtain ⟨b,⟨-,waits,-⟩,rfl|po⟩ := hang.held e ⟨_,_,_,_,he⟩ out
  · simp [Exec.blocks,Exec.acc?,he,Op.mapR,Op.blocks] at waits
  obtain ⟨u,_,_,k,_,y,_,hb,-⟩ := id po
  obtain ⟨j,m,r,rfl,row',hy⟩ := hx.upTo.own_at hb
  obtain ⟨rfl,before⟩ := hx.upTo.po_at po hb he
  have lt : j < i := by omega
  have len := (List.getElem?_eq_some_iff.mp row).1
  have low := pc ▸ Script.ordered x (by rw [Warp.env_code]; exact goes_forward) lt (x.live_of_lt len)
  obtain ⟨a,mem,at_⟩ := (follows h inputs x).row (lt.trans len)
  obtain ⟨st,hst,hy⟩ := Option.bind_eq_some_iff.mp hy
  cases y <;> simp only [Exec.blocks,Exec.acc?,hb] at waits <;> try cases waits
  have free := (at_.record row' (x.fault_free (by omega))).free (by
    rcases mem with rfl|mem
    · rfl
    have line := sort (kind_mem ..) mem
    generalize (x.st j).pc = p at line low
    cases line with
    | bar _ hp => exact absurd ((by decide : ∀ m, ∀ p ∈ bars m, 9 < p) _ p hp) low.asymm
    | pass => omega
    | @await q _ hq => exact absurd low ((by decide : ∀ q < 4, ¬awaitLine q < 9) q hq)
    | _ => rfl) st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hy)
  simp [free] at waits

namespace Told
variable (T : Told ℓ runs) (h : Host ℓ) {t : Thread ℓ}
include T h

/-- A thread that may still step does, or has left. -/
theorem steps (x : Tape ((ℓ.prog program).env t) (runs t)) (clean : (x.st (runs t).length).fault = false) :
    Exited ((ℓ.prog program).env t) (x.st (runs t).length) ∨ ∃ r z, Valid ((ℓ.prog program).env t) (x.st (runs t).length) r z := by
  rcases (follows h T.inputs x).stops ⟨le_rfl,clean⟩ with ⟨gone,-⟩|⟨a,rfl|mem,at_⟩
  · exact .inl gone
  · exact .inr (at_.can trivial)
  · exact .inr (at_.can (legal h T.inputs x (fun go skip => go (by rw [T.kind t x]; exact (skips h t).mpr skip)) (sort (kind_mem ..) mem)))

variable (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t))

/-- The threads of a warp meet at the same lines. -/
theorem crew (t u : Thread ℓ) (hw : t.2.val/32 = u.2.val/32) :
    meetings ((story h T.inputs tape).w t) = meetings ((story h T.inputs tape).w u) := by
  have all (t : Thread ℓ) := beq_iff_eq.mp (List.all_eq_true.mp crews _ (kind_mem ℓ t (asked ℓ)))
  change meetings (script (kindOf ℓ t (value (tape t) 9))) = meetings (script (kindOf ℓ u (value (tape u) 9)))
  rw [T.kind,T.kind,all t,all u]
  have : (kindOf ℓ t (asked ℓ)).first = (kindOf ℓ u (asked ℓ)).first := decide_eq_decide.mpr (by omega)
  rw [this]; rfl

/-- **The threads of a block share its barrier's lines**, in a launch that casts. -/
theorem meets (cast : ¬Skipped ℓ program) (u : Nat) : (story h T.inputs tape).Meets u (bars (amax ℓ != 0)) where
  lines t _ p := by
    have go : (kindOf ℓ t (asked ℓ)).noop ≠ .skip := fun e => cast ((skips h t).mp e)
    change (p,Act.bar) ∈ script (kindOf ℓ t (value (tape t) 9)) ↔ _
    rw [T.kind]
    constructor
    · intro mem
      cases sort (kind_mem ..) mem with
      | bar _ hp => exact hp
    · intro hp
      have := List.all_eq_true.mp has_bars _ (kind_mem ℓ t (asked ℓ))
      simp only [Bool.or_eq_true,beq_iff_eq,go,false_or,List.all_eq_true,List.contains_iff_mem] at this
      exact this p hp
  up := by cases amax ℓ != 0 <;> decide

end Told

/-! ## Progress -/

/-- Where only records of the runs stand at a thread's rendezvous, its run ends where it has a step or has left. -/
private theorem moves (h : Host ℓ) (run : ∀ t, ∃ s, Run ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) s)
    (sub : ∀ t, runs t <+: issued t)
    (later : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (issued t))
    (met : (ℓ.prog program).Met issued) (hx : (ℓ.prog program).Executes issued G) (ad : G.Admitted) {t : Thread ℓ}
    (own : ∀ i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ u i' k' j' y ins',
      ownAt issued u i' k' j' = some (.meet l y ins') → i' < (runs u).length)
    {s : State} (hs : Run ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) s) :
    Exited ((ℓ.prog program).env t) s ∨ ∃ r z, Valid ((ℓ.prog program).env t) s r z := by
  have T := h.told sub later hx ad
  choose z run using run
  choose x _ using fun t => of_run (run t)
  obtain ⟨y,rfl⟩ := of_run hs
  have clean := (story h T.inputs (Function.update x t y)).clean (t := t) (by rw [h.threads]) plain_lines
    (fun t u _ => T.crew h _ t u) sub later met hx ad own
  exact T.steps h y (by simpa [story] using clean)

/-- **The kernel is never undefined.** -/
theorem defined (h : Host ℓ) : ¬(ℓ.prog program).Undefined := by
  rintro ⟨runs,stuck,issued,each,met,-,E,G,hx,ad⟩
  obtain ⟨t,s,run,no,own⟩ := stuck.prefix_meetings each fun t u m m' e => (Loc.meet.inj e).2.2
  choose z tail runs' eq rest using each
  exact (moves h (fun t => ⟨_,runs' t⟩) (fun t => ⟨_,(eq t).symm⟩) (fun t => Prog.issued_later (runs' t) (eq t) (rest t))
    met hx ad own run).elim no.1 fun ⟨r,z,v⟩ => no.2 r z v

/-- **A thread stopped anywhere has a next line or has left**, and runs each line once at most. -/
theorem next (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (t : Thread ℓ) :
    (runs t).length ≤ program.body.length ∧ ∀ s, Run ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) s →
      Exited ((ℓ.prog program).env t) s ∨ ∃ r z, Valid ((ℓ.prog program).env t) s r z := by
  have sub (t) : runs t <+: runs t := List.prefix_rfl
  constructor
  · obtain ⟨x,-⟩ := of_run (hr.1 t).choose_spec
    exact (follows h (h.told sub hr.later hx ad).inputs x).short
  · exact fun s hs => moves h hr.1 sub hr.later hr.2.1 hx ad (fun _ _ _ _ _ _ _ u i _ _ _ _ at_ =>
      let ⟨_,row,_⟩ := Option.bind_eq_some_iff.mp at_; (List.getElem?_eq_some_iff.mp row).1) hs

end Lachesis.Cast
