import Proofs.Snapshot.Fp8Gemm.Defined.Aim
import Proofs.Snapshot.Fp8Gemm.Defined.Opening
import Proofs.Snapshot.Fp8Gemm.Defined.Stage
import Proofs.Snapshot.Shared.Project.Expected
import Proofs.Snapshot.Fp8Gemm.Words
import Proofs.Snapshot.Fp8Gemm.Crews
import Proofs.Snapshot.Fp8Gemm.Iterations.Common

/-! # No meeting of an epilogue warp fails

The epilogue's meetings are its barriers and matrix loads, in one order each visit. A barrier's number is fixed by its
line. A load's address turns with the visit; the lanes of a warp offer one address because the meeting's place in the
word tells the visit. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow Reader Iterations Relay

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- Both copies of the allocation's address, once loaded, are the address the grant wrote, 0. -/
def Handle {h : Host ℓ program a b c} (v : View h runs G) : Prop :=
  ∀ t : Thread ℓ, ∀ k ≤ (runs t).length,
    (818 < ((v.run t).st k).pc → ((v.run t).st k).pc ≤ 1081 → ((v.run t).st k).regs 683 = some 0) ∧
    (1087 < ((v.run t).st k).pc → ((v.run t).st k).pc ≤ 1852 → ((v.run t).st k).regs 908 = some 0)

namespace Output
variable {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {i k n : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "W" => Fin.val (Prod.snd t) / 32
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- Whether `b_scales` is a row. -/
def row (ℓ : KLaunch) : Bool := word ℓ 1304 1 != 0

theorem flag (shown : v.Shown t 20) (live : k ≤ L) (lo : 20 < ((X).st k).pc)
    (hi : ((X).st k).pc ≤ 1853) : ((X).st k).regs 31 = some (word ℓ 1304 1) := by
  obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (X) flagKept (by rw [v.start]; rfl) live lo hi
  have here : j < L := by omega
  have line : (Eₜ).code[((X).st j).pc]? = some (none,.ld .weak (.sp .param) 1 [31] (.imm 263448)) := by
    rw [pc]; exact flagAt
  have can : Project.Ready Eₜ ((X).st j) :=
    progress_ld line ((X).unfaulted (v.start t) here.le line rfl) (n := 263448) rfl (Warp.slotAt.footprint flagField)
  have real := can.valid ((X).step (List.getElem?_eq_getElem here))
  exact (keep 31 List.mem_cons_self).trans (v.loads shown flagAt flagField (by decide) rfl
    (by rwa [List.getElem?_eq_getElem here]) here pc rfl (j := 0) rfl (by decide)).1

theorem number14 (live : k ≤ L) (lo : 3 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) :
    ((X).st k).regs 14 = some t.2.val := by
  refine (X).calculate (xs := [t.2.val]) (v.start t) rfl live number copied lo hi ?_
  intro j lt pc
  have := Interval.initial (X) given (v.start t) rfl (by omega : j ≤ L) pc.le
  simp [TState.val,this.trans (Scheduler.tid_initial h)]

theorem origin (zero : Handle v) (live : k ≤ L) (lo : 1109 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1852) :
    ((X).st k).regs 930 = some (W%4*2^21) := by
  have small : t.2.val < 256 := t.2.isLt.trans_eq (Scheduler.threads h)
  have value : ∀ w < 256, (.add 32 : AluOp).apply [0,(.and 32 : AluOp).apply [(.shl 32 : AluOp).apply [w,16],6291456]] =
      w/32%4*2^21 := by decide +kernel
  rw [← value _ small]
  refine (X).calculate (v.start t) rfl live saved sum lo hi ?_
  intro j lt pc
  have one := (zero t j (by omega)).2 (by omega) (by omega)
  have two : ((X).st j).regs 914 = some ((.and 32 : AluOp).apply [(.shl 32 : AluOp).apply [t.2.val,16],6291456]) := by
    refine (X).calculate (v.start t) rfl (by omega) saved' masked (by omega) pc.le ?_
    intro r lr pr
    have three : ((X).st r).regs 913 = some ((.shl 32 : AluOp).apply [t.2.val,16]) := by
      refine (X).calculate (v.start t) rfl (by omega) saved'' shifted (by omega) pr.le ?_
      intro s ls ps
      simp [TState.val,number14 v (by omega) (by omega : 3 < ((X).st s).pc) (by omega)]
    simp [TState.val,three]
  simp [TState.val,one,two]

theorem turning (role : View.assigned t .output) (hi : i ≤ (v.book t).last) :
    (X).reach (A i) 1130 [(941,some (i%4))] := by
  refine cyclic v (d := .output) (p := 1852) (vs := fun i => [(941,some (i%4))]) role ?_ ?_ (fun _ => final) hi
  · apply prepare v (d := .output) (vs := fun i => [(941,some (i%4))]) role (init := [(14,some t.2.val)])
    · exact fun e => Relay.Calculation.move (X) (v.start t) enter_ok e (enter_formula _)
    intro k _ le pc
    change ((X).st k).pc = 1084 at pc
    exact ⟨number14 v le (by omega) (by omega),trivial⟩
  intro m _ e
  have out : turn.apply [(941,some (m%4))] = [(941,some ((m+1)%4))] := by
    rw [turn_formula]
    exact congrArg (fun z => [(941,some z)]) (Rotation.advance (d := 4) (by decide) (by decide) false m).1
  exact Relay.Calculation.move (X) (v.start t) turn_ok e out

/-- One visit passes its word's meetings, in complete and stopped runs. -/
theorem visit (shown : v.Shown t 20) (role : View.assigned t .output) (hi : i ≤ (v.book t).last) :
    ∃ j, (X).Passage (A i) j 1130 1852 ∧ (X).Score (A i) j (turnWord (row ℓ)) := by
  have value : ∀ w ≤ 1, (.setp .ne 16 false : AluOp).apply [w,0] = if (w != 0) = true then 1 else 0 := by decide
  have enter : (X).reach (A i) 1130 [(31,some (word ℓ 1304 1))] := fun le => by
    have pc := (v.header t role hi le).1
    exact ⟨pc,flag v shown le (by rw [pc]; decide) (by rw [pc]; decide),trivial⟩
  obtain ⟨f,pre,gate⟩ := Relay.Calculation.move (X) (v.start t) test_ok enter (test_formula _)
  rw [value _ h.scales.2.1] at gate
  have score := Trace.Score.of_passage pre (fun le => (enter le).1) quiet
  have jump := (X).jump_over (v.start t) fork gate
  have over : (X).Score f (f+1) [] := Trace.Score.last pre forkQuiet
  by_cases big : row ℓ
  · have on : (word ℓ 1304 1 != 0) = true := big
    simp only [on,ite_true,Nat.one_ne_zero,ite_false] at jump
    obtain ⟨j,path,_⟩ := (X).cross (i := f+1) keepRow (fun le => by rw [(jump le).1]; omega)
    have walk := (pre.join (gate.cross jump (by decide))).join path
    refine ⟨j,walk,?_⟩
    rw [big]
    exact (score.join over).join (Trace.Score.of_passage path (fun le => (jump le).1) scanRow)
  have off : (word ℓ 1304 1 != 0) = false := by simpa [row] using big
  simp only [off,Bool.false_eq_true,ite_false,ite_true] at jump
  have second (le : f+2 ≤ L) : ((X).st (f+2)).pc = 1338 :=
    (X).sequential (v.start t) (i := f+1) (fun le => (jump le).1) single (m := 1) le_rfl le
  have third (le : f+3 ≤ L) : ((X).st (f+3)).pc = 1352 :=
    ((X).branch (v.start t) past (second (by omega)) (g := none) (on := true) rfl le).1
  have direct : (X).Passage (f+1) (f+3) 1337 1352 := by
    refine ⟨by omega,by decide,fun k lo hi le => ?_,third⟩
    rcases (show k = f+1 ∨ k = f+2 by omega) with rfl|rfl
    · rw [(jump le).1]; decide
    rw [second le]; decide
  obtain ⟨j,path,_⟩ := (X).cross (i := f+3) keepOne (fun le => by rw [third le]; decide)
  have walk := ((pre.join (gate.cross jump (by decide))).join direct).join path
  refine ⟨j,walk,?_⟩
  rw [show row ℓ = false by simpa using big]
  exact ((score.join over).join (Trace.Score.unmasked short fun lt => (jump lt.le).1)).join
    (Trace.Score.of_passage path third scanOne)

/-- A record of a visit lies on the visit's path. -/
theorem inside {j : Nat} (role : View.assigned t .output) (hi : i ≤ (v.book t).last) (path : (X).Passage (A i) j 1130 1852)
    (up : k < A (i+1)) (live : k ≤ L) (entry : v.entry t ≤ L) : k ≤ j := by
  obtain ⟨q,eq,_,_,before⟩ := v.boundary t role hi entry
  by_contra! far
  have low := before j path.le (by omega) (by omega)
  exact low.ne (path.endAt (by omega))

/-- The address of a matrix load, by its line and visit. -/
theorem aimed (zero : Handle v) (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .output)
    (hi : i ≤ (v.book t).last) (lo : A i ≤ k) (up : k < A (i+1)) (live : k ≤ L) {b : Nat × Nat × Nat} (hb : b ∈ strips)
    (pc : ((X).st k).pc = b.1) : ((X).st k).regs b.2.1 = some (place W i b.2.2) := by
  obtain ⟨j,path,_⟩ := visit v (v.shown all t 20) role hi
  have small : t.2.val < 256 := t.2.isLt.trans_eq (Scheduler.threads h)
  have fix : Slice.Fixed Eₜ limits (args R t.2 i false) := by
    apply bounded h
    intro d
    split <;> omega
  have im : body.Image (X) (A i) j (args R t.2 i false) := by
    refine Slice.Fragment.project (v.start t) fix (Iterations.config h) checked ?_ (by rw [Output.lo,Output.hi]; exact path) ?_
    · refine Slice.Fragment.beginAt ?_ (init R t.2 i false)
      rw [Output.lo]
      intro le
      obtain ⟨atA,slot⟩ := turning v role hi le
      exact ⟨atA,origin v zero le (by omega) (by omega),slot⟩
    intro r _ _ _ _ d z mem
    rw [fields] at mem
    cases mem
  have := Slice.Fragment.Image.read im fix (Iterations.config h) (aims R t.2 i false b hb) lo
    (inside v role hi path up live ((v.lower t i).trans (lo.trans live))) live pc
  simpa [TState.val,Option.bind_eq_some_iff] using this

open Trace

/-- The meetings of `n` visits, after the wait for the allocation. -/
def word (ℓ : KLaunch) (n : Nat) : List Nat := 1086 :: blocks (turnWord (row ℓ)) n

theorem whole (shown : v.Shown t 20) (role : View.assigned t .output) (hi : i ≤ (v.book t).last)
    (entry : v.entry t ≤ L) : (X).Score (A i) (A (i+1)) (turnWord (row ℓ)) := by
  obtain ⟨j,path,score⟩ := visit v shown role hi
  obtain ⟨q,eq,back,le,prior⟩ := v.boundary t role hi entry
  rw [eq]
  have := score.complete path le back prior final (v := []) (by rfl) again
  rwa [List.append_nil] at this

theorem onward (role : View.assigned t .output) : unmaskedFor program.body (part t).delay 372 := by
  unfold View.assigned at role
  rw [part,role]
  exact route

/-- From dispatch through any number of visits a lane still has. -/
theorem through {p m : Nat} (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .output)
    (f : Frontier (X) p 372 m 2) (live : p < L) (entry : v.entry t ≤ L) (hi : i ≤ (v.book t).last+1) :
    (X).Score p (A i) (word ℓ i) := by
  obtain ⟨_,s,_⟩ := v.turns t role entry
  have second := Score.of_passage s.setup (fun _ => s.entry) started
  exact ((dispatched v f live (onward role)).join second).join (Score.repeatVisits fun m hm => whole v (v.shown all t 20) role (by omega) entry)

/-- What a lane of warp `w` offers at the `n`-th meeting, made at line `s`. -/
def offer (ℓ : KLaunch) (w n s : Nat) : Option Nat :=
  match strips.find? (·.1 == s) with
  | some b => some (place w ((n-1)/(turnWord (row ℓ)).length) b.2.2)
  | none => if s = 1736 then none else some (Crews.number s)

/-- A named barrier's step, and its number. -/
theorem barrier (live : k ≤ L) (clean : ((X).st k).fault = false) {b : Nat × Nat × Nat × Bool} (hb : b ∈ Crews.table)
    (pc : ((X).st k).pc = b.1) : Expected Eₜ ((X).st k) (some (Crews.number ((X).st k).pc)) := by
  have ok := List.all_eq_true.mp Crews.sites _ hb
  simp only [Crews.good,Bool.and_eq_true,beq_iff_eq] at ok
  have line := ok.1.1.2
  rw [← pc] at line
  obtain ⟨id,cnt,form⟩ := Crews.operands v live line
  have which : ((X).st k).barId Eₜ (.reg b.2.1) = some (Crews.name (Crews.six ((X).st k).pc)) := by
    simp only [TState.barId,id,Option.bind_eq_bind,Option.bind_some,Crews.number]
    cases Crews.six ((X).st k).pc <;> rfl
  have line' : (Eₜ).code[((X).st k).pc]? = some (none,.bar (.reg b.2.1) (.reg b.2.2.1) (if b.2.2.2 then .sync else .arrive)) := line
  refine ⟨_,line',rfl,Can.valid line' rfl clean ⟨((fun _ => none,.num 0,.num 0),.num 0,.num 0),?_⟩,?_⟩
  · have use (wait : Bool) : (Eₜ).barCount (Crews.count ((X).st k).pc % 2^32) wait = some (Crews.count ((X).st k).pc) := by
      unfold Crews.count
      split <;> cases wait <;> rfl
    cases b.2.2.2 <;> simp only [Instr.step,which,cnt,use,Option.bind_eq_bind,Option.bind_some] <;> exact ⟨_,_,rfl⟩
  change (Option.map Fin.val (((X).st k).barId Eₜ (.reg b.2.1)) = _ ∧ _)
  rw [which]
  refine ⟨?_,rfl⟩
  unfold Crews.number Crews.name
  cases Crews.six ((X).st k).pc <;> rfl

/-- A matrix load's step, and its address. -/
theorem load (zero : Handle v) (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .output)
    (hi : i ≤ (v.book t).last) (lo : A i ≤ k) (up : k < A (i+1)) (live : k ≤ L) (clean : ((X).st k).fault = false)
    {b : Nat × Nat × Nat} (hb : b ∈ strips) (pc : ((X).st k).pc = b.1) :
    Expected Eₜ ((X).st k) (some (place W i b.2.2)) := by
  obtain ⟨ds,line,len⟩ := ports b hb
  rw [← pc] at line
  have reg := aimed v zero all role hi lo up live hb pc
  have val : ((X).st k).val Eₜ (.reg b.2.1) = some (place W i b.2.2) := reg
  have four : b.2.2 < 4 := (by decide : ∀ b ∈ strips, b.2.2 < 4) b hb
  have small : place W i b.2.2 < 2^32 := by unfold place; omega
  refine ⟨_,line,rfl,Can.valid line rfl clean ?_,?_⟩
  · refine Front.tc_load_some (d := program) (c := t.1.val) (t := t.2.val) (a := 128*(i%4)+32*b.2.2) val ?_ (by rw [len]; omega) 0
    rw [Nat.add_zero,Nat.mod_eq_of_lt small,place]
    omega
  change ((((X).st k).val Eₜ (.reg b.2.1)).map fun u => (u+0)%2^32) = some (place W i b.2.2) ∧ _
  rw [val,Option.map_some,Nat.add_zero,Nat.mod_eq_of_lt small]
  exact ⟨rfl,rfl⟩

theorem lines : ∀ r : Bool, ∀ s ∈ 1086 :: turnWord r, s = 1736 ∨ (∃ b ∈ strips, b.1 = s) ∨
    (strips.find? (·.1 == s) = none ∧ s ≠ 1736 ∧ ∃ b ∈ Crews.table, b.1 = s) := by decide

theorem found : ∀ b ∈ strips, strips.find? (·.1 == b.1) = some b := by decide

theorem timed {p : Nat} {m : Nat} (N : Nat) (zero : Handle v) (all : Total (ℓ.prog program) runs v.name)
    (role : View.assigned t .output) (f : Frontier (X) p 372 m 2) :
    (X).Timed p (word ℓ N) (expects (word ℓ N) (offer ℓ W)) := by
  refine Timed.of_expected fun k n ge lt clean past clock site => ?_
  have mem : ((X).st k).pc ∈ 1086 :: turnWord (row ℓ) := by
    have := List.mem_of_getElem? site
    unfold word at this
    rcases List.mem_cons.mp this with e|e
    · exact e ▸ List.mem_cons_self
    obtain ⟨z,zs,yes⟩ := List.mem_flatten.mp e
    rw [(List.mem_replicate.mp zs).2] at yes
    exact List.mem_cons_of_mem _ yes
  rcases lines _ _ mem with pc|⟨b,hb,pc⟩|⟨none',ne,b,hb,pc⟩
  · have line : (Eₜ).code[((X).st k).pc]? = some (none,.tcWait false) := by rw [pc]; exact waits
    refine ⟨_,line,rfl,Can.valid line rfl clean ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩,?_⟩
    rw [pc]; rfl
  · have value : offer ℓ W n ((X).st k).pc = some (place W ((n-1)/(turnWord (row ℓ)).length) b.2.2) := by
      rw [offer,← pc,found b hb]
    rw [value]
    have hit : Trace.meeting (Eₜ).code ((X).st k).pc := by
      obtain ⟨ds,line,_⟩ := ports b hb
      rw [← pc]
      change Trace.meeting program.body b.1
      simp [Trace.meeting,line,Instr.mask]
    have range : 1130 ≤ b.1 ∧ b.1 ≤ 1852 := (by decide : ∀ b ∈ strips, 1130 ≤ b.1 ∧ b.1 ≤ 1852) b hb
    have entered : v.entry t ≤ k := by
      by_contra! early
      obtain ⟨_,_,none'⟩ := (dispatched v f (by omega) (onward role)).predict ge early lt past hit
      cases none'
    have entry := entered.trans lt.le
    obtain ⟨i,hi,lo,up⟩ := v.segment t role entered lt.le (by change 1130 ≤ _; omega) (by change _ ≤ 1852; omega)
    have before := (through v all role f (by omega) entry (i := i) (by omega)).finish (by omega) fun r l u => past l (by omega)
    have pre := (through v all role f (by omega) entry (i := i) (by omega)).le
    obtain ⟨j,at_,slot⟩ := (whole v (v.shown all t 20) role hi entry).predict lo up lt (fun r l u => past (by omega) u) hit
    have small := (List.getElem?_eq_some_iff.mp slot).1
    have size : (word ℓ i).length = 1 + (turnWord (row ℓ)).length*i := by
      simp [word,blocks,Nat.mul_comm,Nat.add_comm]
    have place' : (n-1)/(turnWord (row ℓ)).length = i := by
      rw [before,size,clock] at at_
      rw [show n-1 = j + (turnWord (row ℓ)).length*i by omega,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt small,Nat.zero_add]
    rw [place']
    exact load v zero all role hi lo up lt.le clean hb pc.symm
  have value : offer ℓ W n ((X).st k).pc = some (Crews.number ((X).st k).pc) := by
    rw [offer,none']; simp [ne]
  rw [value]
  exact barrier v lt.le clean hb pc.symm

theorem blocks_split {w : List Nat} {m n : Nat} (le : m ≤ n) : blocks w n = blocks w m ++ blocks w (n-m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left,blocks,blocks,blocks,List.replicate_add,List.flatten_append]

/-- A lane follows the word of the common number of visits as far as it goes. -/
theorem perform {p m : Nat} (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .output)
    (aligned : AlignedTurns v t n) (f : Frontier (X) p 372 m 2) :
    ∃ b, A (n+1) ≤ b ∧ (X).Score p b (word ℓ (n+1)) := by
  rcases le_or_gt L p with stopped|live
  · refine ⟨max (A (n+1)) (p+1),le_max_left ..,(Nat.le_succ _).trans (le_max_right ..),?_,by intros; omega⟩
    have := le_max_right (A (n+1)) (p+1)
    intro bound
    omega
  refine ⟨A (n+1),le_rfl,?_⟩
  rcases le_or_gt (v.entry t) L with entry|late
  · rcases le_or_gt n (v.book t).last with full|short
    · exact through v all role f live entry (by omega)
    have far := aligned.short short (Nat.lt_succ_self _)
    have up : A ((v.book t).last+1) ≤ A (n+1) := (v.grows t).monotone (by omega)
    have part := through v all role f live entry (i := (v.book t).last+1) le_rfl
    rw [show word ℓ (n+1) = word ℓ ((v.book t).last+1) ++ blocks (turnWord (row ℓ)) (n+1-((v.book t).last+1)) by
      rw [word,blocks_split (show (v.book t).last+1 ≤ n+1 by omega)]; rfl]
    exact part.truncate far (far.trans_le up) (part.le.trans up) _
  exact (dispatched v f live (onward role)).join (Score.absent (v.lower t _) late _)

/-- No meeting of an epilogue warp fails. -/
theorem clean (zero : Handle v) (all : Total (ℓ.prog program) runs v.name) (sch : (ℓ.prog program).Scheduled runs)
    (role : View.assigned t .output) (live : k ≤ L) (entered : v.entry t ≤ k)
    (lo : 1084 ≤ ((X).st k).pc) : ((X).st k).fault = false := by
  by_contra bad
  have mem := failing v live (by omega) (by simpa using bad)
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨_,_,m,z⟩ := Prologue.round v (win := win) elections t
  obtain ⟨stream,D⟩ := CLC.responses v t.1 sch
  have aligned (y : Thread ℓ) (cta : y.1.val = t.1.val) (warp : y.2.val/32 = t.2.val/32) : AlignedTurns v y stream.extra :=
    common v sch all D (show InCluster ℓ t.1 y by rw [InCluster,cta]) (role.mate cta warp)
  refine bad (Trace.agreeThrough («X» := v.run) (word := word ℓ (stream.extra+1)) («A» := expects (word ℓ (stream.extra+1)) (offer ℓ W))
    (n := v.head t (stream.extra+1)) (p := 372) (m := m+2) (c := 2) v.met ?_ live (by omega) ?_).1
  · intro y cta warp
    obtain ⟨p,f⟩ := z.allLeave y cta warp
    obtain ⟨b,le,score⟩ := perform v all (role.mate cta warp) (aligned y cta warp) f
    refine ⟨p,b,f,fun e => e ▸ le,score,?_⟩
    rw [← warp]
    exact timed v _ zero all (role.mate cta warp) f
  have inside : ((X).st k).pc = 1086 ∨ 1130 ≤ ((X).st k).pc ∧ ((X).st k).pc ≤ 1852 := by
    simp only [meetings,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  rcases inside with pc|⟨l,u⟩
  · by_contra! late
    have first := ((v.grows t).monotone (Nat.zero_le _)).trans late.le
    have := (X).past_head header (Nat.lt_of_lt_of_eq (by decide : 1129 < 1130) (v.header t role (Nat.zero_le _) (first.trans live)).1.symm) first live
    omega
  exact ((aligned t rfl rfl).endAt role entered live l u).le

end Output
end Lachesis.Gemm.Defined
