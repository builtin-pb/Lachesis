import Proofs.Kit.Barriers.Continue.Live
import Proofs.Kit.AluTotal
import Proofs.Kit.Warp.Elected
import Proofs.Kit.Warp.Slots

/-! # Local progress with only address and value checks left to the client

An omitted instruction must be executable too, even at the end of
an arbitrary partial run. Use the existence half of silent_ok,
with the format check of AluOp.exists_result. The other local ports need no facts about the data. For a meeting,
Can asks for a choice admitted by the step relation. That choice
need not be a continuation of a whole execution. The check of all
actual meetings is a separate safety obligation.
-/

namespace Lachesis.Flow.Barriers.Operands

open Front Exec.Protocol

private def quiet (i : Instr Nat) : Bool := i matches .alu .. | .approx .. | .unpack .. | .bra ..

private def localStep : Instr Nat → Bool
  | .ld .weak (.sp .param) _ _ (.imm _) | .groupCommit _ | .exit | .asyncWait _ | .fence _
  | .tcWait _ | .setmaxnreg | .relinquish | .clcQuery _ _ _ none => true
  | .barWarp (.imm m) | .shfl .idx _ _ _ (.imm 0) (.imm 31) (.imm m)
  | .vote .ballot _ _ false (.imm m) | .elect _ _ (.imm m) => m == full
  | .stmatrix _ _ _ xs => [1,2,4].contains xs.length
  | _ => false

def pending (i : Instr Nat) := !(quiet i || localStep i)

def arithmetic : Instr Nat → Bool
  | .alu o _ xs => xs.length == o.arity && o.supports AluOp.bounded
  | .approx a _ _ xs => xs.length == a.arity
  | _ => true

def allowed (d : KDecoded) (fuel : Nat) :=
  tested d fuel && d.body.all (fun x => arithmetic x.2)

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s : State} {i : Instr Nat} {g : Guard Nat}
  {sites : Array Site} {stride fuel : Nat}
  {Q : Type} [DecidableEq Q] {desc : Description Q} {plan : Schedule Q LocalWord Nat}

private theorem present (hw : ℓ.nthreads % 32 = 0) {n : Nat} (hn : n < 32) :
    ((ℓ.prog d).env t).lanes.testBit n := by
  change (ℓ.env d t.1 t.2).lanes.testBit n
  rw [KLaunch.env_lanes,List.filter_eq_self.2 (by
    intro k hk
    apply decide_eq_true
    have := List.mem_range.mp hk
    have := t.2.isLt
    omega),sum_two_pow,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

theorem load {L : Type} {e : Env Nat L} {k ds a sp sem x}
    (hv : s.val e a = some x) (hit : (e.elems sp k (List.length ds) x).isSome) :
    Can e s (.ld sem sp k ds a) := by
  let zeros : List (Val × Nat) := List.replicate ds.length (.num 0,0)
  have test : (guard (zeros.length = ds.length ∧ ∀ c ∈ zeros, Loaded k c.1 c.2) : Option Unit) = some () := by
    refine (Option.guard_eq_some' _).mpr ⟨List.length_replicate,?_⟩
    intro c hc
    rw [(List.mem_replicate.mp hc).2]
    simp [Loaded]
  obtain ⟨_,he⟩ := Option.isSome_iff_exists.mp hit
  have h : (Instr.step e s (.ld sem sp k ds a) zeros).isSome := by
    simp [Instr.step,loadStep,hv,he,test,Option.pure_def]
  obtain ⟨⟨_,_⟩,chosen⟩ := Option.isSome_iff_exists.mp h
  exact ⟨zeros,_,_,chosen⟩

theorem existsStep {L : Type} {e : Env Nat L} {c}
    (h : (Instr.step e s i c).isSome) : Can e s i := by
  obtain ⟨⟨_,_⟩,ok⟩ := Option.isSome_iff_exists.mp h
  exact ⟨c,_,_,ok⟩

private theorem matrix {e : Env Nat Loc} {k a tr xs}
    (h : ((a :: xs).mapM (s.val e)).isSome) (count : [1,2,4].contains xs.length) :
    Can e s (.stmatrix k tr a xs) := by
  obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp h
  simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
  obtain ⟨_,ha,_,hs,_⟩ := ht
  have length := List.contains_iff_mem.mp count
  apply existsStep (c := ((fun _ => none,.num 0,.num 0) : Meet))
  simp only [Instr.step,ha,hs,length,guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  cases h : e.matrixCells k tr xs.length (fun _ => none) <;>
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]

private theorem one {L : Type} {e : Env Nat L} {a}
    (h : ([a].mapM (s.val e)).isSome) : ∃ n, s.val e a = some n := by
  obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp h
  simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
  exact ⟨_,ht.choose_spec.1⟩

private theorem quiet_step {L : Type} {e : Env Nat L} (vs : ((reads i).mapM (s.val e)).isSome)
    (q : quiet i) (checked : arithmetic i) : Can e s i := by
  cases i <;> try contradiction
  case alu o d xs =>
    obtain ⟨ns,hv⟩ := Option.isSome_iff_exists.mp vs
    change xs.mapM (s.val e) = some ns at hv
    obtain ⟨len,ok⟩ := Bool.and_eq_true_iff.mp checked
    have size : xs.length = o.arity := eq_of_beq len
    obtain ⟨n,allowed⟩ := o.exists_result ok ns
    exact ⟨n,⟨[],[]⟩,(s.set d n).adv,by simp [Instr.step,hv,size,allowed,guard]⟩
  case approx f ftz d xs =>
    obtain ⟨ns,hv⟩ := Option.isSome_iff_exists.mp vs
    change xs.mapM (s.val e) = some ns at hv
    have size : xs.length = f.arity := eq_of_beq checked
    obtain ⟨n,valid⟩ := Float.holds_total f ftz ns
    let c : Float.ApproxChoice f ftz := ⟨(ns,n),valid⟩
    exact ⟨c,⟨[],[]⟩,(s.set d n).adv,by simp [Instr.step,hv,size,guard,c,Float.stepApprox]⟩
  case unpack =>
    obtain ⟨_,hv⟩ := one vs
    apply existsStep (c := ())
    simp [Instr.step,hv,Option.pure_def]
  case bra => exact ⟨(),_,_,rfl⟩

set_option maxHeartbeats 600000 in
private theorem basic (hw : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (ok : s.fault = false) (slots : Warp.slots stride d) (atPc : d.body[s.pc]? = some (g,i))
    (vs : ((reads i).mapM (s.val ((ℓ.prog d).env t))).isSome) (simple : localStep i) :
    Can ((ℓ.prog d).env t) s i := by
  let mt : Meet := (fun _ => none,.num 0,.num 0)
  fun_cases localStep i <;> simp only [localStep] at simple
  · exact load rfl (Warp.slot_footprint slots atPc)
  · exact ⟨(),_,_,rfl⟩
  · exact ⟨(),_,_,rfl⟩
  · exact ⟨(),_,_,rfl⟩
  · exact ⟨(),_,_,rfl⟩
  · apply existsStep (c := mt)
    simp [Instr.step,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  · have hwg : ((ℓ.prog d).env t).wg = some (.wg t.1 (t.2.val/128)) := rfl
    apply existsStep (c := (mt,.wg 0 0))
    simp [Instr.step,hwg,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  · have al : ((ℓ.prog d).env t).alloc = some (.alloc t.1) := rfl
    apply existsStep (c := (mt,.num 0,.num 0,false))
    simp [Instr.step,al,Env.peerWait,tcStep,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
    split <;> rfl
  · obtain ⟨_,h⟩ := one vs
    apply existsStep (c := ())
    simp [Instr.step,h,Option.pure_def]
  · obtain rfl := eq_of_beq simple
    apply existsStep (c := mt)
    simp [Instr.step,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  · obtain rfl := eq_of_beq simple
    obtain ⟨_,h⟩ := one vs
    apply existsStep (c := mt)
    simp only [Instr.step,h,Option.bind_eq_bind,Option.bind_some]
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  · obtain rfl := eq_of_beq simple
    obtain ⟨_,h⟩ := one vs
    apply existsStep (c := mt)
    simp only [Instr.step,h,Option.bind_eq_bind,Option.bind_some]
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  rotate_left
  · exact matrix vs simple
  · contradiction
  obtain rfl := eq_of_beq simple
  obtain ⟨_,el⟩ := Warp.live_winners hr
  obtain ⟨n,hn,hv⟩ := el.eligible run ok
  have hl := present (d := d) (t := t) hw hn
  exact existsStep (c := (mt,n)) (by
    simp [Instr.step,hv,hl,hn,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def])

def Needed (pending : Instr Nat → Bool) (d : KDecoded) (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (s : State) : Prop :=
  ∀ {g i}, d.body[s.pc]? = some (g,i) → g.eval ((ℓ.prog d).env t) s = some true →
    pending i → ∀ ns, (reads i).mapM (s.val ((ℓ.prog d).env t)) = some ns → Can ((ℓ.prog d).env t) s i

theorem next (ready : desc.Evidence d plan) (test : allowed d fuel)
    (slots : Warp.slots stride d) (hw : ℓ.nthreads % 32 = 0)
    (hr : (ℓ.prog d).Runs runs) (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (ok : s.fault = false) (active : Needed pending d ℓ t s) :
    Exited ((ℓ.prog d).env t) s ∨ ∃ r v, Valid ((ℓ.prog d).env t) s r v := by
  simp only [allowed,tested,Option.any_eq_true,Bool.and_eq_true] at test
  obtain ⟨⟨sites,_,pass⟩,every⟩ := test
  cases line : d.body[s.pc]? with
  | none => exact .inl line
  | some pair =>
    obtain ⟨g,i⟩ := pair
    right
    obtain ⟨hd,values⟩ := atEnd ready pass run ok line
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hd
    have hi : ((ℓ.prog d).env t).code[s.pc]? = some (g,i) := line
    cases b
    · exact ⟨_,_,(skip hi hb ok).1⟩
    apply Can.valid hi hb ok
    by_cases q : quiet i
    · exact quiet_step values q (List.all_eq_true.mp every _ (List.mem_of_getElem? line))
    by_cases simple : localStep i
    · exact basic hw hr run ok slots line values simple
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp values
    exact active line hb (by simp [pending,q,simple]) _ read

end Lachesis.Flow.Barriers.Operands
