import Kernels.FA4SplitContext.StreamEmptyAlloc
import Kernels.FA4SplitContext.StreamEmptyBulk
import Kernels.FA4SplitContext.FStep

/-! # Checking every forward opcode, including failed and predicated-off steps -/
namespace Lachesis.FA4SplitContext.Verification.Foot
open Front Flow Tile
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x i n k : Nat} {r : Record} {s z : State} {env : Env Reg Location}
  {op : Instr Reg} {u : Told} {v : Pick}

private theorem issue {ls c d y}
    (h : tcIssue env s op d u v c ls y = some (r,z)) (w : Work x ls) : Shape x r := by
  simp only [tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨q,_⟩,hm,h⟩ := h
  cases h
  obtain ⟨own,_⟩ := meeting (x:=x) hm (by simp)
  refine ⟨?_,by simpa using w⟩
  intro st hs
  rcases List.mem_cons.mp hs with rfl|hs
  · simp [Own]
  exact own _ hs

private def approved : Instr Reg → Bool
  | .ld _ _ k .. | .ldNc k .. | .st _ _ k .. | .atom _ _ k .. => Nat.blt 0 k
  | .arrive _ w .. => decide (w = .sp .shared)
  | .commit _ cm => cm.isNone
  | .cpBulk dw _ _ _ _ _ cm _ => decide (dw = .sp .shared) && cm.isNone
  | .alu .. | .approx .. | .unpack .. | .bra .. | .elect .. | .fence .. | .tcLd .. | .tcSt ..
  | .shfl .. | .policy .. | .tcWait .. | .mapa .. | .setmaxnreg | .barWarp .. | .groupCommit ..
  | .asyncWait .. | .vote .. | .exit | .relinquish | .dealloc .. | .bar .. | .trap
  | .tmapReplace .. | .prefetchMap .. | .tmapAcquire .. | .mbInit .. | .waitLoop ..
  | .alloc .. | .mma .. => true
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5500000 in
private theorem lines : (List.range 5311).all (fun i => approved (lineAt i).2) = true := by
  decide +kernel

set_option maxHeartbeats 2800000 in
private theorem run (H : History c S p f a) (ht : t.1.val=1) (cls : approved op)
    (h : Instr.step (S.prog.env t) s u v op = some (r,z)) : Shape t.2.1.val r := by
  cases op <;> simp only [approved,Bool.false_eq_true,Nat.blt_eq,decide_eq_true_eq,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at cls
  case cpBulk => exact copy H ht cls.1 cls.2 h
  case commit => rw [cls] at h; exact commit H ht h
  case mma => exact mma h
  case alloc => exact grant (plain H ht).1 h
  case dealloc => exact release h
  case relinquish => exact relinquish h
  case trap => cases h
  case' bar f => cases f
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  case ld | ldNc | st =>
    obtain ⟨_,_,_,elems,h⟩ := h
    cases_type* And Exists
    subst_vars
    refine ⟨?_,by simp⟩
    intro st hs y hy
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hy
    refine ⟨element cls elems ?_,False.elim⟩
    first | exact List.fst_mem_of_mem_zipIdx hz | exact (List.of_mem_zip hz).1
  case atom | tmapReplace | mbInit | waitLoop =>
    obtain ⟨_,_,_,bytes,h⟩ := h
    cases_type* Exists And
    subst_vars
    have ne := width (by first | exact cls | decide) bytes
    simp [Shape,Own,Marked,ne]
  case arrive =>
    obtain ⟨_,_,_,b,_,_,_,_,_,_,rfl,_⟩ := h
    have ne := width (k:=8) (by decide) b
    have site := word H ht (.inl cls) b
    simp [Shape,Own,Marked,ne,site]
  case tcLd | tcSt =>
    cases_type* Exists And
    refine issue ‹_› ?_
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp [Marked]
  all_goals
    try cases_type* Exists And
    try subst_vars
    first
      | solve | simp [Shape,Own]
      | refine meeting ‹_› ?_
        simp [barEvs,Own,Marked]

private theorem actual (H : History c S p f a) (ht : t.1.val=1)
    (h : Valid (S.prog.env t) s r z) : Shape t.2.1.val r := by
  unfold Valid at h
  split at h
  next g op line =>
    obtain ⟨lt,eq⟩ := line_of H ht line
    have cls := List.all_eq_true.mp lines _ (List.mem_range.mpr lt)
    rw [eq] at cls
    rcases post_of_step h with ⟨_,_,_,did⟩|⟨_,rfl,_⟩
    · exact run H ht cls did
    simp [Shape]
  contradiction

theorem shape (H : History c S p f a) (ht : t.1.val=1)
    (hr : (H.runs t)[i]?=some r) : Shape t.2.1.val r := by
  obtain ⟨_,issue⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := Dispatch.issues_at issue hr
  rcases step with good|bad
  · exact actual H ht good
  cases bad with
  | error => simp [Shape,StepOut.fail,Own]
  | unset _ _ _ good _ => exact (actual H ht good).fail

end Lachesis.FA4SplitContext.Verification.Foot
#print axioms Lachesis.FA4SplitContext.Verification.Foot.shape
