import Kernels.GemmFp4.Cross
import Kernels.GemmFp4.Tables

/-! # After barrier 2

Each subsequent record, including a step taken after supplying an
uninitialized register, preserves the table's register assertions. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

private theorem sure {r : Role} (ok : r.Ok) (ne : r.w ≠ 5) : Role.sure ⟨r.rank,r.w,true⟩ = true := by
  have mem : (⟨r.rank,r.w,true⟩ : Role) ∈ [⟨0,4,true⟩,⟨1,4,true⟩] ++ [⟨0,0,true⟩,⟨0,1,true⟩,⟨1,0,true⟩,⟨1,1,true⟩] := by
    obtain ⟨rank,w⟩ := ok
    simp at w ⊢
    omega
  exact List.all_eq_true.mp (List.all_append.trans (by rw [mma_sure,epilogue_sure]; rfl)) _ mem

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {rs : List (StepOut Loc)}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem kind_tid (h : Contract ℓ text.program) (ne : kind t ≠ 5) : t.2.val ∈ (role t true).tids := by
  have := t.2.isLt
  have := h.threads
  have what : kind t = 0 ∧ t.2.val < 32 ∨ kind t = 1 ∧ 32 ≤ t.2.val ∧ t.2.val < 128 ∨ kind t = 4 ∧ 128 ≤ t.2.val ∧ t.2.val < 160 := by
    revert ne; unfold kind; split_ifs <;> omega
  rcases what with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> simp only [Role.tids,role,e,Nat.reduceEqDiff,OfNat.ofNat_ne_zero,one_ne_zero,ite_true,ite_false,
    List.mem_range,List.mem_range'_1] <;> omega

theorem stands_fit {s : State} (h : FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands s) :
    FitsFields (index' t.2.val) (role t true).stands s := fun d v m => by
  obtain ⟨n,hn,fit⟩ := h d v m
  refine ⟨n,hn,?_⟩
  obtain ⟨a,-,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine Flow.fits_term.mpr (Eq.trans ?_ (Flow.fits_term.mp fit))
  dsimp only
  split <;> first
    | rfl
    | (unfold Role.warp; split <;> rfl)

/-- The assertion maintained at every later state. -/
def Past (t : Thread ℓ) (s : State) : Prop :=
  kind t ≠ 5 ∧ Within (role t true).worlds (index' t.2.val) s

theorem past_start (ne : kind t ≠ 5) (pc : s.pc = (role t true).gate)
    (fit : FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands s)
    (site : s.pc = 366 ∨ s.pc = 647) (v : Valid Eₜ s r z) : Past t z := by
  have all := sure (Contract.kind_role t true) ne
  change (role t true).sure = true at all
  simp only [Role.sure,Bool.and_eq_true] at all
  have step := at_barrier site v
  obtain ⟨told,pick,took⟩ := step
  have F := instr_facts (g := none) rfl took
  have next : z.pc = s.pc + 1 ∨ z.pc = 892 := by
    have cnt : (Eₜ).barCount 160 true = some 160 := by simp [Env.barCount]
    simp only [Instr.step,TState.val,show s.barId (Eₜ) (.imm 2) = some 2 by rfl,
      show 160 % 2^32 = 160 by rfl,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
      cnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at took
    rw [← (meetStep_read took).2.2]
    split <;> first | exact .inl rfl | exact .inr size.symm
  refine ⟨ne,?_⟩
  rcases next with go|stop
  · refine ⟨_,by rw [go,pc]; exact List.contains_iff_mem.mp all.1.2,fun d v mem => ?_⟩
    rw [F.regs d (by simp [Instr.dsts])]
    exact stands_fit fit d v mem
  exact ⟨[],by rw [stop]; exact List.contains_iff_mem.mp all.2,fun d v m => by cases m⟩

theorem Past.next (h : Contract ℓ text.program) (past : Past t s) (st : Next Eₜ s r z) : Past t z := by
  have all := sure (Contract.kind_role t true) past.1
  change (role t true).sure = true at all
  simp only [Role.sure,Bool.and_eq_true] at all
  have map : (role t true).setting.mapa = (Eₜ).mapa := by
    change _ = mapaOf (PTX.vol ℓ.cluster)
    rw [h.volume]; rfl
  exact ⟨past.1,Within.step (h.window t).symm map size all.1.1.1 supported_all past.2 st⟩

theorem Past.record (h : Contract ℓ text.program) (past : Past t s) (run : Issues Eₜ s rs z)
    {i : Nat} (read : rs[i]? = some r) :
    r = .fail ⟨[],[]⟩ ∨ ∃ q u v, Past t u ∧ Valid Eₜ u q v ∧ (r = q ∨ r = q.fail) := by
  induction rs generalizing s i with
  | nil => simp at read
  | cons a rs ih =>
    obtain ⟨b,step,more⟩ := run
    cases i with
    | succ i => exact ih (past.next h step) more (by simpa using read)
    | zero =>
      cases read
      rcases step with v|f
      · exact .inr ⟨_,_,_,past,v,.inl rfl⟩
      cases f with
      | error => exact .inl rfl
      | @unset _ _ _ _ full _ _ _ fill v _ =>
        obtain ⟨ne,w,mem,fit⟩ := past
        refine .inr ⟨_,{s with regs := full},_,⟨ne,w,mem,fun d val m => ?_⟩,v,.inr rfl⟩
        obtain ⟨n,hn,f⟩ := fit _ _ m
        exact ⟨n,fill _ _ hn,f⟩

theorem Past.address (h : Contract ℓ text.program) (past : Past t s)
    {g : Guard Nat} {i : Instr Nat} (site : text.program.body[s.pc]? = some (g,i)) :
    s.pc ≠ 366 ∧ s.pc ≠ 647 ∧ s.pc ≠ 646 ∧
    (mute i = true ∨ ∃ w a len q o v, aims i = some (w,a,len) ∧ s.val Eₜ a = some (place q o) ∧ Names t w q v ∧
        clear o len = true ∧ (w = .sp .shared → 1024 ≤ o ∧ o + len ≤ 33792)) := by
  have all := sure (Contract.kind_role t true) past.1
  change (role t true).sure = true at all
  simp only [Role.sure,Bool.and_eq_true] at all
  obtain ⟨five,w,mem,hw⟩ := past
  have here := Static.lines.get all.1.1.2 site
  rw [Nat.zero_add] at here
  have some' : ((role t true).worlds s.pc).isEmpty = false := by
    cases e : (role t true).worlds s.pc with
    | nil => rw [e] at mem; cases mem
    | cons _ _ => rfl
  simp only [some',Bool.false_or,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true] at here
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := here
  refine ⟨a,b,c,d.imp_right fun here => ?_⟩
  have miss := List.all_eq_true.mp here w mem
  unfold Role.misses at miss
  dsimp only at miss
  split at miss
  swap; · cases miss
  rename_i sp a len aim
  split at miss
  swap; · cases miss
  rename_i tm look
  have miss := List.all_eq_true.mp miss _ (kind_tid h five)
  have window' : (role t true).rank * PTX.ctaSharedWindow = ((ℓ.prog text.program).env t).window := (h.window t).symm
  rw [window'] at look
  obtain ⟨n,hn,eq⟩ := hw.holds.read (e := (ℓ.prog text.program).env t) (fun _ => rfl) look
  rw [← Flow.fits_term.mp eq] at hn
  generalize tm.eval (index' t.2.val) = n at miss hn
  simp only [fine,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at miss
  obtain ⟨⟨lo,cl⟩,side⟩ := miss
  have there : n = place (n / 16777216) (n % 16777216 - 1024) := by unfold place; omega
  rcases side with ⟨rfl,pr⟩ | ⟨⟨rfl,own⟩,area⟩
  · exact ⟨_,a,len,_,_,_,aim,by rw [← there]; exact hn,.pair _ pr,cl,fun e => by cases e⟩
  · refine ⟨_,a,len,_,_,t.1.val,aim,by rw [← there]; exact hn,?_,cl,fun _ => by omega⟩
    rw [own]; exact .own

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Past.address
