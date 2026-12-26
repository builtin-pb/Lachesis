import Kernels.GemmFp4.Area
import Kernels.GemmFp4.Ring.Loose

/-! # Data bytes do not carry object state

An asynchronous copy can write a value from another location. Its source must be a
source operand, so we can induct over execution precedence on data bytes alone. -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

theorem soft_space {l : Loc} {V : Vars} (s : Soft l) :
    V.spaceOf l ≠ .local ∧ V.spaceOf l ≠ .tmem := by
  rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact s.elim | simp [Vars.spaceOf]
  split <;> simp

theorem soft_initial {l : Loc} {ℓ : KLaunch} {d : KDecoded} (s : Soft l) :
    (ℓ.init d l).obj = false := by
  cases l with
  | byte n p o =>
    unfold KLaunch.init Loc.init
    cases p with
    | none => dsimp only; split <;> [rfl; (split <;> rfl)]
    | some _ => rfl
  | heap k b =>
    change (match (ℓ.allocs[k]?).bind (·.init b) with | some n => Val.num n.val | none => .leftover).obj = false
    split <;> rfl
  | _ => exact s.elim

theorem data_defined {I : Ids} {E : Type} {X : Exec I E} {e : E} {op : Σ p, Op E p}
    (act : X.acc? e = some op) (mv : moves op.2) (ans : NumericRead X e) :
    op.2.defined := by
  obtain ⟨p,o⟩ := op
  change moves o = true at mv
  cases o with
  | read s use v =>
    obtain ⟨n,num⟩ := ans (by rw [Reads,act]; rfl) (by
      rw [obj,act]
      cases use <;> first | rfl | contradiction)
    simp [rv,act] at num
    cases use <;> first | contradiction | simp [Op.defined,num,Val.obj]
  | write | copy => rfl
  | _ => contradiction

private theorem not_word {l : Loc} {u o : Nat} (s : Soft l) (lo : o + 8 ≤ 104)
    (mem : l ∈ bytes u o 8) : False := by
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp mem
  exact soft_out (by omega) s

theorem own_soft {owner pc : Nat} {ls : List Loc} {o : Op Empty .thread} (tag : Own pc owner ls o)
    {l : Loc} (s : Soft l) (mem : l ∈ ls) : moves o := by
  cases tag with
  | data _ mv => exact mv
  | word lo => exact (not_word s lo mem).elim
  | sync count =>
    cases List.mem_singleton.mp mem
    cases l <;> contradiction
  | cells cs => obtain ⟨_,_,_,rfl⟩ := cs _ mem; exact s.elim
  | _ => cases List.mem_singleton.mp mem; exact s.elim

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e : E} {l : Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad

theorem unit_soft {g : E} {b : Access Loc E .unit} (ev : X.ev e = .unit g b)
    (s : Soft l) (mem : l ∈ b.fp) : moves b.op := by
  rcases unit_kind a h hr hx ad ev with mv|⟨_,_,eq,lo,_⟩
  · exact mv.1
  rw [eq] at mem
  exact (not_word s lo mem).elim

theorem soft_moved (s : Soft l) (mem : X.In e l) {op : Σ p, Op E p}
    (act : X.acc? e = some op) : moves op.2 := by
  cases ev : X.ev e with
  | init => simp [acc?,ev] at act
  | unit g b =>
    rw [acc?,ev] at act
    cases act
    exact unit_soft a h hr hx ad ev s (by simpa [Exec.In,fp,ev] using mem)
  | own t q k x =>
    cases x with
    | acc b =>
      simp only [acc?,ev,Option.some.injEq] at act
      cases act
      rw [moves_mapR]
      exact own_soft (owned_event a h hr hx ad ev).choose_spec s (by simpa [Exec.In,fp,ev,Ev.fp] using mem)
    | _ => simp [acc?,ev] at act

theorem soft_write (s : Soft l) (mem : X.In e l) (wr : X.Writes e) : (X.wv e).obj = false := by
  induction e using Ring.before_induction ad (Window.full hx).events.finite_noninitial generalizing l
  rename_i e ih
  cases ev : X.ev e with
  | init l' v =>
    have eq : l = l' := by simpa [Exec.In,fp,ev] using mem
    subst l'
    rw [wv,ev,hx.initial_value ev]
    exact soft_initial s
  | own t q k x =>
    cases x with
    | acc b =>
      obtain ⟨ls,o⟩ := b
      have mv : moves o := own_soft (owned_event a h hr hx ad ev).choose_spec s (by simpa [Exec.In,fp,ev,Ev.fp] using mem)
      cases o with
      | read | write => simp [wv,acc?,ev,Op.mapR,Val.obj]
      | _ => contradiction
    | _ => simp [Writes,acc?,ev] at wr
  | unit g b =>
    obtain ⟨ls,o⟩ := b
    have mv : moves o := unit_soft a h hr hx ad ev s (by simpa [Exec.In,fp,ev] using mem)
    cases o with
    | read | write => simp [wv,acc?,ev,Val.obj]
    | copy r =>
      obtain ⟨ls',v,src⟩ := copy_source a h hr hx ad ev
      have rd : X.Reads r := by rw [Reads,acc?,src]; rfl
      have hb : X.Before r e := .single (.inr (.inl ⟨⟨g,by rw [issueOf,src],by rw [issueOf,ev]⟩,
        by simp [Writes,acc?,src,Op.writes],wr⟩))
      have sr : ∀ b ∈ ls', Soft b := by
        rcases unit_kind a h hr hx ad src with ⟨_,⟨soft,_⟩|⟨_,bad⟩⟩|⟨_,_,_,_,bad⟩
        · exact soft
        · exact (bad rfl).elim
        contradiction
      have num := (ad.wf.rv_wf r rd).number
      obtain ⟨n,val⟩ := num (by
        intro w b rf
        obtain ⟨write,_,from_,here⟩ := ad.wf.rf_wf _ _ _ rf
        have soft := sr b (by simpa [Exec.In,fp,src] using here)
        by_cases ini : X.IsInit w
        · obtain ⟨c,y,hc⟩ := ini
          have eq : b = c := by simpa [Exec.In,fp,hc] using from_
          subst c
          rw [wv,hc,hx.initial_value hc]
          exact soft_initial soft
        exact ih w (.head (.inr (.inr ⟨b,rf⟩)) hb) ini soft from_ write)
      simp [wv,acc?,ev,val,Val.obj]
    | _ => contradiction

theorem secure_soft (s : Soft l) (order : ¬X.RaceAt l)
    (life : (ℓ.prog text.program).Complete runs → ∀ {y}, X.Remote y l → X.InLifetime (X.home l) y) :
    Secure X l ((ℓ.prog text.program).Complete runs) := by
  have out : X.space l ≠ .local ∧ X.space l ≠ .tmem := by rw [hx.space]; exact soft_space s
  refine ⟨order,?_,?_,?_,fun _ _ _ _ => out.1,life,?_⟩
  · intro r w rf _
    obtain ⟨wr,_,mem,_⟩ := ad.wf.rf_wf _ _ _ rf
    exact ⟨soft_write a h hr hx ad s mem wr,fun bad => (bad.elim out.1 out.2).elim⟩
  · intro y _ _ here ans op act
    exact data_defined act (soft_moved a h hr hx ad s here act) ans
  · intro x y co _ obj _ _ mem _
    exact Bool.false_ne_true ((soft_write a h hr hx ad s mem (ad.wf.co_wf _ _ co).1).symm.trans obj)
  intro _ y wr _ mem _
  have hn := soft_write a h hr hx ad s mem wr
  generalize X.wv y = v at hn ⊢
  cases v <;> first | rfl | contradiction

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.secure_soft
