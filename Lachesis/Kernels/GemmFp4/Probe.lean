import Kernels.GemmFp4.Away
/-! # Read-only object operations in the barrier area are parity queries -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}
  {w : Word} {t : Thread ℓ} {p : Spot} {c : Slot} {i : Nat} {e : E}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include a h hr hx ad


theorem Window.probe {u o : Nat} (lo : o < 104) (mem : X.In e (octet u o)) (obj : X.obj e) (no : ¬X.Writes e) :
    ∃ (w : Word) (n : Nat) (t : Thread ℓ) (m : Nat) (c : Slot), w.Real ℓ ∧ Asks ℓ w n t c.spot ∧ m ≤ stop t ∧
      (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧
      ∃ sc y, X.ev e = .own t (t,m) 0 (.acc ⟨w.fp,.read (.strong .relaxed sc) (.test (.parity (n % 2 == 0))) y⟩) ∨
        ∃ rd, X.ev e = .own t (t,m) 1 (.acc ⟨w.fp,.read (.strong rd sc) (.wait (.parity (n % 2 == 0))) y⟩) := by
  obtain ⟨name,_,_,named,_⟩ := hx.events
  cases ev : X.ev e with
  | init => simp [Exec.obj,acc?,ev] at obj
  | unit _ b =>
    obtain ⟨_,op⟩ := b
    cases op <;> simp [Exec.obj,acc?,ev,Op.obj,Exec.Writes,Op.writes] at obj no
  | own t q k y =>
    obtain ⟨m,j,rfl,key,at_⟩ := Prog.own_name named ev
    obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp at_
    cases y with
    | acc b =>
      simp only [Exec.In,Exec.fp,ev,Ev.fp] at mem
      have le := hx.past ev
      have bl : Stall.examines b.op := by
        simp [Exec.obj,Exec.Writes,acc?,ev,Op.obj_mapR] at obj no
        simp [Stall.examines,obj,no]
      obtain ⟨_,run⟩ := hr.1 t
      obtain ⟨x,_⟩ := Flow.of_run run
      have lt := (List.getElem?_eq_some_iff.mp row).1
      obtain ⟨pre,eq⟩ := Flow.of_run (x.prior lt.le)
      have len := List.length_take_of_le lt.le
      have ans := (checked_prefix a h hr.issued hx ad t (List.take_prefix _ _) (len.le.trans le) pre).1
      have v := x.step row
      rw [← eq] at v
      obtain ⟨c,slot,site⟩ := next_slot h a ans v
      rw [len] at slot
      have op : c.op.isSome := by
        cases off : c.op
        · have silent := site.2
          simp only [off] at silent
          simp [silent.2 _ _ v] at hit
        rfl
      have made : Made t (wins ℓ t) c.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
      have took := did_call h a (List.mem_of_getElem? slot) op site v
      rcases Stall.reading_site v hit bl with ⟨_,_,_,_,_,_,_,rfl⟩|sites
      · simp [env_meet] at mem
      rw [show (pre.st ((runs t).take m).length).pc = c.spot.pc from site.1] at sites
      rcases sites with clu|bar|tensor|asks
      · have ins : callAt t c.spot (data (pre.st ((runs t).take m).length)) = .cluWait := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at clu
          unfold callAt; rcases clu with e|e|e <;> rw [e] <;> rfl
        rw [ins] at took
        exact (away_cluster took hit mem).elim
      · obtain ⟨id,n,valid,ins⟩ : ∃ (id : BarId) (n : Nat), (id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128) ∧
            callAt t c.spot (data (pre.st ((runs t).take m).length)) = .bar (.imm id.val) (.imm n) .sync := by
          simp only [Stall.barLines,List.mem_cons,List.not_mem_nil,or_false] at bar
          unfold callAt; rcases bar with e|e|e|e|e <;> rw [e] <;>
            first | exact ⟨2,160,.inl ⟨rfl,rfl⟩,rfl⟩ | exact ⟨1,128,.inr ⟨rfl,rfl⟩,rfl⟩
        rw [ins] at took
        exact (away_bar h valid took hit mem).elim
      · have nw : b.op.writes = false := by simpa [Exec.Writes,acc?,ev,writes_mapR] using no
        obtain ⟨zero,atT⟩ := (steps_iff tensor).mp made
        rcases atT with e|e|e <;> rw [e] at took
        · exact (away_take h zero lo took hit mem).elim
        · exact (away_leave h zero (pc := 875) (.inl rfl) took hit mem nw).elim
        exact (away_leave h zero (pc := 888) (.inr rfl) took hit mem nw).elim
      obtain ⟨w,n,real,ask⟩ := word_at h made asks
      obtain ⟨rd,sc,xx,yy,form,_⟩ := ask.record h real took
      refine ⟨w,n,t,m,c,real,ask,le,slot,op,?_⟩
      rw [form] at hit
      rcases k with _|_|k <;> rcases j with _|j <;> simp at hit
      · subst b; exact ⟨sc,xx,.inl rfl⟩
      subst b; exact ⟨sc,yy,.inr ⟨rd,rfl⟩⟩
    | _ => simp [Exec.obj,acc?,ev] at obj

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.probe
