import Kernels.GemmFp4.Written

/-! # Only initializations and labelled contributions write the barrier area -/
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
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
include a h hr hx ad named

theorem Window.written {u o : Nat} (lo : o < 104)
    (ni : ¬ X.IsInit e) (wr : X.Writes e) (mem : X.In e (octet u o)) :
    (X.obj e = false ∧ ∃ q b n, (q,b,n) ∈ seeds0 ++ seeds5 ∧ Began stop name u q e ∧ b ≤ o ∧ o < b+8) ∨
    ∃ w, w.Real ℓ ∧ (ledger stop X name).Arr w e := by
  obtain ⟨t,m,r,f,key,row,le,put⟩ :
      ∃ (t : Thread ℓ) (m : Nat) (r : StepOut Loc) (f : Ref), name e = f.name t m ∧ (runs t)[m]? = some r ∧
        m ≤ stop t ∧ f.writes (octet u o) r := by
    cases ev : X.ev e with
    | init => exact (ni ⟨_,_,ev⟩).elim
    | own t q k x =>
      obtain ⟨m,j,rfl,key,here⟩ := Prog.own_name named ev
      obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp here
      cases x with
      | acc b =>
        simp only [Exec.In,Exec.fp,ev,Ev.fp] at mem
        simp only [Exec.Writes,Exec.acc?,ev,Option.any_some,writes_mapR] at wr
        exact ⟨t,m,r,.own k j,key,row,hx.past ev,b,hit,wr,mem⟩
      | _ => simp [Exec.Writes,acc?,ev] at wr
    | unit =>
      obtain ⟨t,m,k,j,r,b,key,row,hit,index,hb⟩ := Prog.unit_name named ev
      simp only [Access.mk.injEq] at hb
      simp only [Exec.In,Exec.fp,ev] at mem
      simp only [Exec.Writes,Exec.acc?,ev,Option.any_some] at wr
      rw [← writes_mapR name,hb.2,writes_mapR] at wr
      rw [hb.1] at mem
      exact ⟨t,m,r,.unit k j,key,row,hx.unit named index,b,hit,wr,mem⟩
  obtain ⟨c,slot,op,s,z,mark,pc,run⟩ := hx.touched h a hr ad le row put.touch
  have made : Made t (wins ℓ t) c.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
  by_cases paid : c.spot.pc ∈ payLines
  · obtain ⟨w,n,x,real,due,pay⟩ := (gives h made paid).payer h run lo put
    exact .inr ⟨w,real,n,_,real,x,due,rfl,t,m,c,f,le,slot,op,pay,key⟩
  obtain ⟨g,b,site,open'⟩ := mark rfl
  rw [pc] at site
  have ck := Static.lines.get (decoded_writes ℓ (rank t) t.2.val (pair t) c.spot.i
    (stepAt (role t true) ℓ c.spot) (data s)) site
  rw [Nat.zero_add] at ck
  have mt : mute (callAt t c.spot (data s)) = false := by
    unfold callAt
    simpa only [open',Bool.false_or,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ck).1
  obtain ⟨i,n,seed,at_,rfl,rfl,lo',hi,b,fresh⟩ := initial_write h made run mt lo put paid
  refine .inl ⟨?_,_,_,_,seed,⟨t,m,c,rfl,le,slot,op,at_,key⟩,lo',hi⟩
  have ev := Prog.ev_own named (show name e = .own t m 0 0 from key)
    (show ownAt runs t m 0 0 = some (.acc ⟨bytes t.1 i 8,.fresh b⟩) by rw [ownAt,row]; simp [fresh])
  rw [Exec.obj,acc?,ev]; rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.written
