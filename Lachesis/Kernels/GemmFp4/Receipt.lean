import Kernels.GemmFp4.Did
import Proofs.Kit.Matrix.Handoff
/-! # From a unit's signal to its phase contribution -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)
  {ls : List Loc} {op : AsyncOp} {val : Val} {upd : Upd}

include cover named in
theorem Did.signal (d : Did runs t p m r)
    (issue : (r.own[0]?).bind (·[i]?) = some (.issue op))
    (hit : (r.unit[i]?).bind (·[j]?) = some (.signal ls upd val)) :
    ∃ e g, name e = .unit t m i j ∧ name g = .own t m 0 i ∧
      X.ev g = .own t (t,m) 0 (.issue op) ∧ X.ev e = .unit g (.signal ls upd val) := by
  obtain ⟨e,ne⟩ := cover (.unit t m i j) (by rw [Prog.evAt,d.row,Option.bind_some,hit];rfl)
  obtain ⟨g,⟨fp,b⟩,ev,ng,eq⟩ := Prog.unit_ev named ne d.row hit
  refine ⟨e,g,ne,ng,Prog.ev_own named ng (by rw [ownAt,d.row];exact issue),?_⟩
  obtain ⟨rfl,eq⟩ := Access.mk.inj eq
  cases b <;> simp [Access.signal,Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact ev

theorem Did.arr {b : Word} {s : Seat} {ref : Ref} (d : Did runs t p m r)
    (real : b.Real ℓ) (due : s ∈ due b) (pay : Pays ℓ b n s t p ref) (key : name e = ref.name t m) :
    (ledger (fun t => (runs t).length) X name).arr b n (b.position s) e := by
  obtain ⟨c,slot,act,rfl⟩ := d.slot
  exact ⟨real,s,due,rfl,t,m,c,ref,(List.getElem?_eq_some_iff.mp d.row).1.le,slot,act,pay,key⟩

theorem Did.wait {b : Word} {sc : Scope} {o : Rd} (d : Did runs t p m r)
    (real : b.Real ℓ) (ask : Asks ℓ b n t p)
    (ev : X.ev e = .own t (t,m) 1 (.acc ⟨b.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) val⟩)) :
    (ledger (fun t => (runs t).length) X name).wait b n e := by
  obtain ⟨c,slot,act,rfl⟩ := d.slot
  exact ⟨real,t,m,c,(List.getElem?_eq_some_iff.mp d.row).1.le,slot,act,ask,_,_,_,ev⟩

theorem commit_call (y : Nat → Nat) : callAt t (inStep ℓ N 611) y =
    .commit (.imm (place (rank t) (empty' (N % 5)))) (some (.imm 3)) := by
  change Instr.commit (.imm (place (rank t) (empty' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5)))) _ = _
  rw [Nat.mul_comm,Nat.div_add_mod]

include h cover named in
theorem Did.commits {off : Nat} (d : Did runs t p m r)
    (call : ∀ x, callAt t p x = .commit (.imm (place (rank t) off)) (some (.imm 3)))
    (hi : off + 8 ≤ 228352) (al : off % 8 = 0) (two : i < 2) :
    ∃ e g v, name e = .unit t m i 0 ∧ name g = .own t m 0 i ∧
      X.ev g = .own t (t,m) 0 (.issue .commit) ∧
      X.ev e = .unit g (.signal (bytes (2 * pair t + i) off 8) (.mb 1 0) v) := by
  obtain ⟨s,z,run⟩ := d.took
  rw [call] at run
  obtain ⟨x,y,rfl⟩ := h.commit_record hi al run
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · obtain ⟨e,g,sg⟩ := d.signal named cover (op := .commit) (i := 0) (j := 0) (ls := bytes (2 * pair t) off 8)
      (upd := .mb 1 0) (val := x) rfl rfl
    exact ⟨e,g,x,sg⟩
  obtain ⟨e,g,sg⟩ := d.signal named cover (op := .commit) (i := 1) (j := 0) (ls := bytes (2 * pair t + 1) off 8)
    (upd := .mb 1 0) (val := y) rfl rfl
  exact ⟨e,g,y,sg⟩

theorem completed (rep : X.CompletedBy e f) (one : ¬(X.Reads e ∧ X.Writes e)) : X.Before e f :=
  .single (.inl (.inr (.inr (.inl ⟨rep,one⟩))))

end Lachesis.GemmFp4
