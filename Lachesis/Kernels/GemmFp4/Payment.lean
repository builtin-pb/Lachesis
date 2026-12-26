import Kernels.GemmFp4.LedgerFloor

/-! # Every payment modifies the designated word -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc}
  {runs : Thread ℓ → List (StepOut Loc)} {w : Word} {n m i : Nat} {t : Thread ℓ} {c : Slot} {p : Spot} {e : E}

/-- The contribution is an arrival, or the signal of an issued operation. -/
def Payment (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (t : Thread ℓ) (i : Nat)
    (e : E) (fp : List Loc) (u : Upd) : Prop :=
  (∃ o sc y, X.ev e = .own t (t,i) 0 (.acc ⟨fp,.rmw (.strong (.relaxed,o) sc) u (some .ret) y⟩)) ∨
  ∃ a op y, X.ev a = .own t (t,i) 0 (.issue op) ∧ X.ev e = .unit a (.signal fp u y)

variable {fp : List Loc} {u : Upd}

theorem Payment.updated (post : Payment X t i e fp u) : Ring.Update X e u ∧ X.fp e = fp := by
  rcases post with ⟨o,sc,y,ev⟩|⟨a,op,y,_,ev⟩
  · exact ⟨⟨.thread,o,sc,some .ret,y,by rw [acc?,ev]; rfl,trivial⟩,by rw [Exec.fp,ev]; rfl⟩
  exact ⟨⟨.unit,.release,.cluster,none,y,by rw [acc?,ev]; rfl,trivial⟩,by rw [Exec.fp,ev]; rfl⟩

theorem Ref.posts.payment
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    {r : StepOut Loc} {f : Ref} (row : (runs t)[i]? = some r)
    (key : name e = f.name t i) (post : f.posts r fp u) : Payment X t i e fp u := by
  rcases post with ⟨o,sc,y,rfl,hit⟩|⟨k,j,op,y,rfl,issue,hit⟩
  · exact .inl ⟨o,sc,y,Prog.ev_own named key (by rw [ownAt,row]; exact hit)⟩
  obtain ⟨a,⟨ls,b⟩,ev,issuer,eq⟩ := Prog.unit_ev named key row hit
  have ea : X.ev a = .own t (t,i) 0 (.issue op) := Prog.ev_own named issuer (by rw [ownAt,row]; exact issue)
  obtain ⟨rfl,eq⟩ := Access.mk.inj eq
  cases b <;> simp [Access.signal,Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact .inr ⟨a,op,_,ea,ev⟩

theorem Payment.after (post : Payment X t i e fp u) (hx : Window ℓ text.program runs X stop)
    {q : E} {o sc fp' test y} (wait : X.ev q = .own t (t,m) 1
      (.acc ⟨fp',.read (.strong o sc) (.wait test) y⟩)) (lt : m < i) : X.Before q e := by
  have blocked : X.IsWait q := .inl (by rw [Exec.blocks,acc?,wait]; rfl)
  rcases post with ⟨_,_,_,ev⟩|⟨a,_,_,ea,ev⟩
  · exact .single (.inl (.inl ⟨blocked,hx.events.order wait ev (.inl lt),.inr
      ⟨.inl (by rw [Exec.Writes,acc?,ev]; rfl),.inr (.inl (fun h => h.2 (by rw [Exec.Reads,acc?,ev]; rfl)))⟩⟩))
  have issued : X.issueOf e = some a := by rw [issueOf,ev]
  exact .tail (.single (.inl (.inl ⟨blocked,hx.events.order wait ea (.inl lt),.inr
    ⟨.inr (.inr (.inl ⟨e,issued⟩)),.inr (.inl (by simp [Exec.WriteOnly,Exec.Writes,acc?,ea]))⟩⟩))) (.inl (.inr (.inl issued)))

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
include a h hr hx ad named

theorem Window.paid {f : Ref} {q : Seat}
    (real : w.Real ℓ) (hf : q ∈ due w) (le : i ≤ stop t) (slot : (tape t (wins ℓ t))[i]? = some c)
    (op : c.op.isSome) (pay : Pays ℓ w n q t c.spot f) (key : name e = f.name t i) :
    Payment X t i e w.fp (w.mode.upd (w.position q)) := by
  obtain ⟨_,row⟩ := ref_row named key
  obtain ⟨s,z,took⟩ := hx.called a h hr ad le row slot op
  exact Ref.posts.payment named row key
    (pay.record (c := c) h real hf ⟨_,List.mem_of_getElem? slot,op,rfl⟩ took)

theorem Window.update (ar : (ledger stop X name).arr w n m e) :
    Ring.Update X e (w.mode.upd m) ∧ X.fp e = w.fp := by
  obtain ⟨real,f,hf,rfl,t,i,c,r,le,slot,op,pay,key⟩ := ar
  exact (hx.paid a h hr ad named real hf le slot op pay key).updated

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.update
