import Kernels.GemmFp4.Payment

/-! # Reusing a word requires its preceding phase -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc}
  {runs : Thread ℓ → List (StepOut Loc)} {w : Word} {n m i : Nat} {t : Thread ℓ} {c : Slot} {p : Spot} {e : E} {x : Seat}

/-- What a seat of a word waited for before it pays lap `n`: the lap of another word. -/
def Word.awaits (x : Seat) (n : Nat) : Word → Word × Nat
  | .full z g => (.empty (2*z+x.1) g,n) | .empty u g => (.full (u/2) g,n+1)
  | .accFull u => (.accEmpty (u/2),n) | .accEmpty z => (.accFull (2*z+x.1),n+1) | .paired u => (.paired u,n)

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (limit : ∀ t, stop t ≤ (runs t).length)
include a h hr hx ad named limit

theorem Window.pulled
    (post : (ledger stop X name).arr w n (w.position x) e) (due : x ∈ due w)
    (turns : ∀ u, w ≠ .paired u) :
    ∃ q, (ledger stop X name).wait (w.awaits x n).1 (w.awaits x n).2 q ∧ X.Before q e := by
  obtain ⟨real,f,hf,pos,t,i,c,r,le,slot,op,pay,key⟩ := post
  have fx : f = x := Word.position_inj hf due pos
  subst f
  have made : Made t (wins ℓ t) c.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
  obtain ⟨real',p',asks,made',lt⟩ : (w.awaits x n).1.Real ℓ ∧ ∃ p', Asks ℓ (w.awaits x n).1 (w.awaits x n).2 t p' ∧ Made t (wins ℓ t) p' ∧ p' < c.spot := by
    cases w with
    | full z g =>
      have two : x.1 < 2 := by rcases due_full due with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      exact ⟨⟨by have := real.1; omega,real.2⟩,_,(loader_waits h due pay made).2⟩
    | empty u g => exact ⟨⟨by have := real.1; omega,real.2⟩,_,(mma_waits h pay made).2⟩
    | accFull u => exact ⟨by have : u < 2 * crowd ℓ := real; change u/2 < crowd ℓ; omega,_,(filler_waits pay made).2⟩
    | accEmpty z =>
      have two : x.1 < 2 := by simpa using (Finset.mem_product.mp due).1
      exact ⟨by have : z < crowd ℓ := real; change 2*z+x.1 < 2 * crowd ℓ; omega,_,(epilogue_waits due pay made).2⟩
    | paired u => exact (turns u rfl).elim
  obtain ⟨q,_,ask,before,_,_,_,ev⟩ := hx.waited (name := name) a h hr ad limit real' asks made' slot le lt
  exact ⟨q,ask,(hx.paid a h hr ad named real hf le slot op pay key).after hx ev before⟩


theorem Window.reuse (post : (ledger stop X name).arr w (n+1) m e)
    (early : (ledger stop X name).Earlier X e) :
    ∃ q, (ledger stop X name).wait w (n+1) q ∧ X.Before q e := by
  obtain ⟨_,x,due,rfl,_,_,_,_,_,_,_,pay,_⟩ := id post
  have via {y : Seat} {j : Nat} {u : Word}
      (first : ∃ q, (ledger stop X name).wait u (j+1) q ∧ X.Before q e)
      (hy : y ∈ GemmFp4.due u) (cycle : ∀ i, u ≠ .paired i)
      (eq : u.awaits y j = (w,n+1)) :
      ∃ q, (ledger stop X name).wait w (n+1) q ∧ X.Before q e := by
    obtain ⟨q,test,prior⟩ := first
    obtain ⟨b,arr,earlier,_⟩ := early _ _ _ test prior j (Nat.lt_succ_self j) _ (Word.position_lt hy)
    obtain ⟨p,ask,lt⟩ := hx.pulled a h hr ad named limit arr hy cycle
    rw [eq] at ask
    exact ⟨p,ask,lt.trans (earlier.trans prior)⟩
  cases w with
  | full z g =>
    refine via (u := .empty (2*z+x.1) g) (j := n) (y := (0,611))
      (hx.pulled a h hr ad named limit post due nofun) (by simp [GemmFp4.due]) nofun ?_
    simp [Word.awaits]
    rcases due_full due with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  | empty u g =>
    refine via (u := .full (u/2) g) (j := n+1) (y := (u%2,257))
      (hx.pulled a h hr ad named limit post due nofun)
      ((by decide : ∀ q < 2, (q,257) ∈ GemmFp4.due (.full 0 0)) _ (Nat.mod_lt _ (by decide))) nofun ?_
    simp [Word.awaits,Nat.div_add_mod]
  | accFull u =>
    refine via (u := .accEmpty (u/2)) (j := n) (y := (u%2,0))
      (hx.pulled a h hr ad named limit post due nofun)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),by simp⟩) nofun ?_
    simp [Word.awaits,Nat.div_add_mod]
  | accEmpty z =>
    refine via (u := .accFull (2*z+x.1)) (j := n+1) (y := (0,628))
      (hx.pulled a h hr ad named limit post due nofun) (by simp [GemmFp4.due]) nofun ?_
    have two : x.1 < 2 := by simpa using (Finset.mem_product.mp due).1
    simp [Word.awaits]; omega
  | paired u => obtain ⟨bad,_⟩ := pay; cases bad

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.reuse
