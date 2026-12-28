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
  | .full u g => if x.2 = 616 then (.full (u+1) g,n+1) else (.empty u g,n)
  | .empty u g => (.full (2*(u/2)) g,n+1)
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
    | full u g =>
      rcases due_full due with ⟨no,_⟩ | ⟨even,rfl⟩
      · simp only [Word.awaits,ite_eq_right no]; exact ⟨real,_,(loader_waits h due no pay made).2⟩
      · exact ⟨⟨by have := real.1; omega,real.2⟩,_,(relay_waits h even pay made).2⟩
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
  /- From a wait to the one that a payer of the lap before it had passed. -/
  have back {u : Word} {j : Nat} (y : Seat) (first : ∃ q, (ledger stop X name).wait u (j+1) q ∧ X.Before q e)
      (hy : y ∈ GemmFp4.due u) (cycle : ∀ i, u ≠ .paired i) :
      ∃ q, (ledger stop X name).wait (u.awaits y j).1 (u.awaits y j).2 q ∧ X.Before q e := by
    obtain ⟨q,test,prior⟩ := first
    obtain ⟨b,arr,earlier,_⟩ := early _ _ _ test prior j (Nat.lt_succ_self j) _ (Word.position_lt hy)
    obtain ⟨p,ask,lt⟩ := hx.pulled a h hr ad named limit arr hy cycle
    exact ⟨p,ask,lt.trans (earlier.trans prior)⟩
  have pulled := hx.pulled a h hr ad named limit post due
  cases w with
  | full u g =>
    have loads (u : Nat) : (u%2,232) ∈ GemmFp4.due (.full u g) := by simp [GemmFp4.due]
    /- Round the ring from the wait for the stage to be free, in either CTA. -/
    have round {v : Nat} (same : v / 2 = u / 2) (even : u % 2 = 0)
        (free : ∃ q, (ledger stop X name).wait (.empty v g) (n+1) q ∧ X.Before q e) :
        ∃ q, (ledger stop X name).wait (.full u g) (n+1) q ∧ X.Before q e := by
      have := back (0,602) free (by simp [GemmFp4.due]) nofun
      rwa [Word.awaits,show 2*(v/2) = u by omega] at this
    rcases due_full due with ⟨no,_⟩ | ⟨even,rfl⟩
    · have free := pulled nofun
      simp only [Word.awaits,ite_eq_right no] at free
      rcases Nat.mod_two_eq_zero_or_one u with e0 | e0
      · exact round rfl e0 free
      have first := back (0,602) free (by simp [GemmFp4.due]) nofun
      have := back (u := .full (2*(u/2)) g) (1,616) first (by simp [GemmFp4.due]) nofun
      simpa [Word.awaits,show 2*(u/2)+1 = u by omega] using this
    · have := back (u := .full (u+1) g) ((u+1)%2,232) (pulled nofun) (loads _) nofun
      exact round (v := u+1) (by omega) even (by simpa [Word.awaits] using this)
  | empty u g =>
    have first := pulled nofun
    rcases Nat.mod_two_eq_zero_or_one u with e0 | e0
    · have := back (u := .full (2*(u/2)) g) (0,232) first (by simp [GemmFp4.due]) nofun
      simpa [Word.awaits,show 2*(u/2) = u by omega] using this
    have told := back (u := .full (2*(u/2)) g) (1,616) first (by simp [GemmFp4.due]) nofun
    simp only [Word.awaits,ite_true,show 2*(u/2)+1 = u by omega] at told
    simpa [Word.awaits] using back (u := .full u g) (u%2,232) told (by simp [GemmFp4.due]) nofun
  | accFull u =>
    have := back (u := .accEmpty (u/2)) (u%2,0) (pulled nofun) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),by simp⟩) nofun
    simpa [Word.awaits,Nat.div_add_mod] using this
  | accEmpty z =>
    have two : x.1 < 2 := by simpa using (Finset.mem_product.mp due).1
    have := back (u := .accFull (2*z+x.1)) (0,631) (pulled nofun) (by simp [GemmFp4.due]) nofun
    simpa [Word.awaits,show (2*z+x.1)/2 = z by omega] using this
  | paired u => obtain ⟨bad,_⟩ := pay; cases bad

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.reuse
