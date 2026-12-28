import Kernels.GemmFp4.Freed

/-! # An old read or fill comes before the next load -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u k n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem picks_one {v : Nat} (same : t.1.val = t'.1.val) (big : 4 ≤ v)
    (w : kind t = v) (w' : kind t' = v) (win : wins ℓ t) (win' : wins ℓ t') : t = t' := by
  have warp : t.2.val / 32 = t'.2.val / 32 := by
    unfold kind at w w'; split_ifs at w w' <;> omega
  rw [wins,decide_eq_true_eq,GemmFp4.elected,same,warp] at win
  rw [wins,decide_eq_true_eq,GemmFp4.elected] at win'
  exact Prod.ext (Fin.ext same) (Fin.ext (by omega))

theorem plain_issue (own : X.ev i = .own t (t,m) k (.issue .bulkMb)) : X.tcgen05 i = false := by rw [Exec.tcgen05,own]; rfl

include a h hr hx ad named inj cover
/-- **A read comes before every later fill.** -/
theorem Used.filled (U : Used X runs t' N' q' m' u o y i') (w4 : kind t' = 4) (r0 : rank t' = 0) (win : wins ℓ t')
    (F : Fill X runs name t N q m x i s) (w5 : kind t = 5) (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : t.1.val = u) (stage : N' % 5 = N % 5) (less : N' < N) : X.Cause y x := by
  obtain ⟨t₂,m₂,r₂,e,j,w,u₀,_,odd,z,g,D₂,⟨w4',r0',win'⟩,same,issue,sig,path,ev,wi⟩ := F.freed a h hr hx ad named inj cover w5 lt stage less
  have rl := rank_lt t
  have same' : pair t' = pair t := by rw [← U.near,← at_]; rfl
  have one : t' = t₂ := by
    have a := home_even r0; have b := home_even r0'
    exact picks_one (by omega) (by decide) w4 w4' win win'
  subst one
  obtain ⟨_,D⟩ := U.did
  obtain ⟨op,com,own⟩ := U.issue
  have before : X.po i' j := hx.upTo.order own issue (.inl (D.lt D₂ (step_lt (.inr ⟨rfl,(by decide : ∀ q ∈ feeds, q < 602) q' U.feed⟩))))
  have done : X.CompletedBy y e := Issued.reported ⟨U.unit,by rw [asyncOp,own]⟩ U.access.mem com before (by rw [asyncOp,issue]) (by rw [issueOf,sig])
  have near : X.ctaOf e = X.ctaOf w := by rw [signal_cta hx issue sig,hx.own_cta ev];rfl
  subst at_
  exact U.access.before F.access (fun e => U.reads (e ▸ F.writes.1)) (done.reach.path ((signal_heard sig ev near path).trans
    (path_plain wi (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)))) F.unit

/-- **A fill comes before every later fill**: the loader waits for its own stage to have been loaded before it loads it again. -/
theorem Fill.filled (F' : Fill X runs name t' N' q' m' y i' e) (w5' : kind t' = 5) (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : t'.1.val = t.1.val) (stage : N' % 5 = N % 5) (less : N' < N) (ne : y ≠ x) : X.Cause y x := by
  obtain ⟨_,D⟩ := F.did
  have own := own_eq t; have pl := h.pair_lt t; have rl := rank_lt t; have five := Nat.div_add_mod N 5
  have late : 227 < q := (by decide : ∀ q ∈ ships, 227 < q) q F.ship
  have made : Made t (wins ℓ t) (inStep ℓ N 227) :=
    (calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩
  obtain ⟨_,_,before,A⟩ := D.prior a h hr hx ad made (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨w,_,_,_,wait,ev,acq,_⟩ := A.hears h hx (name := name) (b := .full t.1.val (N%5)) (k := N/5) ⟨by omega,by omega⟩
    ⟨rfl,.inl ⟨w5,by rw [five]; exact lt,by rw [five]⟩⟩
  obtain rfl := acq (by decide : 227 ∈ heeds)
  rw [← at_,← stage] at wait ev
  have heard := F'.heard a h hr hx ad named inj w5' wait (by omega) ev at_.symm
  have x' := F.access; rw [← at_] at x'
  exact F'.access.before x' ne (F'.done.reach.path (heard.trans
    (path_plain (hx.upTo.order ev F.issue (.inl before)) (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)))) F.unit

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Fill.filled
