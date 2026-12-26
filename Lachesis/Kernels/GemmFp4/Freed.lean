import Kernels.GemmFp4.FillBefore

/-! # A loader waits for the last use of its tile -/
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
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem Did.won (d : Did runs t p m r) (line : p.pc ∈ single) : wins ℓ t := by
  obtain ⟨c,hc,op,rfl⟩ := d.slot
  exact chose (List.mem_of_getElem? hc) op line

include a h hr hx ad named inj
theorem handed {b : Word} {z : Seat}
    (wait : (ledger (fun t => (runs t).length) X name).wait b n w)
    (lt : k < n) (due : z ∈ due b) :
    ∃ t p ref m r e, Pays ℓ b k z t p ref ∧ Did runs t p m r ∧ name e = ref.name t m ∧
      (X.MorallyStrong e w → X.Obs e w) := by
  have full := Window.full hx
  have rules := full.rules a h hr ad named inj (fun _ => le_rfl)
  obtain ⟨e,ar,_,path⟩ := ((rules.good ad w).wait wait).reached k lt _ (Word.position_lt due)
  obtain ⟨_,z',due',pos,t,m,c,ref,le,slot,op,pay,key⟩ := ar
  obtain rfl := Word.position_inj due' due pos
  obtain ⟨r,row⟩ := ref_row named key
  exact ⟨_,_,_,_,_,_,pay,⟨row,⟨_,slot,op,rfl⟩,full.called a h hr ad le row slot op⟩,key,path⟩

include cover in
theorem Fill.freed (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (lt : N < turns ℓ (pair t) * steps ℓ) (stage : N' % 5 = N % 5) (less : N' < N) :
    ∃ t' m' r' e j w b odd y z, Did runs t' (inStep ℓ N' 611) m' r' ∧ Lead t' (wins ℓ t') ∧ pair t' = pair t ∧
      X.ev j = .own t' (t',m') 0 (.issue .commit) ∧ X.ev e = .unit j (.signal (bytes t.1.val (empty' (N % 5)) 8) (.mb 1 0) z) ∧
      (X.MorallyStrong e w → X.Obs e w) ∧
      X.ev w = .own t (t,b) 1 (.acc ⟨bytes t.1.val (empty' (N % 5)) 8,.read (.strong .acquire .cluster) (.wait (.parity odd)) y⟩) ∧ X.po w i := by
  have own := own_eq t; have rl := rank_lt t; have pl := h.pair_lt t
  obtain ⟨_,D⟩ := F.did
  have late : 238 < q := (by decide : ∀ q ∈ ships, 238 < q) q F.ship
  have made : Made t (wins ℓ t) (inStep ℓ N 238) :=
    (calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩
  obtain ⟨b,rb,ltb,A⟩ := D.prior a h hr hx ad made (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨s,z,run⟩ := A.took
  change Flow.Took _ _ (GemmFp4.wait .acquire .cluster 221 (place (rank t)
    (empty' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5))) (((N / steps ℓ * steps ℓ + N % steps ℓ) / 5 + 1) % 2)) _ _ at run
  rw [Nat.div_add_mod'] at run
  obtain ⟨x,y,shape⟩ := wait_steps (h.mbar (t := t) (.own) (by unfold empty';omega) (by unfold empty';omega)) run
  have bit : ((N / 5 + 1) % 2 % 2 == 1) = (N/5 % 2 == 0) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; omega
  rw [bit] at shape
  obtain ⟨w,ev⟩ := hx.own_event (t:=t) (i:=b) (k:=1) (j:=0)
    (x := .acc ⟨(Word.empty t.1.val (N%5)).fp,.read (.strong .acquire .cluster)
      (.wait (.parity ((N/5 % 2) == 0))) y⟩)
    (by rw [ownAt,A.row,Option.bind_some,shape];rfl)
  have real : Word.Real ℓ (.empty t.1.val (N%5)) := ⟨by omega,by omega⟩
  have ask : Asks ℓ (.empty t.1.val (N%5)) (N/5) t (inStep ℓ N 238) :=
    ⟨w5,rfl,.inl ⟨by rw [Nat.div_add_mod]; exact lt,by rw [Nat.div_add_mod]⟩⟩
  obtain ⟨t',p',ref,m',r',e,pay,D',ne,path⟩ := handed a h hr hx ad named inj (z := (0,611)) (k := N'/5)
    (A.wait real ask ev) (by omega) (by simp [due])
  obtain ⟨w4,r0,same,rfl,rfl⟩ := pay
  have same : pair t' = pair t := by omega
  rw [← stage,Nat.div_add_mod] at D'
  have win := D'.won (by decide : 611 ∈ single)
  obtain ⟨sg,j,v,ns,_,issue,sig⟩ := D'.commits h named cover commit_call
    (by unfold empty'; omega) (by unfold empty'; omega) (show t.1.val % 2 < 2 by omega)
  have eq : sg = e := inj (ns.trans ne.symm)
  subst sg
  rw [show 2 * pair t' + t.1.val % 2 = t.1.val by omega,stage] at sig
  exact ⟨t',m',r',e,j,w,b,_,y,v,D',⟨w4,r0,win⟩,same,issue,sig,path,ev,hx.upTo.order ev F.issue (.inl ltb)⟩

end Lachesis.GemmFp4
