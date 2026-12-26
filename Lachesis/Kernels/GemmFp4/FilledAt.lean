import Kernels.GemmFp4.Refill
/-! # Every byte read by a matrix unit has a fill in its own step -/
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

include h hx named inj cover
theorem Did.covers (D : Did runs t (inStep ℓ N q) m r) (hq : q ∈ ships) (hj : j < (slab (N % 5) q).2) :
    ∃ x i s, Fill X runs name t N q m x i s ∧ X.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by
  obtain ⟨ls,ld,lf,y,w,shape,_,span,_⟩ := D.loads h hq
  have far := ((slab_spans hj).inside (Nat.mod_lt _ (by decide))).1
  have make {k : Nat} {b : Access Loc Nat .unit} (here : (r.unit[0]?).bind (·[k]?) = some b) (hl : octet (other t) ((slab (N % 5) q).1 + j) ∈ b.fp) :
      ∃ x i s, Fill X runs name t N q m x i s ∧ X.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by
    obtain ⟨x,nx⟩ := cover (.unit t m 0 k) (by rw [Prog.evAt,D.row,Option.bind_some,here];rfl)
    obtain ⟨_,_,ev,_,eq⟩ := Prog.unit_ev named nx D.row here
    have fp := (Access.mk.inj eq).1
    have at_ : X.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by rw [Exec.In,Exec.fp,ev]; dsimp only; rw [fp]; exact hl
    obtain ⟨i,s,F⟩ := filled_of h hx named inj cover D hq nx here (by omega) at_
    exact ⟨x,i,s,F,at_⟩
  rcases List.mem_append.mp ((span _).mpr ⟨j,hj,rfl⟩) with hl | hl
  · exact make (k := 1) (b := ⟨ld,.copy 0⟩) (by rw [shape]; rfl) hl
  · have : lf.isEmpty = false := by cases lf <;> [cases hl; rfl]
    exact make (k := 3) (b := ⟨lf,.write .weak 0⟩) (by rw [shape]; simp [this]) hl


include a hr ad in
theorem Used.covered (U : Used X runs t N q m u o x i) (lead : Lead t (wins ℓ t))
    (lt : N < turns ℓ (pair t) * steps ℓ) :
    ∃ t' q' m' y i' s, Fill X runs name t' N q' m' y i' s ∧ kind t' = 5 ∧ wins ℓ t' ∧
      pair t' = pair t ∧ X.In y (octet u o) := by
  obtain ⟨_,D⟩ := U.did
  obtain ⟨_,_,w,_,_,D₁,ev⟩ := D.gated a h hr hx ad ((by decide : ∀ q ∈ feeds, 464 < q) q U.feed) lead lt
  obtain ⟨line,ship,j,hj,rfl⟩ := slab_cover U.span
  have due : (1 - u % 2,line) ∈ due (.full (pair t) (N % 5)) :=
    (by decide : ∀ q ∈ ships, ∀ r < 2, (r,q) ∈ GemmFp4.due (.full 0 0)) line ship _ (by omega)
  have real : Word.Real ℓ (.full (pair t) (N%5)) := ⟨h.pair_lt t,by omega⟩
  have ask : Asks ℓ (.full (pair t) (N%5)) (N/5+1) t (inStep ℓ N 464) :=
    ⟨lead.warp,lead.first,rfl,N/5,rfl,by rw [Nat.div_add_mod]⟩
  obtain ⟨t',p',ref,m',r',e,pay,D',_⟩ := handed a h hr hx ad named inj
    (D₁.wait real ask ev) (Nat.lt_succ_self _) due
  obtain ⟨w5,same,side,rfl,_⟩ := pay
  rw [Nat.div_add_mod] at D'
  have win' : wins ℓ t' := D'.won ((by decide : ∀ q ∈ ships, q ∈ single) line ship)
  obtain ⟨y,i',s',F,at_⟩ := D'.covers h hx named inj cover ship hj
  have home : other t' = u := by have := U.near; unfold other; dsimp only at side; omega
  rw [home] at at_
  exact ⟨t',line,m',y,i',s',F,w5,win',same,at_⟩

end Lachesis.GemmFp4
