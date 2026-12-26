import Kernels.GemmFp4.RingAccess
import Kernels.GemmFp4.Refilled
import Kernels.GemmFp4.FilledAt

/-! # No races between copies and matrix reads in the five input stages -/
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

theorem Fill.loc (F : Fill X runs name t N q m x i s) (mem : X.In x (octet u o)) :
    other t = u ∧ Spans (N%5) o 1 := by
  obtain ⟨_,hj,eq⟩ := F.span _ mem
  obtain ⟨rfl,rfl⟩ := octet_inj.mp eq
  exact ⟨rfl,slab_spans hj⟩

include inj in
theorem Fill.one (F : Fill X runs name t N q m x i s) (w5 : kind t = 5) (win : wins ℓ t)
    (F' : Fill X runs name t' N q' m' y i' e) (w5' : kind t' = 5) (win' : wins ℓ t')
    (hx : X.In x (octet u o)) (hy : X.In y (octet u o)) : X.SameUnit x y := by
  obtain ⟨j,hj,e₁⟩ := F.span _ hx
  obtain ⟨j',hj',e₂⟩ := F'.span _ hy
  obtain ⟨a,b⟩ := octet_inj.mp e₁; obtain ⟨a',b'⟩ := octet_inj.mp e₂
  obtain rfl := slab_one (Nat.mod_lt _ (by decide)) F.ship F'.ship hj hj' (b.symm.trans b')
  have one : t = t' := by
    have rl := rank_lt t; have rl' := rank_lt t'; have o := own_eq t; have o' := own_eq t'
    exact picks_one (by unfold other at a a'; omega) (by decide) w5 w5' win win'
  subst one
  obtain ⟨_,D⟩ := F.did; obtain ⟨_,D'⟩ := F'.did
  obtain ⟨rfl,_⟩ := D.same D'
  obtain rfl := inj (F.issued.trans F'.issued.symm)
  exact ⟨_,F.unit,F'.unit⟩

include a h hr hx ad

include named inj cover in
theorem ring_refilled (lo : 33792 ≤ o) : X.Refilled (octet u o)
    (fun N x => X.In x (octet u o) ∧ ∃ t q m i s, Fill X runs name t N q m x i s ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 5 ∧ wins ℓ t)
    (fun N x => ∃ t q m i, Used X runs t N q m u o x i ∧ N < turns ℓ (pair t) * steps ℓ ∧ Lead t (wins ℓ t)) := by
  have five (N : Nat) : N % 5 < 5 := Nat.mod_lt _ (by decide)
  exact {
    cover := fun at_ mem real => (ring_access a h hr hx ad named inj cover lo at_ mem real).imp
      (fun ⟨t,N,q,m,i,s,F⟩ => ⟨N,at_,t,q,m,i,s,F⟩) fun ⟨t,N,q,m,i,U⟩ => ⟨N,t,q,m,i,U⟩
    write := fun ⟨at_,_,_,_,_,_,F,_⟩ =>
      ⟨at_,(by rintro ⟨_,_,init⟩; have := F.unit; rw [issueOf,init] at this; cases this),F.writes⟩
    read := fun ⟨_,_,_,_,U,_⟩ => U.reads
    one := fun ⟨ax,_,_,_,_,_,F,_,w5,win⟩ ⟨ay,_,_,_,_,_,F',_,w5',win'⟩ _ => F.one inj w5 win F' w5' win' ax ay
    again := fun less ⟨ax,_,_,_,_,_,F,_,w5,_⟩ ⟨ay,_,_,_,_,_,F',lt,w5',_⟩ ne =>
      have ⟨ux,sx⟩ := F.loc ax; have ⟨uy,sy⟩ := F'.loc ay
      F.filled a h hr hx ad named inj cover w5 F' w5' lt (ux.trans uy.symm) (sx.one (five _) (five _) sy) less ne
    used := fun le ⟨ax,_,_,_,_,_,F,_,w5,_⟩ ⟨_,_,_,_,U,lt,lead⟩ =>
      have ⟨ux,sx⟩ := F.loc ax
      F.used a h hr hx ad named inj w5 U lead lt ux (sx.one (five _) (five _) U.span) le
    freed := fun less ⟨_,_,_,_,U,_,lead⟩ ⟨ay,_,_,_,_,_,F,lt,w5,_⟩ =>
      have ⟨uy,sy⟩ := F.loc ay
      U.filled a h hr hx ad named inj cover lead.warp lead.first lead.won F w5 lt uy (U.span.one (five _) (five _) sy) less
    filled := fun ⟨t,_,_,_,U,lt,lead⟩ => by
      obtain ⟨t',q,m,y,i,s,F,w5,win,same,at_⟩ := U.covered a h hr hx ad named inj cover lead lt
      exact ⟨y,at_,t',q,m,i,s,F,by rw [same];exact lt,w5,win⟩ }

include named inj cover in
theorem Used.source (U : Used X runs t N q m u o x i) (lead : Lead t (wins ℓ t))
    (lt : N < turns ℓ (pair t) * steps ℓ) (rf : X.rf w (octet u o) x) :
    ∃ t' q' m' i' s, Fill X runs name t' N q' m' w i' s ∧ kind t' = 5 ∧ wins ℓ t' ∧ other t' = u := by
  obtain ⟨at_,t',q',m',i',s,F,_,w5,win'⟩ := (ring_refilled a h hr hx ad named inj cover
    (U.span.inside (Nat.mod_lt _ (by decide))).1).source ad rf ⟨t,q,m,i,U,lt,lead⟩
  exact ⟨t',q',m',i',s,F,w5,win',(F.loc at_).1⟩

theorem ring_safe (far : 33792 ≤ o) : ¬X.RaceAt (octet u o) := by
  obtain ⟨nm,inj,cover,named,_⟩ := id hx
  exact (ring_refilled a h hr hx ad named inj cover far).race

/-- The heap and the epilogue's staging buffers. -/
def OutputBuffer (l : Loc) : Prop :=
  (∃ i j, l = .heap i j) ∨ ∃ u o, l = octet u o ∧ 1024 ≤ o ∧ o < 33792

theorem buffer_safe {l : Loc} (order : ∀ {l}, OutputBuffer l → ¬X.RaceAt l)
    (soft : Soft l) : ¬X.RaceAt l := by
  apply bytes_safe a h hr hx ad _ soft
  rintro l (ext|⟨u,o,rfl,lo⟩)
  · exact order (.inl ext)
  rcases lt_or_ge o 33792 with small|far
  · exact order (.inr ⟨_,_,rfl,lo,small⟩)
  exact ring_safe a h hr hx ad far

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.ring_safe
#print axioms Lachesis.GemmFp4.Used.source
