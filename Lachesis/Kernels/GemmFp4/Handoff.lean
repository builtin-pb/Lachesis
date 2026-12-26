import Kernels.GemmFp4.Grant

/-! # The byte communicated by the pair and the word each block stores -/
namespace Lachesis.GemmFp4
open Front
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {issued : Thread ℓ → List (StepOut Loc)}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e : E}

/-- Identify the event with the indicated stage of the performing lane's allocation. -/
def GrantAt (issued : Thread ℓ → List (StepOut Loc)) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (w : E) (stage : Thread ℓ → Nat) : Prop :=
  ∃ t i r x, (issued t)[i]? = some r ∧ Grant t r ∧
    r.own[stage t]? = some [x] ∧ X.ev w = .own t (t,i) (stage t) x

/-- Which instructions can write the byte that communicates the base and the four
bytes of the shared word. This must cover the entire issued history. -/
structure Writers (issued : Thread ℓ → List (StepOut Loc)) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  pass : ∀ w c, X.Writes w → ¬X.IsInit w → X.In w (.hand c) →
    GrantAt issued X w (fun t => if rank t = 1 then 4 else 5)
  store : ∀ w c l, l ∈ bytes c hand 4 → X.Writes w → ¬X.IsInit w → X.In w l →
    GrantAt issued X w (fun t => if rank t = 1 then 3 else 6)

variable (h : Contract ℓ text.program) {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop)
  (ad : X.Admitted) (writers : Writers issued X)
include h hx writers

private theorem pass_value {c : Nat} (wr : X.Writes e) (at_ : X.In e (.hand c)) :
    X.fp e = [.hand c] ∧ ∃ v, X.wv e = .num v ∧ v % 256 ≤ 1 := by
  by_cases init : X.IsInit e
  · obtain ⟨l,v,ev⟩ := init
    obtain rfl : .hand c = l := by simpa [Exec.In,Exec.fp,ev] using at_
    have zero : v = .num 0 := hx.events.initial_value ev
    exact ⟨by rw [Exec.fp,ev],0,by rw [Exec.wv,ev,zero],by decide⟩
  obtain ⟨t,i,r,x,_,g,stage,ev⟩ := writers.pass e c wr init at_
  obtain ⟨b,put,_,fit⟩ := g.stages h
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  obtain rfl : c = evenCta ℓ.clusters t.1 := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using at_
  refine ⟨by rw [Exec.fp,ev]; rfl,_,by rw [Exec.wv,Exec.acc?,ev]; rfl,?_⟩
  split
  · decide
  next ne =>
    have := fit.resolve_right fun odd => ne odd.1
    unfold unitCols at this
    omega

include ad

private theorem passed {c : Nat} {t : Thread ℓ} {i : Nat} {y : Val}
    (ev : X.ev e = .own t (t,i) 2 (.acc ⟨[.hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) y⟩)) : y.loaded 1 0 - 1 = 0 := by
  have rd : X.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fp : X.fp e = [.hand c] := by rw [Exec.fp,ev]; rfl
  have val : X.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  obtain ⟨w,rf⟩ := ad.wf.rf_total e (.hand c) rd (by rw [Exec.In,fp]; exact List.mem_singleton_self _)
  obtain ⟨wr,_,mem,_⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨fw,v,wv,small⟩ := pass_value h hx writers wr mem
  have ret := ad.wf.rv_wf e rd
  rw [val,fp] at ret
  rcases ret with ⟨obj,u,l,rel,eq⟩|⟨⟨n,rfl,_⟩,parts⟩
  · obtain rfl : l = .hand c := by simpa [Exec.In,fp] using (ad.wf.rf_wf _ _ _ rel).2.2.2
    rw [eq,ad.wf.rf_unique _ _ _ _ rel rf,wv] at obj
    cases obj
  have width : (X.space (.hand c)).bits = 8 := by rw [hx.events.space]; rfl
  have low := (parts w _ rf).2 0 0 (v % 256) rfl (by rw [fw]; rfl) (by rw [wv,width]; simp [Val.part,bits])
  rw [width] at low
  simp [Val.part,bits] at low
  change n % 256 - 1 = 0
  rw [low]
  omega

theorem stored_zero {c : Nat} {l : Loc} (byte : l ∈ bytes c hand 4)
    (wr : X.Writes e) (real : ¬X.IsInit e) (at_ : X.In e l) :
    X.fp e = bytes c hand 4 ∧ ∃ v, X.wv e = .num v ∧ v % 2^32 = 0 := by
  obtain ⟨t,i,r,x,row,g,stage,ev⟩ := writers.store e c l byte wr real at_
  obtain ⟨b,_,put,fit⟩ := g.stages h
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  have named : ∀ u, l ∈ bytes u hand 4 → ∃ j, l = octet u (hand+j) := by
    intro u mem
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    exact ⟨j,e.symm⟩
  have fp : X.fp e = bytes t.1 hand 4 := by rw [Exec.fp,ev]; rfl
  rw [Exec.In,fp] at at_
  obtain ⟨_,one⟩ := named c byte
  obtain ⟨_,two⟩ := named _ at_
  obtain rfl : c = t.1.val := (Prod.mk.inj (Option.some.inj (Loc.byte.inj (one.symm.trans two)).2.1)).1
  refine ⟨fp,unitCols * b,by rw [Exec.wv,Exec.acc?,ev]; rfl,?_⟩
  rcases fit with fit|⟨_,y,wait,rfl⟩
  · exact fit
  have seen : ownAt issued t i 2 0 = some (.acc ⟨[.hand (evenCta ℓ.clusters t.1)],.read
      (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩) := by
    rw [ownAt,row,Option.bind_some,wait]; rfl
  obtain ⟨q,evq⟩ := hx.prior ev (.inr ⟨rfl,by dsimp only; split <;> decide⟩) seen
  rw [passed h hx ad writers evq,Nat.mul_zero]; rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.stored_zero
