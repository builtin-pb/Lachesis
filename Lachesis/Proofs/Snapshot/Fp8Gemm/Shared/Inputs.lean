import Proofs.Snapshot.Fp8Gemm.Output.Staging
import Proofs.Snapshot.Fp8Gemm.Inputs.Conclusion
import Proofs.Snapshot.Fp8Gemm.Inputs.Consume

/-! # The input stages are settled

Shared bytes from 33792 hold eight slots of A and B tiles, and nothing past them. Every write there is a numbered fill
of its slot by a multicast copy, and every read a numbered multiply's. Three orders suffice.

A fill reaches the multiply that uses it, since the multiply waits for the slot's full word. A multiply's read reaches
every later fill, since the loader waits for the slot's empty word, which the multiplies' commit signals once they are
done: the commit's signal alone carries this. Two fills of one slot are ordered by `Fill.beforeFill`, which uses the fences
the multiplying thread runs before its commit. -/
namespace Lachesis.Gemm.Shared
open Front Project Flow Traffic Inputs Iterations Reader

set_option maxRecDepth 64000

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {win : Nat → Nat → Fin 32} {u : Fin ℓ.nctas} {D : Box} {n m o home j : Nat} {t : Thread ℓ} {x y e f q : E}

/-- What a multiply reads was filled in its turn. -/
theorem supplied (team : Workers v u win) (used : UseByte v u win D n o x) : ∃ w, Fill v u win D n o w := by
  obtain ⟨t,w,pc,k,i,j,c,op,_,_,src,low,_,hit,pos,issue,_⟩ := used.use
  obtain ⟨q,_,gate,_⟩ := Inputs.consumed (fence:=.tcAfter) src hit pos issue low (.inl rfl)
  obtain ⟨lower,done⟩ := (matched team).acquired gate.visit
  obtain ⟨z,pay,_⟩ := done n (by omega) _ (due D.pair D.input D.side)
  exact (landed (D:=D) pay used.inside).imp fun _ p => p.1

/-- A fill's event is a unit's copy, or its zeros. -/
theorem fill_event (fill : Fill v u win D n o x) : ∃ i fp, (∃ r, G.ev x = .unit i ⟨fp,.copy r⟩) ∨ G.ev x = .unit i ⟨fp,.write .weak 0⟩ := by
  classical
  obtain ⟨z,pay,part⟩ := fill.marked
  obtain ⟨t,k,_,out,unit,_,row,actual,pos,flight,box⟩ := contents pay
  obtain ⟨i,fp,_,_,act,_⟩ := v.index.unitPayload row actual flight pos box part
  exact ⟨i,fp,act⟩

/-- No event reads leftover contents. -/
theorem read_value (ad : G.Admitted) (x : E) : G.rv x ≠ .leftover := by
  by_cases rd : G.Reads x
  · exact ad.rv_ne_leftover rd
  unfold Exec.rv
  cases hx : G.acc? x with
  | none => simp
  | some q =>
    obtain ⟨p,op⟩ := q
    cases op <;> simp_all [Exec.Reads,Op.reads,Op.rv?]

theorem fill_value (fill : Fill v u win D n o x) : G.wv x ≠ .leftover := by
  obtain ⟨i,fp,⟨r,ex⟩|ex⟩ := fill_event fill
  · have : G.wv x = G.rv r := by simp [Exec.wv,Exec.acc?,ex]
    rw [this]; exact read_value v.admitted r
  simp [Exec.wv,Exec.acc?,ex]

variable (v)

/-- Every write past the strips is a fill. -/
theorem filled (team : ∀ u, Workers v u win) (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (lo : 33792 ≤ j) :
    ∃ u D n o, Fill v u win D n o e ∧ D.atByte ℓ u o = octet home j := by
  obtain ⟨t,k,out,pos,hr,hit⟩ := Touch.write v.index.atName wr at_ real
  have pc := (writers h (u:=t.1) (t:=t.2) (v.run t) (v.start t) hit hr).inbound hit lo
  have ne : out ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> contradiction
  have range : 410 ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ 643 := by unfold inboundPC at pc; omega
  obtain ⟨_,role⟩ := Iterations.route v (d:=.loader) range.1 range.2 hr ne
  rcases incoming ((team t.1).load t rfl role) rfl wr pos hr hit at_ pc with ⟨small,_⟩|⟨D,n,o,fill,eq⟩
  · omega
  exact ⟨_,_,_,_,fill,eq⟩

/-- Every read past the strips is a multiply's. -/
theorem consumed (w : Output.Whole v) (team : ∀ u, Workers v u win) (rd : G.Reads e) (pure : ¬G.Writes e) (at_ : G.In e (octet home j))
    (lo : 33792 ≤ j) : ∃ u D n o, UseByte v u win D n o e ∧ D.atByte ℓ u o = octet home j := by
  have un : ¬G.IsThread e := by
    intro th
    obtain ⟨t,i,r,_,row,hit⟩ := Inspects.record v.index.atName rd th at_ pure
    obtain ⟨_,look⟩ := examines h (v.run t) (v.start t) hit row
    cases look with
    | load _ at_ => unfold loaded at at_; omega
    | poll | pointer => omega
  refine (Output.unit_reader v w.real team rd un pure at_).resolve_left fun ⟨_,_,s,_,_,hi,sh⟩ => ?_
  have := sh.small; unfold Output.strip at hi; omega

/-- **The input stages, and the bytes past them, are settled.** -/
theorem inputs (w : Output.Whole v) (team : ∀ u, Workers v u win) (lo : 33792 ≤ j) : Settled G (octet home j) := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,unit,_,xy,yx,_⟩
    by_cases wy : G.Writes y
    · obtain ⟨u,D,n,o,fx,at_⟩ := filled v team wx nx ax lo
      obtain ⟨m,fy⟩ := byAge (D := D) (team u) fx.inside wy ny (at_ ▸ ay)
      have ne : x ≠ y := by
        rintro rfl
        obtain ⟨i,fp,⟨_,ex⟩|ex⟩ := fill_event fx <;>
          exact unit ⟨i,by simp [Exec.issueOf,ex],by simp [Exec.issueOf,ex]⟩
      rcases Nat.lt_trichotomy n m with lt|rfl|gt
      · exact xy (fx.beforeFill (team u) fy lt ne)
      · exact ne (fx.unique fy)
      exact yx (fy.beforeFill (team u) fx gt ne.symm)
    obtain ⟨u,D,n,o,used,at_⟩ := consumed v w team (my.resolve_right wy) wy ay lo
    obtain ⟨m,fx⟩ := byAge (D := D) (team u) used.inside wx nx (at_ ▸ ax)
    rcases Nat.lt_or_ge n m with lt|ge
    · exact yx (used.released (team u) lt fx)
    exact xy (used.received (team u) ge fx)
  intro x y rf _
  obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  by_cases nx : G.IsInit x
  swap
  · obtain ⟨_,_,_,_,fill,_⟩ := filled v team wx nx ax lo
    exact fill_value fill
  have wy : ¬G.Writes y := by
    intro wy
    obtain ⟨_,_,_,_,fill,_⟩ := filled v team wy (by rintro ⟨_,_,ey⟩; simp [Exec.Reads,Exec.acc?,ey] at ry) ay lo
    obtain ⟨_,_,⟨_,ey⟩|ey⟩ := fill_event fill <;> simp [Exec.Reads,Exec.acc?,ey,Op.reads] at ry
  obtain ⟨u,D,n,o,used,at_⟩ := consumed v w team ry wy ay lo
  obtain ⟨z,fill⟩ := supplied (team u) used
  obtain ⟨wz,nz,_⟩ := fill.effect
  exact (v.admitted.no_read_init rf used.access.2.2.2.1 nx wz (at_ ▸ fill.hit) nz (by rintro rfl; exact wy wz)
    (used.received (team u) le_rfl fill)).elim

end

/-- `Sound.settled` on the input stages and past the layout. -/
theorem settled_inputs {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (home j : Nat) (lo : 33792 ≤ j) : Settled G (octet home j) := by
  obtain ⟨v,w⟩ := Output.whole h hr hx ad
  obtain ⟨win,team⟩ := Workers.issued v (Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements) hr.2.2 w.total
  exact inputs v w team lo

end Lachesis.Gemm.Shared
