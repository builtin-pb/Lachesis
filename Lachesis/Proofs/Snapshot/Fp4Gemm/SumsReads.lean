import Proofs.Snapshot.Fp4Gemm.SumsUnits

/-! # What each access of a multiply's unit reads

By its index in the unit of the lead's `j`-th multiply of step `k` in CTA `q` of the pair: `Did.readA` (0), `Did.readB` (1 and 2), `Did.readSum` (3, where
the multiply is not the turn's first), `Did.readFactorsA` (`first j k`), `Did.readFactorsB` (`first j k + 1`) and `Did.writeSum` (`first j k + 2`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)
open Cells

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {i j j' k k' m m' n n' p q u o : Nat} {r r' : StepOut Loc} {e g x y w : E} {l : Loc}

/-! ## A unit's accesses -/

/-- A unit's read of shared memory runs in the CTA whose bytes it reads. -/
theorem read_cta {fp : List Loc} {y : Val} {X : Ev Loc} (v : View ℓ runs G) (ev : G.ev e = .unit g ⟨fp,.read .weak (.feed .src) y⟩)
    (own : G.ev g = .own t (t,m) 0 X) (at_ : fp[0]? = some (octet u o)) :
    G.ctaOf e = u := by
  obtain ⟨l,ls,rfl⟩ := List.exists_cons_of_ne_nil (l := fp) (by rintro rfl; cases at_)
  cases at_
  simp [Exec.ctaOf,Exec.thOf,ev,own,octet_home v]

theorem at_step (hk : k < steps ℓ) : (i * steps ℓ + k) % steps ℓ = k ∧ (i * steps ℓ + k) / steps ℓ = i := by
  have : 0 < steps ℓ := by omega
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hk],by rw [Nat.mul_add_div this,Nat.div_eq_of_lt hk,Nat.add_zero]⟩

/-- **Access 0 of a multiply's unit**: the 32 bytes of its group of terms in each of the block's 128 rows of `A`. -/
theorem _root_.Lachesis.Fp4.Did.readA (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, v.name e = .unit t m q 0 ∧ G.operand? e = some .src ∧ (G.fp e).length = 128 * 32 ∧ ∀ a < 128, ∀ c < 32,
      Supplied G e (32 * a + c) (two ℓ (tensor ℓ program 2) (M ℓ) (128 * (2 * tileRow ℓ (pair t) i + q) + a) (32 * (4 * k + j) + c)) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := made_work on D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' W (p := 0) (by rw [U.row]; rfl)
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; exact rowsAt_length,fun a ha c hc => ?_⟩
  have s := at_step (i := i) hk
  exact rows_supplied W D hk few iss hq (line := 257) (b := bufA ((i * steps ℓ + k) % 5)) (a := 128 * (2 * tileRow ℓ (pair t) i + q)) (by decide) ⟨rfl,rfl⟩ (by
    funext p; unfold brought tileRow; dsimp only; rw [s.1,s.2]; exact congrArg (numberAt _ _ _ _ · p) (show 256 * _ + 128 * q = _ by omega)) (by unfold bufA; omega) ev ha hc

/-- **Accesses 1 and 2**: those bytes of the tile's rows of `B`, the first half in the pair's first CTA, the second in the other. -/
theorem _root_.Lachesis.Fp4.Did.readB (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) {h : Nat} (hh : h < 2) :
    ∃ e, v.name e = .unit t m q (1+h) ∧ G.operand? e = some .src ∧ (G.fp e).length = 128 * 32 ∧ G.ctaOf e % 2 = h ∧ ∀ a < 128, ∀ c < 32,
      Supplied G e (32 * a + c) (two ℓ (tensor ℓ program 4) (N ℓ) (256 * tileCol ℓ (pair t) i + 128 * h + a) (32 * (4 * k + j) + c)) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := made_work on D.made
  obtain ⟨_,x₀,x₁,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨y,here⟩ : ∃ y, (r.unit[q]?).bind (·[1+h]?) = some (feed (rowsAt (2 * pair t + h) (bufB ((i * steps ℓ + k) % 5)) j) .src y) := by
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact ⟨x₀,by rw [U.row]; rfl⟩
    · exact ⟨x₁,by rw [U.row]; rfl⟩
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' W here
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; exact rowsAt_length,?_,fun a ha c hc => ?_⟩
  · have : G.ctaOf e = 2 * pair t + h := read_cta v ev (v.index.own iss D.row (by rw [U.own]; exact replicate_at hq)) (rowsAt_get (p := 0) (c := 0) (by decide) (by decide))
    exact (congrArg (fun c : Nat => c % 2) this).trans (by dsimp only; omega)
  · have s := at_step (i := i) hk
    exact rows_supplied W D hk few iss hh (line := 266) (b := bufB ((i * steps ℓ + k) % 5)) (a := 256 * tileCol ℓ (pair t) i + 128 * h) (by decide) ⟨rfl,rfl⟩ (by
      unfold brought; dsimp only; rw [s.1,s.2]; rfl) (by unfold bufB; omega) ev ha hc

/-- **The factors of `A`**, one cell a row of the block. -/
theorem _root_.Lachesis.Fp4.Did.readFactorsA (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, v.name e = .unit t m q (first j k) ∧ G.operand? e = some .tmem ∧ (G.fp e).length = 128 ∧ ∀ a < 128,
      Filled G e a fun d => scale ℓ (tensor ℓ program 6) (M ℓ) (128 * (2 * tileRow ℓ (pair t) i + q) + a) (4 * (4 * k + j) + d) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := made_work on D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' W U.ends.1
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; simp [factorCellsA],fun a ha => ?_⟩
  have s := at_step (i := i) hk
  have := cell_filled W D at_ hq iss (f := j) (c := j) (a := a) (b := a / 32) (line := 279) (y' := 2 * tileRow ℓ (pair t) i + q) (o₀ := a) (by omega)
    (by unfold reader; rw [ite_eq_left few]) ha (by omega) few (by decide) ⟨by unfold chunkOf; rw [ite_eq_left few]; rfl,rfl⟩
    (by unfold brought; dsimp only; rw [s.1,s.2]; rfl) ev (by simp [factorCellsA,ha])
  rwa [show 32 * (a / 32) + a % 32 = a by omega] at this

/-- **The factors of `B`**, a cell for each of the tile's 256 rows, four times over. -/
theorem _root_.Lachesis.Fp4.Did.readFactorsB (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, v.name e = .unit t m q (first j k + 1) ∧ G.operand? e = some .tmem ∧ (G.fp e).length = 4 * 256 ∧ ∀ a < 4, ∀ c < 256,
      Filled G e (256 * a + c) fun d => scale ℓ (tensor ℓ program 8) (N ℓ) (256 * tileCol ℓ (pair t) i + c) (4 * (4 * k + j) + d) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := made_work on D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' W U.ends.2.1
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by
    rw [Exec.fp,ev]; exact grid_length (f := fun p j' => Loc.cell (2 * pair t + q) (32 * p + j' % 32) (480 + 8 * j + j' / 32)),fun a ha c hc => ?_⟩
  have s := at_step (i := i) hk
  have here : (factorCellsB (2 * pair t + q) (480 + 8 * j))[256 * a + c]? = some (.cell (2 * pair t + q) (32 * a + c % 32) (480 + 8 * j + c / 32)) :=
    grid_get (f := fun p j' => Loc.cell (2 * pair t + q) (32 * p + j' % 32) (480 + 8 * j + j' / 32)) ha hc
  have go {line : Nat} (ship : line ∈ ships) (which : c / 128 = 0 ∧ line = 291 ∨ c / 128 = 1 ∧ line = 301) :=
    cell_filled W D at_ hq iss (f := 4 + 2 * j + c / 128) (c := j) (a := 32 * a + c % 32) (b := c / 32 % 4) (line := line) (base := tensor ℓ program 8) (lines := N ℓ)
      (y' := 2 * tileCol ℓ (pair t) i + c / 128) (o₀ := 256 * a + c) (by omega)
      (by unfold reader; rw [ite_eq_right (by omega)]; omega) (by omega) (by omega) few ship (by
        unfold chunkOf
        rw [ite_eq_right (by omega)]
        rcases which with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> rw [z]
        · rw [ite_eq_left (by omega)]; exact ⟨by simp only [slab]; omega,rfl⟩
        · rw [ite_eq_right (by omega)]; exact ⟨by simp only [slab]; omega,rfl⟩)
      (by rcases which with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> rw [z] <;> (unfold brought; dsimp only; rw [s.1,s.2]; rfl)) ev (by rw [here]; congr 2; omega)
  have := if half : c < 128 then go (line := 291) (by decide) (.inl ⟨by omega,rfl⟩) else go (line := 301) (by decide) (.inr ⟨by omega,rfl⟩)
  rwa [show 128 * (2 * tileCol ℓ (pair t) i + c / 128) + (32 * (c / 32 % 4) + (32 * a + c % 32) % 32) = 256 * tileCol ℓ (pair t) i + c by omega] at this

/-- **The last access**: the write of the block's sums, a row after another; the unit makes no other. -/
theorem _root_.Lachesis.Fp4.Did.writeSum (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ w g, ∃ z : Nat, v.name w = .unit t m q (first j k + 2) ∧ v.name g = .own t m 0 q ∧ G.ev w = .unit g ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩ ∧
      ∀ x p, v.name x = .unit t m q p → G.Writes x → x = w := by
  obtain ⟨_,_,_,_,_,z,_,U⟩ := D.parts at_ hq
  obtain ⟨w,g,X,name,iss,ev,fp,op⟩ := D.unit_at W U.ends.2.2
  obtain ⟨fp',op'⟩ := X
  have := op_write op
  dsimp only at this fp
  subst this fp
  refine ⟨w,g,z,name,iss,ev,fun x p nx wr => v.index.inj (nx.trans ?_ |>.trans name.symm)⟩
  obtain ⟨us',b,hu',hb,_,wb,_⟩ := v.index.unitAt nx D.row
  obtain rfl := Option.some.inj (U.row.symm.trans hu')
  have wr := wb.mp wr
  congr 1
  rcases U.adds with ⟨rfl,e⟩ | ⟨e,_,rfl⟩ <;> rw [e] <;> rcases p with _ | _ | _ | _ | _ | _ | _ | p <;> simp at hb <;> first | rfl | (subst hb; cases wr)

/-- A write of a multiply's work is its unit's last access. -/
theorem Cells.Work.wrote (W : Whole T) {o : AsyncOp} {X : Access Loc E .unit} (work : Work T t i k n q o x X) (at_ : sums[j]? = some n) (hq : q < 2)
    (wr : G.Writes x) : ∃ m r, Did T t ⟨1,i,1,k,n⟩ m r ∧ v.name x = .unit t m q (first j k + 2) := by
  obtain ⟨m,r,g,D,iss,_,ev⟩ := work.made
  obtain ⟨w,_,_,nw,_,_,only⟩ := D.writeSum W at_ hq
  obtain ⟨_,_,_,nx,_⟩ := D.hits iss ev
  obtain rfl := only _ _ nx wr
  exact ⟨m,r,D,nw⟩

theorem sumCells_get {d a c : Nat} (ha : a < 128) (hc : c < 256) : (sumCells u d)[256 * a + c]? = some (.cell u a (d + c)) :=
  grid_get (f := fun r c => Loc.cell u r (d + c)) ha hc
theorem mem_sumCells {d : Nat} : l ∈ sumCells u d ↔ ∃ a < 128, ∃ c < 256, l = .cell u a (d + c) := by
  simp [sumCells,eq_comm]

/-- The multiplies of a turn in the order of `4k + j`. -/
theorem sums_order (h' : sums[j']? = some n') (h : sums[j]? = some n) (lt : 4 * k' + j' < 4 * k + j) : (⟨1,i,1,k',n'⟩ : Spot) < ⟨1,i,1,k,n⟩ := by
  have := (sums_line h).2.2.2; have := (sums_line h').2.2.2
  have up := sums_rise h' h
  rcases Nat.lt_or_ge k' k with l | l
  · earlier
  · obtain rfl : k' = k := by omega
    have : n' < n := by omega
    earlier

/-- The multiply before another of its turn: `4k + j` numbers them. -/
theorem before_it (hj : sums[j]? = some n) (more : ¬(j = 0 ∧ k = 0)) : ∃ j' k' n', sums[j']? = some n' ∧ 4 * k' + j' + 1 = 4 * k + j ∧ k' ≤ k ∧
    (⟨1,i,1,k',n'⟩ : Spot) < ⟨1,i,1,k,n⟩ := by
  obtain ⟨_,above,below,few⟩ := sums_line hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact ⟨3,k-1,604,rfl,by omega,by omega,sums_order (j' := 3) (k' := k-1) rfl hj (by omega)⟩
  · obtain ⟨n',h⟩ : ∃ n', sums[j-1]? = some n' := ⟨_,List.getElem?_eq_getElem (l := sums) (show j - 1 < 4 by omega)⟩
    exact ⟨j-1,k,n',h,by omega,le_rfl,sums_order h hj (by omega)⟩

/-- **Access 3**, where the multiply is not the turn's first: the running sum, every cell from the write of the multiply before it. -/
theorem _root_.Lachesis.Fp4.Did.readSum (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (more : ¬(j = 0 ∧ k = 0)) :
    ∃ e, v.name e = .unit t m q 3 ∧ G.operand? e = some .acc ∧ G.fp e = sumCells (2 * pair t + q) (208 * (i % 2)) ∧
      ∀ {j' k' n' : Nat} {m' : Nat} {r' : StepOut Loc} {w : E}, 4 * k' + j' + 1 = 4 * k + j → sums[j']? = some n' → Did T t ⟨1,i,1,k',n'⟩ m' r' →
        v.name w = .unit t m' q (first j' k' + 2) → ∀ l, G.In e l → G.rf w l e := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  rcases U.adds with ⟨_,e⟩ | ⟨_,y,rfl⟩
  · unfold first at e; rw [ite_eq_right more] at e; cases e
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' W (p := 3) (by rw [U.row]; rfl)
  have workE := D.work at_ hq iss ev
  have fpe : G.fp e = sumCells (2 * pair t + q) (208 * (i % 2)) := by rw [Exec.fp,ev]
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,fpe,fun {j' k' n' m' r' w} prev at' D' nw l hl => ?_⟩
  obtain ⟨w₁,g₁,z,nw₁,iss₁,evw,_⟩ := D'.writeSum W at' hq
  obtain rfl := one_write nw nw₁
  have workW := D'.work at' hq iss₁ evw
  have ww : G.Writes w := by rw [workW.writes]; rfl
  have re : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have ne : w ≠ e := fun h => by rw [h,workE.writes] at ww; cases ww
  obtain ⟨_,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,_,few'⟩ := sums_line at'
  have lt := sums_order (i := i) (k := k) (k' := k') at' at_ (by omega)
  have hl' := hl
  rw [Exec.In,fpe] at hl'
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_sumCells.mp hl'
  have inW : G.In w (.cell (2 * pair t + q) a (208 * (i % 2) + c)) := by rw [Exec.In,Exec.fp,evw]; exact hl'
  have ax : Of T (2 * pair t + q) a (208 * (i % 2) + c) ((2*i+1 : Nat) : WithTop Nat) w := ⟨inW,ha,.sum at' workW hq rfl ⟨by omega,by omega⟩ (.inl ⟨_,rfl⟩)⟩
  have ay : Of T (2 * pair t + q) a (208 * (i % 2) + c) ((2*i+1 : Nat) : WithTop Nat) e := ⟨hl,ha,.sum at_ workE hq rfl ⟨by omega,by omega⟩ (.inr ⟨more,_,rfl⟩)⟩
  obtain ⟨w',rf⟩ := v.admitted.wf.rf_total e _ re hl
  suffices w' = w by rwa [this] at rf
  refine turn_source W ax ay ww ne (Exec.BasePath.reach (workW.pipe workE lt (sum_pipe (.inl rfl) (.inr rfl) (.inl rfl)))) rf fun κ use wr lo hi => ?_
  obtain rfl : κ = _ := le_antisymm hi lo
  obtain ⟨_,_,use⟩ := use
  generalize hκ : ((2*i+1 : Nat) : WithTop Nat) = κ at use
  cases use with
  | grant => have := lift_inj.mp (hκ.trans Nat.cast_zero.symm); omega
  | free => exact absurd hκ (WithTop.coe_ne_top)
  | load => have := lift_inj.mp hκ; omega
  | fill _ _ _ _ col => omega
  | use _ _ _ col => omega
  | @sum t₂ i₂ k₂ j₂ n₂ q₂ _ Y at₂ work two home col op =>
    obtain rfl : i₂ = i := by have := lift_inj.mp hκ; omega
    obtain rfl := lead_one T workE.lead work.lead (by omega)
    obtain rfl : q₂ = q := by omega
    have opY := (sum_op op).2.resolve_right fun o => by rw [work.writes,o.2] at wr; cases wr
    obtain ⟨_,_,_,few₂⟩ := sums_line at₂
    rcases Nat.lt_trichotomy (4 * k₂ + j₂) (4 * k' + j') with l | same | l
    · exact .inr (.inl (Exec.BasePath.reach (work.pipe workW (sums_order at₂ at' l) (sum_pipe (.inl opY.1) (.inl rfl) (.inl opY.1)))))
    · obtain ⟨rfl,rfl⟩ : k₂ = k' ∧ j₂ = j' := by omega
      cases at'.symm.trans at₂
      obtain ⟨m₂,r₂,D₂,nx⟩ := work.wrote W at' hq wr
      obtain ⟨rfl,rfl⟩ := D₂.same D'
      exact .inl (one_write nx nw)
    rcases Nat.eq_or_lt_of_le (show 4 * k + j ≤ 4 * k₂ + j₂ by omega) with same | l
    · obtain ⟨rfl,rfl⟩ : k = k₂ ∧ j = j₂ := by omega
      cases at_.symm.trans at₂
      obtain ⟨g₂,i₁,i₂⟩ := work.same workE
      exact (v.admitted.noThinAir e (.tail (.single (.inr (.inl ⟨⟨g₂,i₂,i₁⟩,fun h => (by rw [workE.writes] at h; cases h),wr⟩))) (.inr (.inr ⟨_,rf⟩)))).elim
    · exact .inr (.inr (Exec.BasePath.reach (workE.pipe work (sums_order at_ at₂ l) (sum_pipe (.inr rfl) (.inl opY.1) (.inr opY.1)))))

/-- The turn's first multiply reads no sum. -/
theorem _root_.Lachesis.Fp4.Did.nothing (D : Did T t ⟨1,i,1,0,n⟩ m r) (at_ : sums[0]? = some n) (hq : q < 2) (name : v.name w = .unit t m q p) (same : G.SameUnit e w) :
    G.operand? e ≠ some .acc := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨rfl,_⟩ := U.adds.resolve_right fun ⟨e,_⟩ => by cases e
  obtain ⟨g,ie,iw⟩ := same
  obtain ⟨_,g',_,_,iss,evw,_⟩ := D.unit name
  obtain rfl : g = g' := by rw [Exec.issueOf,evw] at iw; exact (Option.some.inj iw).symm
  obtain ⟨X,ev⟩ : ∃ X, G.ev e = .unit g X := by
    cases ev : G.ev e with
    | unit f X => rw [Exec.issueOf,ev] at ie; exact ⟨X,by rw [Option.some.inj ie]⟩
    | _ => rw [Exec.issueOf,ev] at ie; cases ie
  obtain ⟨us',p',b,_,hu',at',_,op⟩ := D.hits iss ev
  rw [← Option.some.inj (U.row.symm.trans hu')] at at'
  have := congrArg Op.operand? op
  rw [Valid.operand_mapR,Valid.operand_mapR] at this
  rw [Exec.operand?,Exec.acc?,ev]
  change X.op.operand? ≠ _
  rw [this]
  rcases p' with _ | _ | _ | _ | _ | _ | p' <;> simp at at' <;> subst at' <;> exact fun e => by cases e

end Lachesis.Fp4
