import Kernels.GemmFp4.SumsCopy
/-! # What each access of a multiply's unit reads

By its index in the unit of the lead's `j`-th multiply of step `k` in CTA `q` of the pair: `Did.readA` (0), `Did.readB` (1 and 2), `Did.readSum` (3, where
the multiply is not the turn's first), `Did.readFactorsA` (`first j k`), `Did.readFactorsB` (`first j k + 1`) and `Did.writeSum` (`first j k + 2`). -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Cells
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b p : Nat} {p' : Spot}
  {e f g g' x y w : E} {o : Nat} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

  {l : Loc}

/-! ## A unit's accesses -/

include hx in
/-- A unit's read of shared memory runs in the CTA whose bytes it reads. -/
theorem read_cta {fp : List Loc} {y : Val} {X : Ev Loc} (ev : G.ev e = .unit g ⟨fp,.read .weak (.feed .src) y⟩)
    (own : G.ev g = .own t (t,m) 0 X) (at_ : fp[0]? = some (octet u o)) :
    G.ctaOf e = u := by
  obtain ⟨l,ls,rfl⟩ := List.exists_cons_of_ne_nil (l := fp) (by rintro rfl; cases at_)
  cases at_
  simp [Exec.ctaOf,Exec.thOf,ev,own,octet_home hx]

theorem at_step (hk : k < steps ℓ) : (i * steps ℓ + k) % steps ℓ = k ∧ (i * steps ℓ + k) / steps ℓ = i := by
  have : 0 < steps ℓ := by omega
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hk],by rw [Nat.mul_add_div this,Nat.div_eq_of_lt hk,Nat.add_zero]⟩

section
include adm h hr hx ad key inj total
/-- **Access 0 of a multiply's unit**: the 32 bytes of its group of terms in each of the block's 128 rows of `A`. -/
theorem _root_.Lachesis.GemmFp4.Did.readA (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, nm e = .unit t m q 0 ∧ G.operand? e = some .src ∧ (G.fp e).length = 128 * 32 ∧ ∀ a < 128, ∀ c < 32,
      Supplied G e (32 * a + c) (two ℓ (tensor ℓ text.program 2) (M ℓ) (128 * (2 * tileRow ℓ (pair t) i + q) + a) (32 * (4 * k + j) + c)) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' key total (p := 0) (by rw [U.row]; rfl)
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; exact rowsAt_length,fun a ha c hc => ?_⟩
  have s := at_step (i := i) hk
  exact rows_supplied adm h hr hx ad key inj total D hk few iss hq (line := 244) (b := bufA ((i * steps ℓ + k) % 5)) (a := 128 * (2 * tileRow ℓ (pair t) i + q)) (by decide) ⟨rfl,rfl⟩ (by
    funext p; unfold brought tileRow; dsimp only; rw [s.1,s.2]; exact congrArg (numberAt _ _ _ _ · p) (show 256 * _ + 128 * q = _ by omega)) (by unfold bufA; omega) ev ha hc

/-- **Accesses 1 and 2**: those bytes of the tile's rows of `B`, the first half in the pair's first CTA, the second in the other. -/
theorem _root_.Lachesis.GemmFp4.Did.readB (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) {side : Nat} (hh : side < 2) :
    ∃ e, nm e = .unit t m q (1+side) ∧ G.operand? e = some .src ∧ (G.fp e).length = 128 * 32 ∧ G.ctaOf e % 2 = side ∧ ∀ a < 128, ∀ c < 32,
      Supplied G e (32 * a + c) (two ℓ (tensor ℓ text.program 4) (N ℓ) (256 * tileCol ℓ (pair t) i + 128 * side + a) (32 * (4 * k + j) + c)) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨_,x₀,x₁,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨y,here⟩ : ∃ y, (r.unit[q]?).bind (·[1+side]?) = some (feed (rowsAt (2 * pair t + side) (bufB ((i * steps ℓ + k) % 5)) j) .src y) := by
    rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
    · exact ⟨x₀,by rw [U.row]; rfl⟩
    · exact ⟨x₁,by rw [U.row]; rfl⟩
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' key total here
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; exact rowsAt_length,?_,fun a ha c hc => ?_⟩
  · have : G.ctaOf e = 2 * pair t + side := read_cta hx ev (Prog.ev_own key iss (by rw [ownAt,D.row,Option.bind_some,U.own]; exact replicate_at hq)) (rowsAt_get (p := 0) (c := 0) (by decide) (by decide))
    exact (congrArg (fun c : Nat => c % 2) this).trans (by dsimp only; omega)
  · have s := at_step (i := i) hk
    exact rows_supplied adm h hr hx ad key inj total D hk few iss hh (line := 253) (b := bufB ((i * steps ℓ + k) % 5)) (a := 256 * tileCol ℓ (pair t) i + 128 * side) (by decide) ⟨rfl,rfl⟩ (by
      unfold brought; dsimp only; rw [s.1,s.2]; rfl) (by unfold bufB; omega) ev ha hc

/-- **The factors of `A`**, one cell a row of the block. -/
theorem _root_.Lachesis.GemmFp4.Did.readFactorsA (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, nm e = .unit t m q (first j k) ∧ G.operand? e = some .tmem ∧ (G.fp e).length = 128 ∧ ∀ a < 128,
      Filled G e a fun d => scale ℓ (tensor ℓ text.program 6) (M ℓ) (128 * (2 * tileRow ℓ (pair t) i + q) + a) (4 * (4 * k + j) + d) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' key total U.ends.1
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; simp [factorCellsA],fun a ha => ?_⟩
  have s := at_step (i := i) hk
  have := cell_filled adm h hr hx ad key inj total D at_ hq iss (f := j) (c := j) (a := a) (b := a / 32) (line := 266) (y' := 2 * tileRow ℓ (pair t) i + q) (o₀ := a) (by omega)
    (by unfold reader; rw [ite_eq_left few]) ha (by omega) few (by decide) ⟨by unfold chunkOf; rw [ite_eq_left few]; rfl,rfl⟩
    (by unfold brought; dsimp only; rw [s.1,s.2]; rfl) ev (by simp [factorCellsA,ha])
  rwa [show 32 * (a / 32) + a % 32 = a by omega] at this

/-- **The factors of `B`**, a cell for each of the tile's 256 rows, four times over. -/
theorem _root_.Lachesis.GemmFp4.Did.readFactorsB (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ e, nm e = .unit t m q (first j k + 1) ∧ G.operand? e = some .tmem ∧ (G.fp e).length = 4 * 256 ∧ ∀ a < 4, ∀ c < 256,
      Filled G e (256 * a + c) fun d => scale ℓ (tensor ℓ text.program 8) (N ℓ) (256 * tileCol ℓ (pair t) i + c) (4 * (4 * k + j) + d) := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨_,_,(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' key total U.ends.2.1
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,by
    rw [Exec.fp,ev]; exact grid_length (f := fun p j' => Loc.cell (2 * pair t + q) (32 * p + j' % 32) (480 + 8 * j + j' / 32)),fun a ha c hc => ?_⟩
  have s := at_step (i := i) hk
  have here : (factorCellsB (2 * pair t + q) (480 + 8 * j))[256 * a + c]? = some (.cell (2 * pair t + q) (32 * a + c % 32) (480 + 8 * j + c / 32)) :=
    grid_get (f := fun p j' => Loc.cell (2 * pair t + q) (32 * p + j' % 32) (480 + 8 * j + j' / 32)) ha hc
  have go {line : Nat} (ship : line ∈ ships) (which : c / 128 = 0 ∧ line = 278 ∨ c / 128 = 1 ∧ line = 288) :=
    cell_filled adm h hr hx ad key inj total D at_ hq iss (f := 4 + 2 * j + c / 128) (c := j) (a := 32 * a + c % 32) (b := c / 32 % 4) (line := line) (base := tensor ℓ text.program 8) (lines := N ℓ)
      (y' := 2 * tileCol ℓ (pair t) i + c / 128) (o₀ := 256 * a + c) (by omega)
      (by unfold reader; rw [ite_eq_right (by omega)]; omega) (by omega) (by omega) few ship (by
        unfold chunkOf
        rw [ite_eq_right (by omega)]
        rcases which with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> rw [z]
        · rw [ite_eq_left (by omega)]; exact ⟨by simp only [slab]; omega,rfl⟩
        · rw [ite_eq_right (by omega)]; exact ⟨by simp only [slab]; omega,rfl⟩)
      (by rcases which with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> rw [z] <;> (unfold brought; dsimp only; rw [s.1,s.2]; rfl)) ev (by rw [here]; congr 2; omega)
  have := if half : c < 128 then go (line := 278) (by decide) (.inl ⟨by omega,rfl⟩) else go (line := 288) (by decide) (.inr ⟨by omega,rfl⟩)
  rwa [show 128 * (2 * tileCol ℓ (pair t) i + c / 128) + (32 * (c / 32 % 4) + (32 * a + c % 32) % 32) = 256 * tileCol ℓ (pair t) i + c by omega] at this

end
section
include h key inj total
/-- **The last access**: the write of the block's sums, a row after another; the unit makes no other. -/
theorem _root_.Lachesis.GemmFp4.Did.writeSum (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    ∃ w g, ∃ z : Nat, nm w = .unit t m q (first j k + 2) ∧ nm g = .own t m 0 q ∧ G.ev w = .unit g ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩ ∧
      ∀ x p, nm x = .unit t m q p → G.Writes x → x = w := by
  obtain ⟨_,_,_,_,_,z,_,U⟩ := D.parts h at_ hq
  obtain ⟨w,g,X,name,iss,ev,fp,op⟩ := D.unit_at key total U.ends.2.2
  obtain ⟨fp',op'⟩ := X
  have := op_write op
  dsimp only at this fp
  subst this fp
  refine ⟨w,g,z,name,iss,ev,fun x p nx wr => inj (nx.trans ?_ |>.trans name.symm)⟩
  obtain ⟨us',b,hu',hb,wr⟩ := D.writer key nx wr
  obtain rfl := Option.some.inj (U.row.symm.trans hu')
  congr 1
  rcases U.adds with ⟨rfl,e⟩ | ⟨e,_,rfl⟩ <;> rw [e] <;> rcases p with _ | _ | _ | _ | _ | _ | _ | p <;> simp at hb <;> first | rfl | (subst hb; cases wr)

/-- A write of a multiply's work is its unit's last access. -/
theorem Cells.Work.wrote {o : AsyncOp} {X : Access Loc E .unit} (work : Work G runs nm t i k n q o x X) (at_ : sums[j]? = some n) (hq : q < 2)
    (wr : G.Writes x) : ∃ m r, Did runs t ⟨1,i,1,k,n⟩ m r ∧ nm x = .unit t m q (first j k + 2) := by
  obtain ⟨m,r,g,D,iss,_,ev⟩ := work.made
  obtain ⟨w,_,_,nw,_,_,only⟩ := D.writeSum h key inj total at_ hq
  obtain ⟨_,_,_,nx,_⟩ := D.hits key iss ev
  obtain rfl := only _ _ nx wr
  exact ⟨m,r,D,nw⟩

end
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
  · exact ⟨3,k-1,595,rfl,by omega,by omega,sums_order (j' := 3) (k' := k-1) rfl hj (by omega)⟩
  · obtain ⟨n',h⟩ : ∃ n', sums[j-1]? = some n' := ⟨_,List.getElem?_eq_getElem (l := sums) (show j - 1 < 4 by omega)⟩
    exact ⟨j-1,k,n',h,by omega,le_rfl,sums_order h hj (by omega)⟩

include adm h hr hx ad key inj total in
/-- **Access 3**, where the multiply is not the turn's first: the running sum, every cell from the write of the multiply before it. -/
theorem _root_.Lachesis.GemmFp4.Did.readSum (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (more : ¬(j = 0 ∧ k = 0)) :
    ∃ e, nm e = .unit t m q 3 ∧ G.operand? e = some .acc ∧ G.fp e = sumCells (2 * pair t + q) (208 * (i % 2)) ∧
      ∀ {j' k' n' : Nat} {m' : Nat} {r' : StepOut Loc} {w : E}, 4 * k' + j' + 1 = 4 * k + j → sums[j']? = some n' → Did runs t ⟨1,i,1,k',n'⟩ m' r' →
        nm w = .unit t m' q (first j' k' + 2) → ∀ l, G.In e l → G.rf w l e := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  rcases U.adds with ⟨_,e⟩ | ⟨_,y,rfl⟩
  · unfold first at e; rw [ite_eq_right more] at e; cases e
  obtain ⟨e,g,name,iss,ev⟩ := D.feeds' key total (p := 3) (by rw [U.row]; rfl)
  have workE := D.work h key at_ hq iss ev
  have fpe : G.fp e = sumCells (2 * pair t + q) (208 * (i % 2)) := by rw [Exec.fp,ev]
  refine ⟨e,name,by rw [Exec.operand?,Exec.acc?,ev]; rfl,fpe,fun {j' k' n' m' r' w} prev at' D' nw l hl => ?_⟩
  obtain ⟨w₁,g₁,z,nw₁,iss₁,evw,_⟩ := D'.writeSum h key inj total at' hq
  obtain rfl := inj (nw.trans nw₁.symm)
  have workW := D'.work h key at' hq iss₁ evw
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
  have ax : Of G runs nm (2 * pair t + q) a (208 * (i % 2) + c) (2*i+1) w := ⟨inW,ha,.sum at' workW hq rfl ⟨by omega,by omega⟩ (.inl ⟨_,rfl⟩)⟩
  have ay : Of G runs nm (2 * pair t + q) a (208 * (i % 2) + c) (2*i+1) e := ⟨hl,ha,.sum at_ workE hq rfl ⟨by omega,by omega⟩ (.inr ⟨more,_,rfl⟩)⟩
  obtain ⟨w',rf⟩ := ad.wf.rf_total e _ re hl
  suffices w' = w by rwa [this] at rf
  refine turn_source adm h hr hx ad key inj total ax ay ww ne (Exec.BasePath.reach (workW.pipe hx workE lt (sum_pipe (.inl rfl) (.inr rfl) (.inl rfl)))) rf fun κ use wr lo hi => ?_
  obtain rfl : κ = _ := le_antisymm hi lo
  obtain ⟨_,_,use⟩ := use
  generalize hκ : (2*i+1) = κ at use
  cases use with
  | load => omega
  | fill _ _ _ _ col => omega
  | use _ _ _ col => omega
  | @sum t₂ i₂ k₂ j₂ n₂ q₂ _ Y at₂ work two home col op =>
    obtain rfl : i₂ = i := by omega
    obtain rfl := lead_one workE.lead work.lead (by omega)
    obtain rfl : q₂ = q := by omega
    have opY := (sum_op op).2.resolve_right fun o => by rw [work.writes,o.2] at wr; cases wr
    obtain ⟨_,_,_,few₂⟩ := sums_line at₂
    rcases Nat.lt_trichotomy (4 * k₂ + j₂) (4 * k' + j') with l | same | l
    · exact .inr (.inl (Exec.BasePath.reach (work.pipe hx workW (sums_order at₂ at' l) (sum_pipe (.inl opY.1) (.inl rfl) (.inl opY.1)))))
    · obtain ⟨rfl,rfl⟩ : k₂ = k' ∧ j₂ = j' := by omega
      cases at'.symm.trans at₂
      obtain ⟨m₂,r₂,D₂,nx⟩ := work.wrote h key inj total at' hq wr
      obtain ⟨rfl,rfl⟩ := D₂.same D'
      exact .inl (inj (nx.trans nw.symm))
    rcases Nat.eq_or_lt_of_le (show 4 * k + j ≤ 4 * k₂ + j₂ by omega) with same | l
    · obtain ⟨rfl,rfl⟩ : k = k₂ ∧ j = j₂ := by omega
      cases at_.symm.trans at₂
      obtain ⟨g₂,i₁,i₂⟩ := work.same inj workE
      exact (ad.noThinAir e (.tail (.single (.inr (.inl ⟨⟨g₂,i₂,i₁⟩,fun h => (by rw [workE.writes] at h; cases h),wr⟩))) (.inr (.inr ⟨_,rf⟩)))).elim
    · exact .inr (.inr (Exec.BasePath.reach (workE.pipe hx work (sums_order at_ at₂ l) (sum_pipe (.inr rfl) (.inl opY.1) (.inr opY.1)))))

include h key in
/-- The turn's first multiply reads no sum. -/
theorem _root_.Lachesis.GemmFp4.Did.nothing (D : Did runs t ⟨1,i,1,0,n⟩ m r) (at_ : sums[0]? = some n) (hq : q < 2) (name : nm w = .unit t m q p) (same : G.SameUnit e w) :
    G.operand? e ≠ some .acc := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨rfl,_⟩ := U.adds.resolve_right fun ⟨e,_⟩ => by cases e
  obtain ⟨g,ie,iw⟩ := same
  obtain ⟨_,g',_,_,iss,evw,_⟩ := D.unit key name
  obtain rfl : g = g' := by rw [Exec.issueOf,evw] at iw; exact (Option.some.inj iw).symm
  obtain ⟨X,ev⟩ : ∃ X, G.ev e = .unit g X := by
    cases ev : G.ev e with
    | unit f X => rw [Exec.issueOf,ev] at ie; exact ⟨X,by rw [Option.some.inj ie]⟩
    | _ => rw [Exec.issueOf,ev] at ie; cases ie
  obtain ⟨us',p',b,_,hu',at',_,op⟩ := D.hits key iss ev
  rw [← Option.some.inj (U.row.symm.trans hu')] at at'
  have := congrArg Op.operand? op
  rw [Op.operand?_mapR,Op.operand?_mapR] at this
  rw [Exec.operand?,Exec.acc?,ev]
  change X.op.operand? ≠ _
  rw [this]
  rcases p' with _ | _ | _ | _ | _ | _ | p' <;> simp at at' <;> subst at' <;> exact fun e => by cases e

end Lachesis.GemmFp4
