import Proofs.Snapshot.Fp4Gemm.SumsStage
import Proofs.Snapshot.Fp4Gemm.CellsSettled

/-! # A multiply's unit, access by access, as events

The unit of the lead's `j`-th multiply of step `k` in CTA `q` of the pair makes its accesses in this order: 0 reads `A`'s rows, 1 and
2 `B`'s two halves, 3 the running sum, unless the multiply is the turn's first, then come the factors of `A` and of `B`, and last
the write of the sum. (`first`: how many accesses come before the factors'.) -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)
open Cells

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {i j k m n p q u o : Nat} {r : StepOut Loc} {e g x y w : E} {l : Loc}

/-- The turn's first multiply adds to nothing, so its unit has one access fewer. -/
def first (j k : Nat) : Nat := if j = 0 ∧ k = 0 then 3 else 4

/-- The multiply that the `j`-th line of step `k` issues in turn `i`, from stage `s` of the ring. -/
def multiplied (s i j k : Nat) : Mma :=
  Fp4.product (208 * (i % 2)) (descOf 1073758272 (67712 + 1024 * s + 2 * j)) (descOf 1073758272 (72832 + 1024 * s + 2 * j)) (464 + 4 * j) (480 + 8 * j) (decide (first j k = 4))

/-- **A unit of a multiply**, that of CTA `q` of the pair: what its accesses return, `ys` being the running sum where it adds to one, and `z`
the word it writes, which holds the elements of the result. -/
structure Summing (t : Thread ℓ) (i j k q : Nat) (r : StepOut Loc) (xa x₀ x₁ ya yb : Val) (z : Nat) (ys : List Val) : Prop where
  adds : ys = [] ∧ first j k = 3 ∨ first j k = 4 ∧ ∃ y, ys = [y]
  row : r.unit[q]? = some (feed (rowsAt (2 * pair t + q) (bufA ((i * steps ℓ + k) % 5)) j) .src xa :: feed (rowsAt (2 * pair t) (bufB ((i * steps ℓ + k) % 5)) j) .src x₀ ::
    feed (rowsAt (2 * pair t + 1) (bufB ((i * steps ℓ + k) % 5)) j) .src x₁ :: (ys.map (feed (sumCells (2 * pair t + q) (208 * (i % 2))) .acc) ++
      [feed (factorCellsA (2 * pair t + q) (464 + 4 * j)) .tmem ya,feed (factorCellsB (2 * pair t + q) (480 + 8 * j)) .tmem yb,
        ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩]))
  own : r.own = [List.replicate 2 (.issue (sumOp i j))]
  made : ∃ θ, (multiplied ((i * steps ℓ + k) % 5) i j k).arith Env.b300 = some θ ∧ ∀ {n v : Nat},
    ((multiplied ((i * steps ℓ + k) % 5) i j k).outs θ (xa :: x₀ :: x₁ :: (ys ++ [ya,yb])) 2 q)[n]? = some (some v) → (Val.num z).part 32 n = some v

/-- Its factors and its write, by their places in the unit. -/
theorem Summing.ends {xa x₀ x₁ ya yb : Val} {z : Nat} {ys : List Val} (U : Summing t i j k q r xa x₀ x₁ ya yb z ys) :
    (r.unit[q]?).bind (·[first j k]?) = some (feed (factorCellsA (2 * pair t + q) (464 + 4 * j)) .tmem ya) ∧
      (r.unit[q]?).bind (·[first j k + 1]?) = some (feed (factorCellsB (2 * pair t + q) (480 + 8 * j)) .tmem yb) ∧
      (r.unit[q]?).bind (·[first j k + 2]?) = some ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩ := by
  rw [U.row]
  rcases U.adds with ⟨rfl,e⟩ | ⟨e,_,rfl⟩ <;> rw [e] <;> exact ⟨rfl,rfl,rfl⟩

theorem _root_.Lachesis.Fp4.Did.parts (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) : ∃ xa x₀ x₁ ya yb z ys, Summing t i j k q r xa x₀ x₁ ya yb z ys := by
  obtain ⟨_,_,_,few⟩ := sums_line at_
  have run := D.took
  rw [sum_call at_] at run
  obtain ⟨own,two,each⟩ := T.host.multiply_list (Nat.mod_lt _ (by decide)) few (show 464 + 4 * j + 4 ≤ 512 by omega) (show 480 + 8 * j + 8 ≤ 512 by omega) run
  have hu := List.getElem?_eq_getElem (l := r.unit) (i := q) (by omega)
  obtain ⟨_,xa,x₀,x₁,ya,yb,z,ys,adds,list,made⟩ := each hu
  have flag : ((if j = 0 then min k 1 else 1) != 0) = decide (first j k = 4) := by
    unfold first; rw [Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq]; split_ifs <;> omega
  dsimp only at made
  rw [flag,show ((ℓ.prog program).env t).arch = Env.b300 from T.host.arch] at made
  refine ⟨xa,x₀,x₁,ya,yb,z,ys,?_,hu.trans (congrArg some list),own,made⟩
  have on := bne_iff_ne.symm.trans ((Bool.eq_iff_iff.mp flag).trans decide_eq_true_iff)
  have three : first j k = 3 ∨ first j k = 4 := by unfold first; split <;> simp
  exact adds.imp (fun ⟨no,e⟩ => ⟨e,three.resolve_right fun f => on.mpr f no⟩) fun ⟨yes,e⟩ => ⟨on.mp yes,e⟩

/-- What an access of a multiply's unit is, as work of the turn. -/
theorem _root_.Lachesis.Fp4.Did.work (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (iss : v.name g = .own t m 0 q) {X : Access Loc E .unit}
    (ev : G.ev x = .unit g X) : Work T t i k n q (sumOp i j) x X := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts at_ hq
  obtain ⟨lead,_,hk,_⟩ := made_work (sums_line at_).1 D.made
  exact ⟨lead,hk,m,r,g,D,iss,v.index.own iss D.row (by rw [U.own]; exact replicate_at hq),ev⟩

/-- The event of an operand's read. -/
theorem _root_.Lachesis.Fp4.Did.feeds' (W : Whole T) (D : Did T t p' m r) {fp : List Loc} {o : AsyncOperand} {y : Val}
    (here : (r.unit[q]?).bind (·[p]?) = some (feed fp o y)) : ∃ e g, v.name e = .unit t m q p ∧ v.name g = .own t m 0 q ∧ G.ev e = .unit g ⟨fp,.read .weak (.feed o) y⟩ := by
  obtain ⟨e,g,X,he,iss,ev,rfl,op⟩ := D.unit_at W here
  obtain ⟨fp,op'⟩ := X
  have := op_read op
  dsimp only at this
  subst this
  exact ⟨e,g,he,iss,ev⟩

/-! ## Reads of the ring -/

/-- A read of the ring by a unit of a step is one of that step. -/
theorem used_here (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (hk : k < steps ℓ) (iss : v.name g = .own t m 0 q) {X : Access Loc E .unit} (ev : G.ev x = .unit g X)
    (far : 33792 ≤ o) (at_ : G.In x (octet u o)) (rd : G.Reads x) (nw : ¬G.Writes x) : Used T t (i * steps ℓ + k) n m u o x g ∧
      i * steps ℓ + k < turns ℓ (pair t) * steps ℓ ∧ kind t = 4 ∧ rank t = 0 ∧ wins t := by
  rcases ring_access W far at_ (.inl rd) (Reads.not_init rd) with ⟨_,_,_,_,_,_,F,_⟩ | ⟨t',N,q',m',g',U,lt,who⟩
  · exact (nw F.writes.1).elim
  obtain ⟨op,_,own⟩ := U.issue
  obtain rfl : g' = g := by have := U.unit; rw [Exec.issueOf,ev] at this; exact (Option.some.inj this).symm
  obtain ⟨m'',j',e,name,_⟩ := Prog.own_name v.index.atName own
  obtain ⟨rfl,rfl,_⟩ := Name.own.inj (iss.symm.trans name)
  obtain ⟨_,rfl⟩ := Prod.mk.inj e
  obtain ⟨r',D'⟩ := U.did
  have place : (⟨1,i,1,k,n⟩ : Spot) = inStep ℓ N q' := by
    obtain ⟨c,hc,_,p⟩ := D.slot; obtain ⟨c',hc',_,p'⟩ := D'.slot
    rw [← p,← p',Option.some.inj (hc.symm.trans hc')]
  unfold inStep at place
  injection place with _ a _ b c
  subst a b c
  rw [Nat.div_add_mod']
  exact ⟨U,lt,who⟩

theorem rowsAt_get {b c : Nat} (hp : p < 128) (hc : c < 32) : (rowsAt u b j)[32 * p + c]? = some (octet u (b + swizzled 8 (128 * p + (32 * j + c)))) :=
  grid_get (f := fun r c => octet u (b + swizzled 8 (128 * r + (32 * j + c)))) hp hc

theorem rowsAt_length {b : Nat} : (rowsAt u b j).length = 128 * 32 := grid_length (f := fun r c => octet u (b + swizzled 8 (128 * r + (32 * j + c))))

/-- The byte that a box of numbers puts where a multiply reads byte `c` of its 32 of row `p` is that byte of the operand's row. -/
theorem two_at (h : Host ℓ) {base lines a c : Nat} (_ : p < 128) (hj : j < 4) (hc : c < 32) :
    (numberAt base lines (K ℓ) (128 * k) a (swizzled 8 (128 * p + (32 * j + c)))).bind (ℓ.allocLoc 1) = two ℓ base lines (a + p) (32 * (4 * k + j) + c) := by
  have := h.sizes
  have e : 128 * k + (128 * p + (32 * j + c)) % 128 = 32 * (4 * k + j) + c := by omega
  unfold numberAt two
  rw [swizzled_line (by decide) (by decide),swizzled_twice (by decide) (by decide),e,show (128 * p + (32 * j + c)) / 128 = p by omega]
  by_cases ok : a + p < lines ∧ 32 * (4 * k + j) + c < K ℓ / 2
  · rw [ite_eq_left ok,ite_eq_left ⟨ok.1,by omega⟩]; rfl
  · rw [ite_eq_right ok,ite_eq_right (fun h => ok ⟨h.1,by omega⟩)]; rfl

/-- The tile of a turn: its row and its column of blocks of 256. -/
noncomputable def tileRow (ℓ : KLaunch) (z i : Nat) : Nat := tileOf ℓ z i % high ℓ
noncomputable def tileCol (ℓ : KLaunch) (z i : Nat) : Nat := tileOf ℓ z i / high ℓ % wide ℓ

/-- A read of an operand's rows by a unit is supplied by the launch: `line` is the load that brings the rows to CTA `2z + h`. -/
theorem rows_supplied (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (hk : k < steps ℓ) (hj : j < 4) (iss : v.name g = .own t m 0 q) {h b line base lines a : Nat} {y : Val}
    (hh : h < 2) (ship : line ∈ ships) (buf : (slab ((i * steps ℓ + k) % 5) line).1 = b ∧ (slab ((i * steps ℓ + k) % 5) line).2 = 16384)
    (brings : brought ℓ (pair t) h (i * steps ℓ + k) line = numberAt base lines (K ℓ) (128 * k) a) (ring : 33792 ≤ b)
    (ev : G.ev x = .unit g ⟨rowsAt (2 * pair t + h) b j,.read .weak (.feed .src) y⟩) (hp : p < 128) {c : Nat} (hc : c < 32) :
    Supplied G x (32 * p + c) (two ℓ base lines (a + p) (32 * (4 * k + j) + c)) := by
  obtain ⟨start,len⟩ := buf
  have rd : G.Reads x := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have nw : ¬G.Writes x := by rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes]
  have at_ : (G.fp x)[32 * p + c]? = some (octet (2 * pair t + h) (b + swizzled 8 (128 * p + (32 * j + c)))) := by rw [Exec.fp,ev]; exact rowsAt_get hp hc
  have small := swizzled_lt (w := 8) (x := 128 * p + (32 * j + c)) (total := 16384) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨U,lt,w4,r0,win⟩ := used_here W D hk iss ev (by omega) (List.mem_of_getElem? at_) rd nw
  rw [← start] at U at_
  rw [← two_at T.host hp hj hc,← brings]
  have := U.supplied (n := 32 * p + c) W w4 r0 win lt ship (by rw [len]; exact small) at_ rd
  rwa [show (2 * pair t + h) % 2 = h by omega] at this

/-! ## Reads of a cell -/

theorem lift_le {m n : Nat} : ((m : Nat) : WithTop Nat) ≤ ((n : Nat) : WithTop Nat) ↔ m ≤ n := WithTop.coe_le_coe

/-- **A cell's read takes the write `x` of its own turn or the last before it**, where every other write of the turns from `x`'s to the
read's comes before `x`, after the read, or is not what the read took. -/
theorem turn_source (W : Whole T) {a b : Nat} {n m : WithTop Nat} (ax : Of T u a b n x) (ay : Of T u a b m y) (wx : G.Writes x) (ne : x ≠ y)
    (go : G.BaseCause x y) (rf : G.rf w (.cell u a b) y)
    (rest : ∀ k, Of T u a b k w → G.Writes w → n ≤ k → k ≤ m → w = x ∨ G.BaseCause w x ∨ G.BaseCause y w) : w = x := by
  have tm := spaced v (u := u) (a := a) (b := b)
  obtain ⟨inX,ix,_,px⟩ := inside ax
  obtain ⟨inY,_,plain,py⟩ := inside ay
  obtain ⟨ww,_,aw,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  obtain ⟨ni,before,after⟩ := source_of v.admitted rf plain wx inX ix ne (go.on_cell inX inY tm ne px py)
  obtain ⟨low,k,use⟩ := cover W aw (.inr ww) ni
  have aw' : Of T u a b k w := ⟨aw,low,use⟩
  obtain ⟨_,_,_,pw⟩ := inside aw'
  by_contra no
  have wy : w ≠ y := fun e => v.admitted.rf_self (e ▸ rf) (Reads.not_init (v.admitted.wf.rf_wf _ _ _ rf).2.1)
  have early (c : G.BaseCause w x) : False := before no (c.on_cell aw inX tm no pw px)
  have late (c : G.BaseCause y w) : False := after (c.on_cell inY aw tm wy.symm py pw)
  rcases lt_or_ge k n with lt | ge
  · exact early (order W lt aw' ax (.inl ww))
  rcases lt_or_ge m k with lt | le
  · exact late (order W lt ay aw' (.inr ww))
  rcases rest k aw' ww ge le with e | c | c
  · exact no e
  · exact early c
  · exact late c

/-! ## The factors -/

theorem chunkAt_get {b c : Nat} (hp : p < 32) (hc : c < 16) : (chunkAt u b)[16 * p + c]? = some (octet u (b + 16 * p + c)) :=
  grid_get (f := fun r c => octet u (b + 16 * r + c)) hp hc
theorem chunkCells_get {a col c : Nat} (hp : p < 32) (hc : c < 4) : (chunkCells u a col)[4 * p + c]? = some (.cell u (32 * a + p) (col + c)) :=
  grid_get (f := fun r j => Loc.cell u (32 * a + r) (col + j)) hp hc

/-- Byte `b` of the factor of row `32a + p` of a chunk is where vLLM's layout puts it. -/
theorem scale_at {base lines y c a b : Nat} (hp : p < 32) (ha : a < 4) (hb : b < 4) :
    (factorAt base lines (K ℓ) (4 * k) y (512 * c + (16 * p + (4 * a + b)))).bind (ℓ.allocLoc 1) = scale ℓ base lines (128 * y + (32 * a + p)) (4 * (4 * k + c) + b) := by
  unfold factorAt scale
  rw [show (512 * c + (16 * p + (4 * a + b))) / 512 = c by omega,show (512 * c + (16 * p + (4 * a + b))) % 512 = 16 * p + 4 * a + b by omega,
    show (128 * y + (32 * a + p)) / 128 = y by omega,show (4 * (4 * k + c) + b) / 4 = 4 * k + c by omega,show (128 * y + (32 * a + p)) % 32 = p by omega,
    show (128 * y + (32 * a + p)) % 128 / 32 = a by omega,show (4 * (4 * k + c) + b) % 4 = b by omega]
  by_cases ok : 4 * k + c < tiles (K ℓ) 64 ∧ y < tiles lines 128
  · rw [ite_eq_left ok,ite_eq_left ok.symm,Option.bind_some]; congr 1; omega
  · rw [ite_eq_right ok,ite_eq_right (fun h => ok h.symm)]; rfl

/-- **What a copy leaves for its step**: the event that fills the cells of warp `a` in CTA `q`, and the read of the ring it copies. -/
theorem copy_events (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) {f a : Nat} (at_ : fills[f]? = some n) (hq : q < 2) (ha : a < 4) :
    ∃ w c g z, v.name w = .unit t m (4 * q + a) 1 ∧ v.name g = .own t m 0 (4 * q + a) ∧ G.ev w = .unit g ⟨chunkCells (2 * pair t + q) a (464 + 4 * f),.copy c⟩ ∧
      G.ev c = .unit g ⟨chunkAt (2 * pair t + q) (chunkOf ((i * steps ℓ + k) % 5) f),.read .weak (.feed .src) z⟩ ∧
      Work T t i k n (4 * q + a) (.tcCp true) w ⟨chunkCells (2 * pair t + q) a (464 + 4 * f),.copy c⟩ ∧
      Covers (chunkCells (2 * pair t + q) a (464 + 4 * f)) (2 * pair t + q) (fun a' b => a' / 32 = a ∧ 464 + 4 * f ≤ b ∧ b < 464 + 4 * f + 4) ∧
      ∀ x p, v.name x = .unit t m (4 * q + a) p → G.Writes x → p = 1 := by
  obtain ⟨on,_,_,few⟩ := fills_line at_
  obtain ⟨lead,_,hk,_⟩ := made_work on D.made
  have run := D.took
  rw [fill_call at_] at run
  obtain ⟨own,eight,each⟩ := T.host.copy_list few run
  have hu := List.getElem?_eq_getElem (l := r.unit) (i := 4 * q + a) (by omega)
  obtain ⟨_,z,list⟩ := each hu
  rw [show 2 * pair t + (4 * q + a) / 4 = 2 * pair t + q by omega,show (4 * q + a) % 4 = a by omega] at list
  obtain ⟨w,g,X,nw,iss,evw,fpw,opw⟩ := D.unit_at W (j := 1) (by rw [hu,list]; rfl)
  obtain ⟨c,g',nc,iss',evc⟩ := D.feeds' W (p := 0) (by rw [hu,list]; rfl)
  obtain rfl := v.index.inj (iss.trans iss'.symm)
  obtain ⟨fp,op⟩ := X
  obtain ⟨c',op'⟩ := op_copy opw
  dsimp only at op' fpw
  subst op' fpw
  obtain rfl : c' = c := v.index.inj ((show v.name c' = _ by simpa [Op.mapR] using opw).trans nc.symm)
  refine ⟨w,c',g,z,nw,iss,evw,evc,⟨lead,hk,m,r,g,D,iss,v.index.own iss D.row (by rw [own]; exact replicate_at (by omega)),evw⟩,covers_chunk ha,fun x p name wr => ?_⟩
  obtain ⟨us,b,hu',hb,_,wb,_⟩ := v.index.unitAt name D.row
  obtain rfl := Option.some.inj (hu.symm.trans hu')
  rw [list] at hb
  have wr := wb.mp wr
  rcases p with _ | _ | p <;> simp at hb
  · subst hb; cases wr
  · rfl

/-- A unit's write is one event. -/
theorem one_write (a : v.name x = .unit t m q p) (b : v.name w = .unit t m q p) : x = w := v.index.inj (a.trans b.symm)

/-- **A cell of factors that a multiply reads holds the four bytes that its step's copy took from the ring**, and those are the launch's. -/
theorem cell_filled (W : Whole T) (D : Did T t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (iss : v.name g = .own t m 0 q)
    {c f a b line base lines y' o₀ : Nat} {fp : List Loc} {y : Val} (hf : f < 12) (reads : reader f = j) (ha : a < 128) (hb : b < 4) (hc : c < 4) (ship : line ∈ ships)
    (buf : chunkOf ((i * steps ℓ + k) % 5) f = (slab ((i * steps ℓ + k) % 5) line).1 + 512 * c ∧ (slab ((i * steps ℓ + k) % 5) line).2 = 2048)
    (brings : brought ℓ (pair t) q (i * steps ℓ + k) line = factorAt base lines (K ℓ) (4 * k) y')
    (ev : G.ev x = .unit g ⟨fp,.read .weak (.feed .tmem) y⟩) (here : fp[o₀]? = some (.cell (2 * pair t + q) a (464 + 4 * f + b))) :
    Filled G x o₀ fun d => scale ℓ base lines (128 * y' + (32 * b + a % 32)) (4 * (4 * k + c) + d) := by
  obtain ⟨on,above,_,few⟩ := sums_line at_
  obtain ⟨lead,(hi : i < turns ℓ (pair t)),(hk : k < steps ℓ),_⟩ := made_work on D.made
  obtain ⟨n₁,hn₁⟩ : ∃ n₁, fills[f]? = some n₁ := ⟨_,List.getElem?_eq_getElem (l := fills) hf⟩
  obtain ⟨on₁,late,below,_⟩ := fills_line hn₁
  have before : (⟨1,i,1,k,n₁⟩ : Spot) < ⟨1,i,1,k,n⟩ := by earlier
  obtain ⟨m₁,r₁,_,D₁⟩ := D.before (((made_mma lead.warp lead.first hi).2 k hk).2 lead.won n₁ on₁) before
  obtain ⟨w,c₀,g₁,z,nw,iss₁,evw,evc,work,cells,only⟩ := copy_events W D₁ hn₁ hq (a := a / 32) (by omega)
  have workX := D.work at_ hq iss ev
  have home : (2 * pair t + q) / 2 = pair t := by omega
  have cell : (chunkCells (2 * pair t + q) (a / 32) (464 + 4 * f))[4 * (a % 32) + b]? = some (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by
    rw [chunkCells_get (Nat.mod_lt _ (by decide)) hb]; congr 2; omega
  have col : 464 + 4 * j ≤ 464 + 4 * f + b ∧ 464 + 4 * f + b < 464 + 4 * j + 4 ∨ 480 + 8 * j ≤ 464 + 4 * f + b ∧ 464 + 4 * f + b < 480 + 8 * j + 8 := by
    unfold reader at reads; split at reads <;> omega
  have inX : G.In x (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by rw [Exec.In,Exec.fp,ev]; exact List.mem_of_getElem? here
  have inW : G.In w (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by rw [Exec.In,Exec.fp,evw]; exact List.mem_of_getElem? cell
  have rdc : G.Reads c₀ := by rw [Exec.Reads,Exec.acc?,evc]; rfl
  have ax : Of T (2 * pair t + q) a (464 + 4 * f + b) ((2 * (i * steps ℓ + k) + 2 : Nat) : WithTop Nat) x := ⟨inX,ha,.use at_ workX home col ⟨_,rfl⟩⟩
  have aw : Of T (2 * pair t + q) a (464 + 4 * f + b) ((2 * (i * steps ℓ + k) + 1 : Nat) : WithTop Nat) w :=
    ⟨inW,ha,.fill hn₁ work home (by omega) (by omega) (by rw [Exec.fp,evw]; exact cells) ⟨_,rfl,rdc⟩⟩
  have ww : G.Writes w := by rw [Exec.Writes,Exec.acc?,evw]; rfl
  have rx : G.Reads x := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have nx : ¬G.Writes x := by rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes]
  have pipe : G.BaseCause w x := Exec.BasePath.reach (fill_use work (reads ▸ workX) before rfl rfl ⟨_,inW,inX⟩)
  obtain ⟨w',rf⟩ := v.admitted.wf.rf_total x _ rx inX
  have source : w' = w := by
    refine turn_source W aw ax ww (fun e => nx (e ▸ ww)) pipe rf fun k' use wr lo hi' => .inl ?_
    obtain ⟨_,_,use⟩ := use
    cases use with
    | grant => exact absurd lo (by rw [not_le]; exact_mod_cast Nat.succ_pos _)
    | free => exact absurd hi' (not_le.mpr (WithTop.coe_lt_top _))
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | use _ work' _ _ op => obtain ⟨_,op⟩ := op; rw [work'.writes,op] at wr; cases wr
    | @fill t' i' k₂ f' n' z' _ X' at' work' home' unit' col' _ op' =>
      obtain rfl := lead_one T lead work'.lead (by omega)
      have same : i' * steps ℓ + k₂ = i * steps ℓ + k := by
        have a := lift_le.mp lo; have b := lift_le.mp hi'; omega
      obtain ⟨rfl,rfl⟩ := step_same work'.step hk same
      obtain rfl : f' = f := by omega
      cases hn₁.symm.trans at'
      obtain ⟨m₂,r₂,g₂,D₂,iss₂,_,ev₂⟩ := work'.made
      obtain ⟨rfl,rfl⟩ := D₂.same D₁
      obtain rfl : z' = 4 * q + a / 32 := by omega
      obtain ⟨_,_,_,name,_⟩ := D₂.hits iss₂ ev₂
      obtain rfl := only _ _ name wr
      exact v.index.inj (name.trans nw.symm)
  subst source
  refine ⟨w',_,c₀,4 * (a % 32) + b,by rw [Exec.fp,ev]; exact here,rf,⟨g₁,_,evw⟩,by rw [Exec.fp,evw]; exact cell,?_,fun d hd => ?_⟩
  · rw [Exec.fp,Exec.fp,evw,evc]
    simp only [chunkAt,chunkCells]
    rw [grid_length (f := fun r c => octet (2 * pair t + q) (chunkOf ((i * steps ℓ + k) % 5) f + 16 * r + c)),
      grid_length (f := fun r j => Loc.cell (2 * pair t + q) (32 * (a / 32) + r) (464 + 4 * f + j))]
  · obtain ⟨start,len⟩ := buf
    have idx : 4 * (4 * (a % 32) + b) + d = 16 * (a % 32) + (4 * b + d) := by omega
    rw [idx]
    have at₀ : (G.fp c₀)[16 * (a % 32) + (4 * b + d)]? = some (octet (2 * pair t + q) ((slab ((i * steps ℓ + k) % 5) line).1 + (512 * c + (16 * (a % 32) + (4 * b + d))))) := by
      rw [Exec.fp,evc]; dsimp only
      rw [chunkAt_get (Nat.mod_lt _ (by decide)) (by omega),start]; congr 2; omega
    have ring : 33792 ≤ (slab ((i * steps ℓ + k) % 5) line).1 := by unfold slab; split <;> dsimp only [bufA,bufB,bufSA,bufSB] <;> omega
    obtain ⟨U,lt,w4,r0,win⟩ := used_here W D₁ hk iss₁ evc (by omega) (List.mem_of_getElem? at₀) rdc (by rw [Exec.Writes,Exec.acc?,evc]; simp [Op.writes])
    have := U.supplied W w4 r0 win lt ship (by rw [len]; omega) at₀ rdc
    rwa [show (2 * pair t + q) % 2 = q by omega,brings,scale_at (Nat.mod_lt _ (by decide)) hb hd] at this

end Lachesis.Fp4
