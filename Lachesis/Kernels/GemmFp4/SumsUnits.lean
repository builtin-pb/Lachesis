import Kernels.GemmFp4.SumsStage
/-! # A multiply's unit, access by access, as events

The unit of the lead's `j`-th multiply of step `k` in CTA `q` of the pair makes its accesses in this order: 0 reads `A`'s rows, 1 and
2 `B`'s two halves, 3 the running sum, unless the multiply is the turn's first, then come the factors of `A` and of `B`, and last
the write of the sum. (`first`: how many accesses come before the factors'.) -/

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

/-- The turn's first multiply adds to nothing, so its unit has one access fewer. -/
def first (j k : Nat) : Nat := if j = 0 ∧ k = 0 then 3 else 4

/-- **A unit of a multiply**, that of CTA `q` of the pair: what its accesses return, `ys` being the running sum where it adds to one, and `z`
the word it writes, which holds the elements of the result. -/
structure Summing (t : Thread ℓ) (i j k q : Nat) (r : StepOut Loc) (xa x₀ x₁ ya yb : Val) (z : Nat) (ys : List Val) : Prop where
  adds : ys = [] ∧ first j k = 3 ∨ first j k = 4 ∧ ∃ y, ys = [y]
  row : r.unit[q]? = some (feed (rowsAt (2 * pair t + q) (bufA ((i * steps ℓ + k) % 5)) j) .src xa :: feed (rowsAt (2 * pair t) (bufB ((i * steps ℓ + k) % 5)) j) .src x₀ ::
    feed (rowsAt (2 * pair t + 1) (bufB ((i * steps ℓ + k) % 5)) j) .src x₁ :: (ys.map (feed (sumCells (2 * pair t + q) (208 * (i % 2))) .acc) ++
      [feed (factorCellsA (2 * pair t + q) (464 + 4 * j)) .tmem ya,feed (factorCellsB (2 * pair t + q) (480 + 8 * j)) .tmem yb,
        ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩]))
  own : r.own = [List.replicate 2 (.issue (sumOp i j))]
  made : Packed xa x₀ x₁ ya yb ys.head? (.num z)

/-- Its factors and its write, by their places in the unit. -/
theorem Summing.ends {xa x₀ x₁ ya yb : Val} {z : Nat} {ys : List Val} (U : Summing t i j k q r xa x₀ x₁ ya yb z ys) :
    (r.unit[q]?).bind (·[first j k]?) = some (feed (factorCellsA (2 * pair t + q) (464 + 4 * j)) .tmem ya) ∧
      (r.unit[q]?).bind (·[first j k + 1]?) = some (feed (factorCellsB (2 * pair t + q) (480 + 8 * j)) .tmem yb) ∧
      (r.unit[q]?).bind (·[first j k + 2]?) = some ⟨sumCells (2 * pair t + q) (208 * (i % 2)),.write .weak z⟩ := by
  rw [U.row]
  rcases U.adds with ⟨rfl,e⟩ | ⟨e,_,rfl⟩ <;> rw [e] <;> exact ⟨rfl,rfl,rfl⟩

include h in
theorem _root_.Lachesis.GemmFp4.Did.parts (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) : ∃ xa x₀ x₁ ya yb z ys, Summing t i j k q r xa x₀ x₁ ya yb z ys := by
  obtain ⟨_,_,_,few⟩ := sums_line at_
  obtain ⟨s,z,run⟩ := D.took
  rw [sum_call at_] at run
  obtain ⟨own,two,each⟩ := h.multiply_list (Nat.mod_lt _ (by decide)) few (show 464 + 4 * j + 4 ≤ 512 by omega) (show 480 + 8 * j + 8 ≤ 512 by omega) run
  have hu := List.getElem?_eq_getElem (l := r.unit) (i := q) (by omega)
  obtain ⟨_,xa,x₀,x₁,ya,yb,z,ys,adds,list,made⟩ := each hu
  have flag : ((if j = 0 then min k 1 else 1) != 0) = decide (first j k = 4) := by
    unfold first; rw [Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq]; split_ifs <;> omega
  refine ⟨xa,x₀,x₁,ya,yb,z,ys,?_,hu.trans (congrArg some list),own,made⟩
  have on := bne_iff_ne.symm.trans ((Bool.eq_iff_iff.mp flag).trans decide_eq_true_iff)
  have three : first j k = 3 ∨ first j k = 4 := by unfold first; split <;> simp
  exact adds.imp (fun ⟨no,e⟩ => ⟨e,three.resolve_right fun f => on.mpr f no⟩) fun ⟨yes,e⟩ => ⟨on.mp yes,e⟩

include h key in
/-- What an access of a multiply's unit is, as work of the turn. -/
theorem _root_.Lachesis.GemmFp4.Did.work (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (iss : nm g = .own t m 0 q) {X : Access Loc E .unit}
    (ev : G.ev x = .unit g X) : Work G runs nm t i k n q (sumOp i j) x X := by
  obtain ⟨_,_,_,_,_,_,_,U⟩ := D.parts h at_ hq
  obtain ⟨lead,_,hk,_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) (sums_line at_).1).mp D.made
  exact ⟨lead,hk,m,r,g,D,iss,Prog.ev_own key iss (by rw [ownAt,D.row,Option.bind_some,U.own]; exact replicate_at hq),ev⟩

include key total in
/-- The event of an operand's read. -/
theorem _root_.Lachesis.GemmFp4.Did.feeds' (D : Did runs t p' m r) {fp : List Loc} {o : AsyncOperand} {y : Val}
    (here : (r.unit[q]?).bind (·[p]?) = some (feed fp o y)) : ∃ e g, nm e = .unit t m q p ∧ nm g = .own t m 0 q ∧ G.ev e = .unit g ⟨fp,.read .weak (.feed o) y⟩ := by
  obtain ⟨e,g,X,he,iss,ev,rfl,op⟩ := D.unit_at key total here
  obtain ⟨fp,op'⟩ := X
  have := op_read op
  dsimp only at this
  subst this
  exact ⟨e,g,he,iss,ev⟩

/-! ## Reads of the ring -/

include adm h hr hx ad key inj total in
/-- A read of the ring by a unit of a step is one of that step. -/
theorem used_here (D : Did runs t ⟨1,i,1,k,n⟩ m r) (hk : k < steps ℓ) (iss : nm g = .own t m 0 q) {X : Access Loc E .unit} (ev : G.ev x = .unit g X)
    (far : 33792 ≤ o) (at_ : G.In x (octet u o)) (rd : G.Reads x) (nw : ¬G.Writes x) : Used G runs t (i * steps ℓ + k) n m u o x g ∧
      i * steps ℓ + k < turns ℓ (pair t) * steps ℓ ∧ Lead t (wins ℓ t) := by
  rcases ring_access adm h hr hx ad key inj total far at_ (.inl rd) (Reads.not_init rd) with ⟨_,_,_,_,_,_,F,_⟩ | ⟨t',N,q',m',g',U,lt,who⟩
  · exact (nw F.writes.1).elim
  obtain ⟨op,_,own⟩ := U.issue
  obtain rfl : g' = g := by have := U.unit; rw [Exec.issueOf,ev] at this; exact (Option.some.inj this).symm
  obtain ⟨m'',j',e,name,_⟩ := Prog.own_name key own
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
theorem two_at (h : Contract ℓ text.program) {base lines a c : Nat} (_ : p < 128) (hj : j < 4) (hc : c < 32) :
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

include adm h hr hx ad key inj total in
/-- A read of an operand's rows by a unit is supplied by the launch: `line` is the load that brings the rows to CTA `2z + h`. -/
theorem rows_supplied (D : Did runs t ⟨1,i,1,k,n⟩ m r) (hk : k < steps ℓ) (hj : j < 4) (iss : nm g = .own t m 0 q) {side b line base lines a : Nat} {y : Val}
    (hh : side < 2) (ship : line ∈ ships) (buf : (slab ((i * steps ℓ + k) % 5) line).1 = b ∧ (slab ((i * steps ℓ + k) % 5) line).2 = 16384)
    (brings : brought ℓ (pair t) side (i * steps ℓ + k) line = numberAt base lines (K ℓ) (128 * k) a) (ring : 33792 ≤ b)
    (ev : G.ev x = .unit g ⟨rowsAt (2 * pair t + side) b j,.read .weak (.feed .src) y⟩) (hp : p < 128) {c : Nat} (hc : c < 32) :
    Supplied G x (32 * p + c) (two ℓ base lines (a + p) (32 * (4 * k + j) + c)) := by
  obtain ⟨start,len⟩ := buf
  have rd : G.Reads x := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have nw : ¬G.Writes x := by rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes]
  have at_ : (G.fp x)[32 * p + c]? = some (octet (2 * pair t + side) (b + swizzled 8 (128 * p + (32 * j + c)))) := by rw [Exec.fp,ev]; exact rowsAt_get hp hc
  have small := swizzled_lt (w := 8) (x := 128 * p + (32 * j + c)) (total := 16384) (by decide) (by decide) (by decide) (by omega)
  obtain ⟨U,lt,lead⟩ := used_here adm h hr hx ad key inj total D hk iss ev (by omega) (List.mem_of_getElem? at_) rd nw
  rw [← start] at U at_
  rw [← two_at h hp hj hc,← brings]
  have := U.supplied (n := 32 * p + c) adm h hr hx ad key inj total lead lt ship (by rw [len]; exact small) at_ rd
  rwa [show (2 * pair t + side) % 2 = side by omega] at this


end Lachesis.GemmFp4
