import Kernels.GemmFp4.CellsTurns
/-! # Order within the matrix pipeline -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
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
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

theorem Work.issued (w : Work G runs nm t i k n q o x X) : ∃ m r g, Did runs t ⟨1,i,1,k,n⟩ m r ∧ nm g = .own t m 0 q ∧ G.ev g = .own t (t,m) 0 (.issue o) ∧
    G.ev x = .unit g X ∧ G.Issued x g o := by
  obtain ⟨m,r,g,did,name,hg,ev⟩ := w.made
  exact ⟨m,r,g,did,name,hg,ev,by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩

theorem unit_data {g : E} (ev : G.ev x = .unit g X) (op : X.op.obj = false) : G.obj x = false := by rw [Exec.obj,Exec.acc?,ev]; exact op
theorem unit_operand {g : E} (ev : G.ev x = .unit g X) : G.operand? x = X.op.operand? := by rw [Exec.operand?,Exec.acc?,ev]; rfl

include hx in
/-- Work of an earlier place is pipelined with work of a later one, where the model's table says so. -/
theorem Work.pipe (w : Work G runs nm t i k n q o x X) (w' : Work G runs nm t i' k' n' q' o' y Y) (lt : (⟨1,i,1,k,n⟩ : Spot) < ⟨1,i',1,k',n'⟩)
    (yes : Exec.pipes (o,X.op.operand?) (o',Y.op.operand?) = true) (meet : o = .tcCp true → G.Overlap x y := by intro h; cases h) : G.BasePath x y := by
  obtain ⟨m,r,g,did,_,hg,ev,iss⟩ := w.issued
  obtain ⟨m',r',g',did',_,hg',ev',iss'⟩ := w'.issued
  exact Exec.Pipe.base ⟨g,g',o,o',iss,iss',hx.upTo.order hg hg' (.inl (did.lt did' lt)),by rw [unit_operand ev,unit_operand ev']; exact yes,meet⟩

include inj in
/-- Two units' work at one place, by units of one number, is one unit's. -/
theorem Work.same (w : Work G runs nm t i k n q o x X) (w' : Work G runs nm t i k n q o' y Y) : G.SameUnit x y := by
  obtain ⟨m,r,g,did,name,_,_,iss⟩ := w.issued
  obtain ⟨m',r',g',did',name',_,_,iss'⟩ := w'.issued
  obtain ⟨rfl,_⟩ := did.same did'
  obtain rfl := inj (name.trans name'.symm)
  exact ⟨g,iss.1,iss'.1⟩

include adm h hr hx ad key total in
/-- Work starts from its step's after-fence. -/
theorem Work.starts (w : Work G runs nm t i k n q o x X) (late : 467 < n) (tc : o.tcgen05 = true) (data : X.op.obj = false) :
    ∃ m r f, Did runs t ⟨1,i,1,k,467⟩ m r ∧ G.ev f = .own t (t,m) 0 (.fence .tcAfter) ∧ G.BasePath f x := by
  obtain ⟨m,r,g,did,_,hg,ev,iss⟩ := w.issued
  obtain ⟨m',r',less,d⟩ := did.prior adm h hr hx ad ((made_mma w.lead.warp w.lead.first did.inside).2 k w.step).1 (by earlier)
  obtain ⟨f,_,hf⟩ := d.fence key total fun _ => rfl
  exact ⟨m',r',f,d,hf,(Exec.CausalPo.base (.of (hx.upTo.order hf hg (.inl less)) (.inl (by rw [Exec.tcgen05,Exec.tcgen05,hf,hg]; exact tc.symm)) (Exec.allocator_fence hf))).trans
    (Exec.IssueEdge.base ⟨unit_data ev data,iss.1⟩)⟩

theorem sums_line (h : sums[j]? = some n) : n ∈ fills ++ sums ∧ 553 < n ∧ n < 628 ∧ j < 4 := by
  have : j < 4 := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨List.mem_append_right _ (List.mem_of_getElem? h),?_,?_,this⟩ <;> interval_cases j <;> cases h <;> decide
theorem fills_line (h : fills[j]? = some n) : n ∈ fills ++ sums ∧ 467 < n ∧ n ≤ 553 ∧ j < 12 := by
  have : j < 12 := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨List.mem_append_left _ (List.mem_of_getElem? h),?_,?_,this⟩ <;> interval_cases j <;> cases h <;> decide

/-- Lines of one list are numbered in order. -/
theorem sums_rise (h : sums[j]? = some n) (h' : sums[k]? = some n') : j < k ∧ n < n' ∨ j = k ∧ n = n' ∨ k < j ∧ n' < n := by
  have a := (sums_line h).2.2.2; have b := (sums_line h').2.2.2
  interval_cases j <;> interval_cases k <;> cases h <;> cases h' <;> decide

/-- Steps in the order of their numbers. -/
theorem step_order (hk' : k' < steps ℓ) (lt : i * steps ℓ + k < i' * steps ℓ + k') : i < i' ∨ i = i' ∧ k < k' := by
  rcases Nat.lt_trichotomy i i' with l | rfl | l
  · exact .inl l
  · exact .inr ⟨rfl,by omega⟩
  · have := Nat.mul_le_mul_right (steps ℓ) l; rw [Nat.succ_mul] at this; omega
theorem step_same (hk : k < steps ℓ) (hk' : k' < steps ℓ) (e : i * steps ℓ + k = i' * steps ℓ + k') : i = i' ∧ k = k' := by
  rcases Nat.lt_trichotomy i i' with l | rfl | l
  · have := Nat.mul_le_mul_right (steps ℓ) l; rw [Nat.succ_mul] at this; omega
  · exact ⟨rfl,by omega⟩
  · have := Nat.mul_le_mul_right (steps ℓ) l; rw [Nat.succ_mul] at this; omega

/-! ## What a call of the lead's leaves for others to use -/

include h key total
/-- The accesses of the two units of a multiply. -/
theorem _root_.Lachesis.GemmFp4.Did.summed (d : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) :
    (∃ x X, Work G runs nm t i k n q (sumOp i j) x X ∧ (∃ w : Nat, X.op = .write .weak w) ∧ Covers (G.fp x) (2 * pair t + q) fun _ b => 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256) ∧
    (∃ x X, Work G runs nm t i k n q (sumOp i j) x X ∧ (∃ w, X.op = .read .weak (.feed .tmem) w) ∧ Covers (G.fp x) (2 * pair t + q) fun a b => b = 464 + 4 * j + a / 32) ∧
    ∃ x X, Work G runs nm t i k n q (sumOp i j) x X ∧ (∃ w, X.op = .read .weak (.feed .tmem) w) ∧ Covers (G.fp x) (2 * pair t + q) fun _ b => 480 + 8 * j ≤ b ∧ b < 480 + 8 * j + 8 := by
  obtain ⟨on,_,_,few⟩ := sums_line at_
  obtain ⟨lead,_,hk,_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp d.made
  obtain ⟨s,z,run⟩ := d.took
  rw [sum_call at_] at run
  obtain ⟨own,two,each⟩ := h.multiply_units (Nat.mod_lt _ (by decide)) few (show 464 + 4 * j + 4 ≤ 512 by omega) (show 480 + 8 * j + 8 ≤ 512 by omega) run
  obtain ⟨A,B,D,_⟩ := each q _ (List.getElem?_eq_getElem (by omega))
  have event {n' : Nat} {z : Access Loc Nat .unit} (hz : (r.unit[q]'(by omega))[n']? = some z) : ∃ x X, Work G runs nm t i k n q (sumOp i j) x X ∧ G.fp x = z.fp ∧
      X.op.mapR nm = z.op.mapR (.unit t m q) := by
    obtain ⟨x,g,X,_,iss,ev,fp,op⟩ := d.unit_at key total (q := q) (j := n') (b := z) (by rw [List.getElem?_eq_getElem (by omega),Option.bind_some]; exact hz)
    exact ⟨x,X,⟨lead,hk,m,r,g,d,iss,Prog.ev_own key iss (by rw [ownAt,d.row,Option.bind_some,own];exact replicate_at hq),ev⟩,by rw [Exec.fp,ev]; exact fp,op⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨n',fp,w,hz,c⟩ := D
    obtain ⟨x,X,work,e,op⟩ := event hz
    exact ⟨x,X,work,⟨w,op_write op⟩,by rw [e]; exact c⟩
  · obtain ⟨n',fp,w,hz,c⟩ := A
    obtain ⟨x,X,work,e,op⟩ := event hz
    exact ⟨x,X,work,⟨w,op_read op⟩,by rw [e]; exact c⟩
  · obtain ⟨n',fp,w,hz,c⟩ := B
    obtain ⟨x,X,work,e,op⟩ := event hz
    exact ⟨x,X,work,⟨w,op_read op⟩,by rw [e]; exact c⟩

/-- What the unit of a copy brings to its warp's rows. -/
theorem _root_.Lachesis.GemmFp4.Did.copied (d : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : fills[j]? = some n) (hq : q < 8) :
    ∃ x X, Work G runs nm t i k n q (.tcCp true) x X ∧ (∃ w, X.op = .copy w ∧ G.Reads w) ∧
      Covers (G.fp x) (2 * pair t + q / 4) fun a b => a / 32 = q % 4 ∧ 464 + 4 * j ≤ b ∧ b < 464 + 4 * j + 4 := by
  obtain ⟨on,_,_,few⟩ := fills_line at_
  obtain ⟨lead,_,hk,_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp d.made
  obtain ⟨s,z,run⟩ := d.took
  rw [fill_call at_] at run
  obtain ⟨own,eight,each⟩ := h.copies_units few run
  have here := List.getElem?_eq_getElem (l := r.unit) (i := q) (by omega)
  obtain ⟨src,w,dst,eq,_,cells⟩ := each q _ here
  rw [eq] at here
  obtain ⟨x,g,X,_,iss,ev,fp,op⟩ := d.unit_at key total (q := q) (j := 1) (b := ⟨dst,.copy 0⟩) (by rw [here]; rfl)
  obtain ⟨z,hz⟩ := op_copy op
  rw [hz] at op
  have nz : nm z = .unit t m q 0 := by simpa [Op.mapR] using op
  obtain ⟨g',X',ev',_,eq'⟩ := Prog.unit_ev key nz d.row
    (b0 := ⟨src,.read .weak (.feed .src) w⟩) (by rw [here];rfl)
  have op' := (Access.mk.inj eq').2
  exact ⟨x,X,⟨lead,hk,m,r,g,d,iss,Prog.ev_own key iss (by rw [ownAt,d.row,Option.bind_some,own];exact replicate_at hq),ev⟩,
    ⟨z,hz,by rw [Exec.Reads,Exec.acc?,ev']; dsimp only; rw [op_read op']; rfl⟩,by rw [Exec.fp,ev]; dsimp only; rw [fp]; exact cells⟩

omit h key total
include hx
/-! ## The pipeline of factors -/

/-- The multiply that reads the `q`-th copy's columns. -/
def reader (q : Nat) : Nat := if q < 4 then q else (q-4) / 2

/-- A copy comes to a later multiply that reads its columns. -/
theorem fill_use (w : Work G runs nm t i k n q (.tcCp true) x X) (w' : Work G runs nm t i' k' n' q' (sumOp i' (reader m)) y Y)
    (lt : (⟨1,i,1,k,n⟩ : Spot) < ⟨1,i',1,k',n'⟩) (cx : X.op.operand? = none) (cy : Y.op.operand? = some .tmem) (meet : G.Overlap x y) : G.BasePath x y :=
  w.pipe hx w' lt (by rw [cx,cy]; rfl) fun _ => meet

include adm h hr ad key total in
/-- Copies into one place are ordered through the multiply that reads the first. -/
theorem fill_fill (low : a < 128) (w : Work G runs nm t i k n q (.tcCp true) x X) (at_ : fills[j]? = some n)
    (cx : ∃ z, X.op = .copy z) (home : u / 2 = pair t)
    (whole : Covers (G.fp x) u fun a' b => a' / 32 = a / 32 ∧ 464 + 4 * j ≤ b ∧ b < 464 + 4 * j + 4)
    (w' : Work G runs nm t i' k' n' q' o' y Y) (o'' : o' = .tcCp true) (cy : ∃ z, Y.op = .copy z) (lt : i < i' ∨ i = i' ∧ k < k') : G.BasePath x y := by
  obtain ⟨_,_,below,few⟩ := fills_line at_
  have small : reader j < 4 := by unfold reader; split <;> omega
  obtain ⟨l,hl⟩ : ∃ l, sums[reader j]? = some l := ⟨_,List.getElem?_eq_getElem (l := sums) small⟩
  obtain ⟨on,above,_,_⟩ := sums_line hl
  obtain ⟨m,r,_,did,_⟩ := w'.issued
  obtain ⟨m',r',_,d⟩ := did.prior adm h hr hx ad (((made_mma w.lead.warp w.lead.first (lt.elim (·.trans did.inside) fun h => h.1 ▸ did.inside)).2 k w.step).2 w.lead.won l on) (by
    rcases lt with lt | ⟨rfl,lt⟩ <;> earlier)
  obtain ⟨_,⟨zA,ZA,wA,⟨_,opA⟩,cA⟩,zB,ZB,wB,⟨_,opB⟩,cB⟩ := d.summed h key total hl (q := u % 2) (Nat.mod_lt _ (by decide))
  obtain ⟨_,cx⟩ := cx; obtain ⟨_,cy⟩ := cy; subst o''
  have first : (⟨1,i,1,k,n⟩ : Spot) < ⟨1,i,1,k,l⟩ := by earlier
  have own : 2 * pair t + u % 2 = u := by omega
  rw [own] at cA cB
  have second : (⟨1,i,1,k,l⟩ : Spot) < ⟨1,i',1,k',n'⟩ := by rcases lt with lt | ⟨rfl,lt⟩ <;> earlier
  by_cases four : 4 ≤ j
  · have r4 : reader j = (j-4) / 2 := by unfold reader; rw [ite_eq_right (by omega)]
    exact (fill_use hx w wB first (by rw [cx]; rfl) (by rw [opB]; rfl) ⟨_,(whole _).mpr ⟨a,464 + 4 * j,rfl,low,rfl,le_rfl,by omega⟩,
      (cB _).mpr ⟨a,464 + 4 * j,rfl,low,by omega,by omega⟩⟩).trans (wB.pipe hx w' second (by rw [opB,cy]; rfl))
  · have r4 : reader j = j := by unfold reader; rw [ite_eq_left (by omega)]
    exact (fill_use hx w wA first (by rw [cx]; rfl) (by rw [opA]; rfl) ⟨_,(whole _).mpr ⟨a,464 + 4 * j + a / 32,rfl,low,rfl,by omega,by omega⟩,
      (cA _).mpr ⟨a,464 + 4 * j + a / 32,rfl,low,by rw [r4]⟩⟩).trans (wA.pipe hx w' second (by rw [opA,cy]; rfl))

end Lachesis.GemmFp4.Cells
