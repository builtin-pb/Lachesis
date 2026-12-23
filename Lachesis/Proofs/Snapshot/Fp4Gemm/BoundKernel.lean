import Proofs.Snapshot.Fp4Gemm.BoundComputed
import Proofs.Snapshot.Fp4Gemm.CellsTenure
import Proofs.Snapshot.Fp4Gemm.ObjectsBytes
import Proofs.Snapshot.Fp4Gemm.ElementsBytes
import Proofs.Snapshot.Fp4Gemm.ValidGauge

/-! # The kernel's executions compute

What the bound asks of an execution beside its output holds of every one (`computed`): numbers lie in bytes, apart from the cells of
Tensor Memory, to which multiplies write sums and copies bring factors, and from which nothing is copied on. -/
namespace Lachesis.Fp4.Numeric
open Front Static Project Warp Flow Cells

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ} {σ τ : State} {r : StepOut Loc}
  {e s w : E} {l : Loc} {m : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## Where numbers lie -/

/-- Every location but a cell is a byte. -/
theorem byte_wide (v : View ℓ runs G) (no : ¬Valid.Cell l) : (G.space l).bits = 8 := by
  have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events
  rw [sp]
  cases l with
  | cell => exact (no ⟨_,_,_,rfl⟩).elim
  | byte _ o _ =>
    rcases o with _ | ⟨_,_ | _⟩
    · change (if _ then Space.param else Space.global).bits = 8
      split <;> rfl
    · rfl
    · rfl
  | _ => rfl

theorem cell_wide (v : View ℓ runs G) (cell : Valid.Cell l) : (G.space l).bits = 32 := by
  have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events
  obtain ⟨_,_,_,rfl⟩ := cell; rw [sp]; rfl

theorem operand_acc {o : AsyncOperand} (op : G.operand? e = some o) : ∃ x, G.acc? e = some x ∧ x.2.operand? = some o ∧ Op.reads x.2 = true ∧ G.Reads e ∧ ¬G.IsInit e ∧
    ∃ g a, G.ev e = .unit g a ∧ x = ⟨_,a.op⟩ := by
  obtain ⟨x,act,h⟩ := Option.bind_eq_some_iff.mp op
  have rd : Op.reads x.2 = true := by obtain ⟨_,x⟩ := x; cases x <;> first | rfl | cases h
  refine ⟨x,act,h,rd,by rw [Exec.Reads,act]; exact rd,by rintro ⟨_,_,ev⟩; simp [Exec.acc?,ev] at act,?_⟩
  cases ev : G.ev e with
  | init => simp [Exec.acc?,ev] at act
  | unit g a => rw [Exec.acc?,ev] at act; exact ⟨g,a,rfl,(Option.some.inj act).symm⟩
  | own _ _ _ y =>
    rw [Exec.acc?,ev] at act
    cases y with
    | acc a =>
      cases act
      obtain ⟨_,o⟩ := a
      cases o with
      | read _ u _ => cases u <;> cases h
      | _ => cases h
    | _ => cases act

/-- What an operation reads as its source lies in bytes, and what it reads from Tensor Memory in cells. -/
theorem operand_places (W : Whole T) {o : AsyncOperand} (op : G.operand? e = some o) (at_ : G.In e l) :
    (o = .src → (G.space l).bits = 8) ∧ (o = .tmem ∨ o = .acc → Valid.Cell l) := by
  obtain ⟨x,act,h,_,_,_,g,a,ev,rfl⟩ := operand_acc op
  rw [Exec.In,Exec.fp,ev] at at_
  cases Valid.seen T W.total act with
  | own _ _ ev' => cases ev.symm.trans ev'
  | unit ev' work =>
    cases ev.symm.trans ev'
    cases work with
    | moved moved =>
      rcases moved.2 with ⟨soft,tmem,acc⟩ | ⟨cell,src⟩
      · exact ⟨fun _ => byte_wide v (by rintro ⟨_,_,_,rfl⟩; exact soft _ at_),fun e => (e.elim (fun e => tmem (h.trans (congrArg _ e))) fun e => acc (h.trans (congrArg _ e))).elim⟩
      · exact ⟨fun e => (src (h.trans (congrArg _ e))).elim,fun _ => cell _ at_⟩
    | pay _ _ op => rw [op] at h; cases h

/-- An operand is a number. -/
theorem operand_data (W : Whole T) {o : AsyncOperand} (ho : o = .src ∨ o = .tmem ∨ o = .acc) (op : G.operand? e = some o) : (G.rv e).obj = false := by
  obtain ⟨x,act,h,_,rd,_⟩ := operand_acc op
  refine (Valid.holds W.total (tenure W) T e).2 x act ?_ rd
  obtain ⟨_,x⟩ := x
  cases x with
  | read _ u _ => cases u with
    | feed o' => cases h; rcases ho with rfl | rfl | rfl <;> rfl
    | _ => cases h
  | _ => cases h

/-! ## Cells -/

/-- The last lines of a tape make no access. -/
theorem last_call {q : Nat} (late : 881 < q) (x : Nat → Nat) : callAt t (farewell t q) x = .asyncWait (.groupRead 0) ∨ callAt t (farewell t q) x = .exit := by
  change call _ _ _ _ _ _ _ q = _ ∨ call _ _ _ _ _ _ _ q = _
  by_lines first | (exfalso; omega) | exact .inl rfl | exact .inr rfl

/-- **A thread writes nothing after its free.** -/
theorem free_last (W : Whole T) {u a b : Nat} (free : Valid.Frees G e) (at_ : G.In e (.cell u a b)) (po : G.po e s) : ¬G.Writes s := by
  have h := T.host
  obtain ⟨t,m,r,_,_,D,zero,_,name,ev⟩ := Valid.free_at W.total T free at_
  obtain ⟨t',q,q',k,k',y,y',he,hs,ord⟩ := po
  cases ev.symm.trans he
  intro wr
  obtain ⟨m',j,rfl,name',_⟩ := Prog.own_name v.index.atName hs
  obtain ⟨p,r',D'⟩ := did_of T (e := s) (t := t) (m := m') (by rw [name']; rfl)
  obtain ⟨z,hz,ev'⟩ := D'.ev name'
  cases hs.symm.trans ev'
  have writes {a : Access Loc Empty .thread} (hy : y' = .acc a) : a.op.writes = true := by
    subst hy; rw [Exec.Writes,Exec.acc?,hs] at wr; rwa [← Warp.writes_mapR Empty.elim]
  obtain ⟨c,hc,_,sc⟩ := D.slot
  obtain ⟨c',hc',_,sc'⟩ := D'.slot
  rcases ord with later | ⟨same,lt⟩
  · have less : m < m' := by
      have ⟨_,_,_,_,ro,_⟩ := v.index.part.events
      rw [ro] at later; exact later.2
    have spot : Valid.freeSpot t < p := by rw [← sc,← sc']; exact (T.order hc hc').1.mpr less
    obtain ⟨q,late,rfl⟩ : ∃ q, 881 < q ∧ p = farewell t q := by
      obtain ⟨_,mem,_,rfl⟩ := D'.made
      obtain ⟨_,_,S,a,_,_,_,_,rfl⟩ := tape_slot mem
      cases S <;> rw [Spot.lt_def] at spot <;> simp [Valid.freeSpot,Entry.slot] at spot
      exact ⟨a.pc,spot,rfl⟩
    have run := D'.took
    have shape : (∃ w, r'.own = [[.asyncWait w]]) ∨ r'.own = [[.exit]] := by
      rcases last_call (t := t) late (data ((v.run t).st m')) with e | e <;> rw [e] at run
      · obtain ⟨rfl,_⟩ := Shape.asyncWait run; exact .inl ⟨_,rfl⟩
      · obtain ⟨rfl,_⟩ := Shape.exit run; exact .inr rfl
    rcases shape with ⟨w,e⟩ | e <;> rw [e] at hz <;> rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hz <;> subst hz <;>
      simp [Exec.Writes,Exec.acc?,hs] at wr
  · cases same
    obtain rfl := Option.some.inj (D.row.symm.trans D'.row)
    obtain ⟨_,_,_,_,blk,rfl,_⟩ := Shape.dealloc D.clean (la := .alloc t.1) rfl Valid.paired_env (Valid.peer_eq h (t := t)).1 (k := 16) rfl
      (locate_span ℓ program t.1 t.2 (by decide) (by decide)) D.took
    rw [Valid.leads h,zero] at hz
    rcases k' with _ | _ | _ | k'
    · omega
    · omega
    · omega
    cases blk <;> rcases k' with _ | k' <;> rcases j with _ | j <;> simp [syncEvs] at hz
    subst hz
    simp [Exec.Writes,Exec.acc?,hs,Op.writes,Op.mapR] at wr

/-! ## The strips' copies -/

theorem mapM_once {α β : Type} {f : α → Option β} (inj : ∀ {a b c}, f a = some c → f b = some c → a = b) : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.Nodup → ys.Nodup
  | [], ys, h, _ => by cases h; exact List.nodup_nil
  | x :: xs, ys, h, once => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨no,once⟩ := List.nodup_cons.mp once
    refine List.nodup_cons.mpr ⟨fun m => ?_,mapM_once inj hz once⟩
    obtain ⟨x',hx,e⟩ := mapM_mem hz _ m
    exact no (inj hy e ▸ hx)

/-! ## The execution computes -/

/-- An input's byte starts as a number. -/
theorem starts (h : Host ℓ) {x : Nat × Nat} (mem : x ∈ loaded ℓ program) {j : Nat} (hj : j < x.2) (at_ : ℓ.allocLoc 1 (x.1 + j) = some l) : Known ℓ program l := by
  have held := h.held x mem j hj
  obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap at_
  rw [at_] at held
  simp only [Option.any_some,bne_iff_ne] at held
  obtain ⟨y,small,hy⟩ := KLaunch.init_byte (ℓ := ℓ) (d := program) (l := .heap κ (x.1 + j - A.base)) (by simp [Loc.ByteAt]) held
  exact ⟨⟨_,_,rfl⟩,y,small,hy⟩

/-- A thread reaches a cell in its grant and in its free only. -/
theorem thread_cell (W : Whole T) {u a b : Nat} (own : ∃ t r k y, G.ev e = .own t r k y) (mem : G.IsMemOp e) (at_ : G.In e (.cell u a b)) :
    Valid.Grants G e ∨ Valid.Frees G e := by
  obtain ⟨_,_,_,_,ev⟩ := own
  obtain ⟨x,act⟩ := Exec.access_of mem (by rintro ⟨_,_,i⟩; rw [i] at ev; cases ev)
  cases Valid.seen T W.total act with
  | unit ev' => cases ev.symm.trans ev'
  | @own _ _ _ _ _ _ a _ _ ev' A =>
    rw [Exec.In,(Exec.own_facts ev').2.1] at at_
    obtain ⟨_,what,_⟩ := A.at_ at_
    obtain ⟨_,_⟩ := a
    rcases what with ⟨_,_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩
    · exact .inl ⟨_,_,_,_,_,ev'⟩
    · exact .inr ⟨_,_,_,_,_,ev'⟩

/-- A thread writes no number into a cell. -/
theorem own_cell (W : Whole T) (po : G.po e s) (wr : G.Writes s) (at_ : G.In s l) (num : G.wv s = .num m) : (G.space l).bits = 8 := by
  refine byte_wide v ?_
  rintro ⟨u,a,b,rfl⟩
  obtain ⟨_,_,_,_,_,_,y,_,ev,_⟩ := po
  rcases thread_cell W ⟨_,_,_,_,ev⟩ (.inr wr) at_ with grant | free
  · have := (Valid.grant_value W.total (tenure W) T grant at_).2
    rw [num] at this; cases this
  · obtain ⟨_,_,_,_,x,act',_,value⟩ := free.facts
    have ok := Valid.defined W.total (tenure W) T (Valid.gauged W.total T) act'
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (show ((Upd.dealloc 0 16).eval x).isSome = true from ok)
    rw [value,hz] at num
    cases num
    exact Exec.obj_eval_ne_num rfl _ _ hz

/-- A cell's number is copied on by nothing. -/
theorem cell_stays (W : Whole T) {p q : E × Loc} (cell : Valid.Cell p.2) (num : G.wv p.1 = .num m) : ¬Copies G p q := by
  rintro ⟨r,n,rf,wr,at_,_,how⟩
  have inR : G.In r p.2 := List.mem_of_getElem? at_
  rcases how with ⟨i,fp,ev⟩ | ⟨po,_⟩
  · obtain ⟨_,_,ev'⟩ := Valid.copy_source T W.total ev
    have := (operand_places W (e := r) (o := .src) (by rw [Exec.operand?,Exec.acc?,ev']; rfl) inR).1 rfl
    rw [cell_wide v cell] at this; cases this
  · obtain ⟨u,a,b,e⟩ := cell
    rw [e] at rf inR
    obtain ⟨_,_,_,_,_,_,_,ev,_⟩ := id po
    rcases thread_cell W ⟨_,_,_,_,ev⟩ (.inl (v.admitted.wf.rf_wf _ _ _ rf).2.1) inR with grant | free
    · have init := Valid.grant_source W.total (tenure W) T grant rf
      have := (Valid.init_value v init (v.admitted.wf.rf_wf _ _ _ rf).2.2.1).2
      rw [num] at this; cases this
    · exact free_last W free inR po wr

/-- **The kernel's executions compute.** -/
theorem computed (W : Whole T) : Computed ℓ program G where
  admitted := v.admitted
  bytes p q m _ num := by
    by_cases cell : Valid.Cell q.2
    · exact .inr fun s => cell_stays W cell num
    · exact .inl (byte_wide v cell)
  start s l init at_ := Valid.init_value v init at_
  numbers := by
    intro x mem i c l e
    have six := T.host.sizes.2.2.2.2.2
    unfold two at e
    split at e
    · rename_i lt
      have in' : (x.1,x.2 * (K ℓ / 2)) ∈ loaded ℓ program := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> simp [loaded]
      refine starts T.host in' (j := K ℓ / 2 * i + c) ?_ (by rw [← Nat.add_assoc]; exact e)
      have := Nat.mul_le_mul_right (K ℓ / 2) (show i + 1 ≤ x.2 from lt.1)
      rw [Nat.succ_mul,Nat.mul_comm i] at this
      dsimp only; omega
    · cases e
  factors := by
    intro x mem i b l e
    unfold scale at e
    split at e
    · rename_i lt
      have in' : (x.1,512 * (tiles x.2 128 * tiles (K ℓ) 64)) ∈ loaded ℓ program := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> simp [loaded]
      refine starts T.host in' (j := 512 * (tiles (K ℓ) 64 * (i / 128) + b / 4) + 16 * (i % 32) + 4 * (i % 128 / 32) + b % 4) ?_ (by simpa only [Nat.add_assoc] using e)
      have := Nat.mul_le_mul_right (tiles (K ℓ) 64) (show i / 128 + 1 ≤ tiles x.2 128 from lt.1)
      rw [Nat.succ_mul,Nat.mul_comm (i / 128)] at this
      have := lt.2
      dsimp only; omega
    · cases e
  alpha t ht := by
    have in' : (Fp4.alpha ℓ,4) ∈ loaded ℓ program := by simp [loaded]
    have held := T.host.held _ in' t ht
    cases at_ : ℓ.allocLoc 1 (Fp4.alpha ℓ + t) with
    | none => rw [at_] at held; cases held
    | some l => exact ⟨l,rfl,starts T.host in' ht at_⟩
  heap i j := by have ⟨_,_,_,_,_,_,_,sp,_⟩ := v.index.part.events; rw [sp]; rfl
  final w l wr at_ sp := by
    constructor
    · refine ((Valid.holds W.total (tenure W) T w).1 wr l at_).soft ?_
      have ⟨_,_,_,_,_,_,_,space,_⟩ := v.index.part.events
      rw [space] at sp
      cases l with
      | heap => trivial
      | byte _ o _ => rcases o with _ | ⟨_,_ | _⟩ <;> [trivial; cases sp; cases sp]
      | _ => cases sp
    · by_cases init : G.IsInit w
      · rw [(Valid.init_value v init at_).1]; exact List.nodup_singleton _
      · obtain ⟨_,_,_,_,_,_,_,C⟩ := Elements.global_copy W wr init at_ sp
        obtain ⟨ps,hps,_,hld⟩ := C.box T.host
        rw [Exec.fp,C.write]
        exact mapM_once (fun a b => KLaunch.allocLoc_inj a b) hld (Elements.box_once hps (by unfold place stagedAt; omega))
  shared y op := ⟨operand_data W (.inl rfl) op,fun _ at_ => (operand_places W op at_).1 rfl⟩
  cells y op := ⟨op.elim (operand_data W (.inr (.inl rfl))) (operand_data W (.inr (.inr rfl))),fun _ at_ =>
    cell_wide v (op.elim (fun op => (operand_places W op at_).2 (.inl rfl)) fun op => (operand_places W op at_).2 (.inr rfl))⟩
  fed w l i fp r _ _ ev l' at_ := by
    obtain ⟨_,_,ev'⟩ := Valid.copy_source T W.total ev
    exact (operand_places W (o := .src) (by rw [Exec.operand?,Exec.acc?,ev']; rfl) at_).1 rfl
  stores r s l m po wr at_ num := own_cell W po wr at_ num

end Lachesis.Fp4.Numeric
