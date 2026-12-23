import Proofs.Snapshot.Fp8Gemm.Valid.Kinds

/-! # No access is invalid

Each access is defined on what it read, by its location's kind of value; no write overwrites an object's state unread;
and none is of `.local` memory. -/
namespace Lachesis.Gemm.Valid
open Front Project Flow Warp Traffic Output

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} {win : Nat → Nat → Fin 32} {e w : E}

theorem _root_.Lachesis.Exec.Writes.acc {I : Ids} [I.One] {E : Type} {G : Exec I E} {e : E} (wr : G.Writes e) (ni : ¬G.IsInit e) (act : G.acc? e = none) : False := by
  cases ev : G.ev e with
  | init => exact ni ⟨_,_,ev⟩
  | _ => simp [Exec.Writes,ev,act] at wr

/-- What is known of the execution. -/
structure Known (v : View h runs G) (win : Nat → Nat → Fin 32) : Prop where
  full : Cells.Full v win
  ran : (ℓ.prog program).Runs runs
  events : (ℓ.prog program).Executes runs G

namespace Known
variable (F : Known v win)
include F

theorem whole : Output.Whole v := ⟨F.full.total,F.full.real,F.full.sch⟩

theorem controlled {l : Loc} (ctl : control l) : Accum.Controlled G l := by
  obtain ⟨c',j,lt,rfl⟩ := ctl
  exact Accum.controlled_bytes h F.ran F.events v.admitted c' j lt

theorem shape {x : Σ p, Op E p} (act : G.acc? e = some x) : Shape (⟨G.fp e,x.2⟩ : Access Loc E x.1) := shape_of F.whole F.full.zero act

theorem reached {l : Loc} (far : windowLoc l = false) (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e l) :
    ∃ t r k op, G.ev e = .own t r k (.acc ⟨[l],op⟩) ∧ (Words.fits l op ∨ (∃ u, l = .hand u) ∧ Words.Passed op) := by
  obtain ⟨t,r,k,op,ev,kept⟩ := Words.reached F.ran F.events h.admits.tiles far mem ni at_
  refine ⟨t,r,k,op,ev,?_⟩
  rcases kept with all|⟨l',eq,fit⟩|⟨u,eq,_,_,pass⟩
  · have := all l (List.mem_singleton_self l)
    rw [far] at this; cases this
  · cases eq; exact .inl fit
  cases eq; exact .inr ⟨⟨u,rfl⟩,pass⟩

omit F in
theorem fit_moves {l : Loc} {op : Op Empty .thread} (fit : Words.fits l op) : plain op = false := by
  unfold Words.fits at fit
  split at fit <;> first | rfl | cases fit

omit F in
/-- A cell's access touches cells alone. -/
theorem cells_only {u : Fin ℓ.nctas} {row col : Nat} {n : WithTop Nat} (acc : Cells.Acc v win u row col n e) {l : Loc} (at_ : G.In e l) :
    ∃ u' row' col', l = .cell u' row' col' := by
  have part {u' : Nat} (m : l ∈ Grant.cells u') : ∃ u' row' col', l = .cell u' row' col' := by
    obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp (show l ∈ rectangle u' 0 128 512 by simpa only [Grant.cells] using m)
    exact ⟨_,_,_,eq⟩
  cases acc with
  | grant _ _ _ _ _ _ ev => exact (List.mem_append.mp ((reach ev).mp at_)).elim part part
  | free _ _ _ _ _ ev => exact part ((reach ev).mp at_)
  | mul _ _ _ _ _ _ _ _ ev fp =>
    rw [Exec.In,Exec.fp,ev] at at_
    change l ∈ Access.fp _ at at_
    rw [fp] at at_
    obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp at_
    exact ⟨_,_,_,eq⟩
  | load _ _ _ _ _ _ _ ev =>
    rw [Exec.In,Exec.fp,ev] at at_
    exact ⟨_,_,_,List.mem_singleton.mp at_⟩

/-- A use of cells after their grant reads data. -/
theorem cell_data {u : Fin ℓ.nctas} {row col : Nat} {n : WithTop Nat} (acc : Cells.Acc v win u row col n e) (ne : n ≠ 0) (rd : G.Reads e) :
    (G.rv e).obj = false := by
  refine v.admitted.data rd fun w l rf => ?_
  have at_ := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2
  obtain ⟨u',row',col',rfl⟩ := cells_only acc at_
  obtain ⟨u'',rfl,m,acc'⟩ := Cells.cover F.full at_ (.inl rd) (Shared.not_init rd)
  refine source_value F.full acc' (pos_iff_ne_zero.mpr ?_) rf
  rintro rfl
  exact ne ((grants acc').1.first acc)

omit F in
theorem moved {R : Type} {p : Perf} {op : Op R p} (pl : plain op = true) : op.defined = match op.rv? with | some x => !x.obj | none => true := by
  cases op with
  | read _ u _ => cases u with
    | feed o => cases o <;> first | rfl | cases pl
    | _ => first | rfl | cases pl
  | _ => first | rfl | cases pl

omit F in
/-- An access that moves data is defined where it reads data. -/
theorem moved_ok {x : Σ p, Op E p} (act : G.acc? e = some x) (pl : plain x.2 = true) (data : G.Reads e → (G.rv e).obj = false) : x.2.defined = true := by
  obtain ⟨p,op⟩ := x
  rw [moved pl]
  cases r : op.rv? with
  | none => rfl
  | some y =>
    have rd : G.Reads e := by rw [Exec.Reads,act]; change op.rv?.isSome = true; rw [r]; rfl
    have eq : G.rv e = y := by rw [Exec.rv,act]; change op.rv?.getD _ = y; rw [r]; rfl
    have := data rd
    rw [eq] at this
    simp [this]

/-- **Every write leaves its locations' kind of value, and every access that moves data reads data.** -/
theorem kinds (e : E) : (G.Writes e → ∀ l, G.In e l → Kind l (G.wv e)) ∧
    ∀ x, G.acc? e = some x → plain x.2 = true → (G.Reads e → (G.rv e).obj = false) ∧ (G.Writes e → (G.wv e).obj = false) := by
  refine v.admitted.along F.events.upTo.finite_noninitial (Q := fun e => (G.Writes e → ∀ l, G.In e l → Kind l (G.wv e)) ∧
    ∀ x, G.acc? e = some x → plain x.2 = true → (G.Reads e → (G.rv e).obj = false) ∧ (G.Writes e → (G.wv e).obj = false)) (fun e ih => ?_) e
  -- What a word's step reads is its source's value.
  have found {t : Thread ℓ} {r : Thread ℓ × Nat} {k : Nat} {l : Loc} {op : Op Empty .thread} (ev : G.ev e = .own t r k (.acc ⟨[l],op⟩))
      (rd : G.Reads e) (far : ∀ y, Kind l y → y.obj = true) : Kind l (G.rv e) := by
    obtain ⟨w,rf,ww,aw,same⟩ := v.admitted.word rd (l := l) (by rw [Exec.fp,ev]; rfl)
    have kind := (ih w (.inr ⟨l,rf⟩)).1 ww l aw
    rw [same (far _ kind)]
    exact kind
  have left {x : Σ p, Op E p} (act : G.acc? e = some x) (pl : plain x.2 = true) (wr : G.Writes e) : (G.wv e).obj = false := by
    cases ev : G.ev e with
    | init l' z => simp [Exec.acc?,ev] at act
    | own t r k y =>
      rw [Exec.acc?,ev] at act
      cases y with
      | acc y =>
        obtain ⟨_,op⟩ := y
        cases act
        cases op with
        | write => simp [Exec.wv,Exec.acc?,ev,Op.mapR,Val.obj]
        | read => simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
        | _ => cases pl
      | _ => cases act
    | unit g y =>
      rw [Exec.acc?,ev] at act
      obtain ⟨fp,op⟩ := y
      cases act
      cases op with
      | write => simp [Exec.wv,Exec.acc?,ev,Val.obj]
      | read => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
      | copy s =>
        have : G.wv e = G.rv s := by simp [Exec.wv,Exec.acc?,ev]
        rw [this]
        obtain ⟨same,no,y,act',pl'⟩ := copy_of F.whole F.full.zero ev
        by_cases rd : G.Reads s
        · exact ((ih s (.inl ⟨same,no,wr⟩)).2 y act' pl').1 rd
        rw [Exec.Reads,act'] at rd
        change ¬y.2.rv?.isSome = true at rd
        simp only [Option.not_isSome_iff_eq_none] at rd
        rw [Exec.rv,act',Option.bind_some,rd]
        rfl
      | _ => cases pl
  constructor
  · intro wr l at_
    by_cases ni : G.IsInit e
    · exact initial v ni at_
    have mem : G.IsMemOp e := .inr wr
    have words (far : windowLoc l = false) (one : ∀ u, l ≠ .hand u) (obj : ∀ y, Kind l y → y.obj = true) (no : ∀ c g, l ≠ .wg c g) : Kind l (G.wv e) := by
      obtain ⟨t,r,k,op,ev,fit|⟨⟨u,eq⟩,_⟩⟩ := F.reached far mem ni at_
      swap; · exact absurd eq (one u)
      obtain ⟨o,up,bl,y,rfl⟩ : ∃ o up bl y, op = .rmw o up bl y := by
        rw [Exec.Writes,Exec.acc?,ev] at wr
        cases op with
        | rmw => exact ⟨_,_,_,_,rfl⟩
        | read => cases wr
        | _ => cases l <;> cases fit
      have rd : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
      have value : G.wv e = (up.eval (G.rv e)).getD (G.rv e) := by simp [Exec.wv,Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
      rw [value]
      exact (steps fit (fun c b k z n w eq eq' => by subst eq; subst eq'; exact formed v ev at_) (found ev rd obj) no).1
    have data (ctl : ¬control l) (soft : ∀ u r c, l ≠ .cell u r c) (hand : windowLoc l = false → ∃ u, l = .hand u) : (G.wv e).obj = false := by
      obtain ⟨x,act⟩ : ∃ x, G.acc? e = some x := by
        cases act : G.acc? e with
        | none => exact (Exec.Writes.acc wr ni act).elim
        | some x => exact ⟨x,rfl⟩
      rcases F.shape act with pl|⟨small,_,fp⟩|⟨used',fp⟩|m
      · exact left act pl wr
      · rw [Exec.In,show G.fp e = _ from fp] at at_
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp at_
        have := List.mem_range.mp hj
        exact (ctl ⟨_,_,by omega,rfl⟩).elim
      · rw [Exec.In,show G.fp e = _ from fp] at at_
        obtain rfl := List.mem_singleton.mp at_
        have far : windowLoc l = false := by cases l <;> first | rfl | cases used'
        obtain ⟨u,rfl⟩ := hand far
        obtain ⟨t,r,k,op,ev,fit|⟨_,pass⟩⟩ := F.reached far mem ni (by rw [Exec.In,show G.fp e = _ from fp]; exact List.mem_singleton_self _)
        · cases fit
        rcases pass with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,_,rfl⟩
        · simp [Exec.wv,Exec.acc?,ev,Op.mapR,Val.obj]
        simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
      obtain ⟨u,rfl,n,acc⟩ := Cells.cover F.full m mem ni
      obtain ⟨_,_,_,rfl⟩ := cells_only acc at_
      exact absurd rfl (soft _ _ _)
    cases l with
    | cell => trivial
    | byte => exact fun ctl => data ctl nofun nofun
    | heap => exact fun ctl => data ctl nofun nofun
    | hand u => exact fun ctl => data ctl nofun fun _ => ⟨u,rfl⟩
    | wg c' g =>
      obtain ⟨t,r,k,op,ev,fit|⟨⟨u,eq⟩,_⟩⟩ := F.reached rfl mem ni at_
      swap; · cases eq
      have act : G.acc? e = some ⟨.thread,op.mapR Empty.elim⟩ := by rw [Exec.acc?,ev]
      have shape := F.shape act
      rw [Exec.fp,ev] at shape
      rcases shape with pl|⟨_,_,fp⟩|⟨used',fp⟩|m
      · rw [plain_mapR,fit_moves fit] at pl; cases pl
      · change [Loc.wg c' g] = _ at fp
        cases congrArg List.length fp
      · cases fp; cases used'
      cases List.mem_singleton.mp m
    | bar => exact words rfl nofun (by rintro _ ⟨_,rfl,_⟩; rfl) nofun
    | _ => exact words rfl nofun (by rintro _ ⟨_,rfl⟩; rfl) nofun
  refine fun x act pl => ⟨fun rd => ?_,left act pl⟩
  have ni := Shared.not_init rd
  refine v.admitted.data rd fun w l rf => ?_
  obtain ⟨ww,_,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have prior := (ih w (.inr ⟨l,rf⟩)).1 ww l aw
  by_cases ctl : control l
  · by_contra obj
    simp only [Bool.not_eq_false] at obj
    have ok := (F.controlled ctl).defined (.inl rd) ni at_ x act
    have rv := (v.admitted.wf.rv_wf e rd).obj_of rf obj
    obtain ⟨p,op⟩ := x
    rw [moved pl] at ok
    rw [Exec.Reads,act] at rd
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (show op.rv?.isSome = true from rd)
    have eq : G.rv e = y := by rw [Exec.rv,act]; change op.rv?.getD _ = y; rw [hy]; rfl
    rw [hy] at ok
    rw [eq] at rv
    simp [rv] at ok
  have words (far : windowLoc l = false) (one : ∀ u, l ≠ .hand u) : False := by
    obtain ⟨t,r,k,op,ev,fit|⟨⟨u,eq⟩,_⟩⟩ := F.reached far (.inl rd) ni at_
    swap; · exact absurd eq (one u)
    rw [Exec.acc?,ev] at act
    cases act
    rw [plain_mapR,fit_moves fit] at pl; cases pl
  cases l with
  | cell u r c' =>
    obtain ⟨u',rfl,n,acc⟩ := Cells.cover F.full at_ (.inl rd) ni
    refine source_value F.full acc (pos_iff_ne_zero.mpr ?_) rf
    rintro rfl
    obtain ⟨_,_,_,_,_,ev⟩ := (grants acc).1
    rw [Exec.acc?,ev] at act
    cases act; cases pl
  | byte => exact prior ctl
  | heap => exact prior ctl
  | hand => exact prior ctl
  | _ => exact (words rfl nofun).elim

/-- A free finds data. -/
theorem free_finds {t : Thread ℓ} {r : Thread ℓ × Nat} {q : Nat} {cs : List Loc} {y : Val} {u : Fin ℓ.nctas} {row col : Nat} {n : WithTop Nat}
    (acc : Cells.Acc v win u row col n e) (ne : n ≠ 0) (ev : G.ev e = .own t r q (.acc ⟨cs,.rmw .weak (.dealloc 0 16) none y⟩)) : ∃ m, y = .num m := by
  have rd : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have eq : G.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  rcases v.admitted.wf.rv_wf e rd with ⟨bad,_⟩|⟨⟨m,num,_⟩,_⟩
  · rw [F.cell_data acc ne rd] at bad; cases bad
  exact ⟨m,eq.symm.trans num⟩

/-- **Every access is defined.** -/
theorem defined {x : Σ p, Op E p} (act : G.acc? e = some x) : x.2.defined = true := by
  obtain ⟨ni,mem⟩ := Exec.acc_mem (Option.mem_def.mpr act)
  rcases F.shape act with pl|⟨small,-,fp⟩|⟨used',fp⟩|m
  · exact moved_ok act pl ((F.kinds e).2 x act pl).1
  · rename_i c' off
    have at_ : G.In e (octet c' off) := by
      rw [Exec.In,show G.fp e = _ from fp]
      exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
    exact (F.controlled ⟨c',off,by omega,rfl⟩).defined mem ni at_ x act
  · rename_i l
    have at_ : G.In e l := by rw [Exec.In,show G.fp e = _ from fp]; exact List.mem_singleton_self _
    have far : windowLoc l = false := by cases l <;> first | rfl | cases used'
    by_cases al : ∃ u, l = .alloc u
    · obtain ⟨u,rfl⟩ := al
      exact Cells.allocator_defined F.full at_ act
    obtain ⟨t,r,k,op,ev,kind⟩ := F.reached far mem ni at_
    rw [Exec.acc?,ev] at act
    cases act
    have source (rd : G.Reads e) : ∃ w, Kind l (G.wv w) ∧ ((G.wv w).obj = true → G.rv e = G.wv w) ∧ ((G.wv w).obj = false → (G.rv e).obj = false) := by
      obtain ⟨w,rf,ww,aw,same⟩ := v.admitted.word rd (l := l) (by rw [Exec.fp,ev]; rfl)
      refine ⟨w,(F.kinds w).1 ww l aw,same,fun soft => v.admitted.data rd fun w' l' rf' => ?_⟩
      have at' := (v.admitted.wf.rf_wf _ _ _ rf').2.2.2
      rw [Exec.In,Exec.fp,ev] at at'
      cases List.mem_singleton.mp at'
      rwa [v.admitted.wf.rf_unique _ _ _ _ rf' rf]
    rcases kind with fit|⟨⟨u,rfl⟩,pass⟩
    · have obj : ∀ y, Kind l y → y.obj = true := by
        cases l <;> first | (cases fit) | (rintro _ ⟨_,rfl,_⟩; rfl)
      cases op with
      | rmw o up bl y =>
        obtain ⟨w,kind,same,_⟩ := source (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
        have eq : y = G.wv w := by rw [← same (obj _ kind)]; simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
        subst eq
        exact (steps fit (fun c b k z n w eq eq' => by subst eq; subst eq'; exact formed v ev at_) kind (by rintro _ _ rfl; cases used')).2
          fun u eq => al ⟨u,eq⟩
      | read o u y =>
        obtain ⟨w,kind,same,_⟩ := source (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
        have eq : y = G.wv w := by rw [← same (obj _ kind)]; simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
        subst eq
        obtain ⟨c',rfl,ok⟩ := waits fit kind fun u eq => al ⟨u,eq⟩
        exact ok
      | _ => cases l <;> cases fit
    rcases pass with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,y,rfl⟩
    · rfl
    have rd : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
    obtain ⟨w,kind,_,soft⟩ := source rd
    have data := soft (kind (by rintro ⟨_,_,_,eq⟩; cases eq))
    have eq : G.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
    rw [eq] at data
    rcases (v.admitted.wf.rv_wf e rd) with ⟨bad,_⟩|⟨⟨n,num,_⟩,_⟩
    · rw [eq,data] at bad; cases bad
    rw [eq] at num
    subst num
    rfl
  obtain ⟨u,rfl,n,acc⟩ := Cells.cover F.full m mem ni
  by_cases z : n = 0
  · subst z
    obtain ⟨_,_,_,_,y,ev⟩ := (grants acc).1
    have read := (grant_value F.full acc m).1
    have eq : G.rv e = y := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
    rw [Exec.acc?,ev] at act
    cases act
    rw [eq] at read
    subst read
    rfl
  cases acc with
  | grant => exact absurd rfl z
  | mul lead won at_ site two here turn issue ev fp kind =>
    have acc := Cells.Acc.mul (row := 0) lead won at_ site two here turn issue ev fp kind
    refine moved_ok act ?_ (F.cell_data acc z)
    rw [Exec.acc?,ev] at act
    cases act
    rcases kind with ⟨_,k⟩|⟨⟨_,k⟩,_⟩ <;> rw [k] <;> rfl
  | load cta four at_ site low turn issue ev =>
    have acc := Cells.Acc.load (win := win) cta four at_ site low turn issue ev
    refine moved_ok act ?_ (F.cell_data acc z)
    rw [Exec.acc?,ev] at act
    cases act
    rfl
  | free cta zero live line name ev =>
    have acc := Cells.Acc.free (win := win) (row := 0) (col := 0) cta zero live line name ev
    obtain ⟨m,rfl⟩ := F.free_finds acc z ev
    rw [Exec.acc?,ev] at act
    cases act
    rfl

/-- **Nothing overwrites an object's state unread.** -/
theorem kept (co : G.co w e) (next : ∀ x, G.co w x → ¬G.co x e) (obj : (G.wv w).obj = true) : G.Reads e := by
  obtain ⟨ww,we,l,aw,at_⟩ := v.admitted.wf.co_wf _ _ co
  have ne : w ≠ e := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
  have ni : ¬G.IsInit e := fun i => v.admitted.co_cycle co (v.admitted.wf.co_init _ _ i ww ⟨_,at_,aw⟩ ne.symm)
  by_cases ctl : control l
  · exact (F.controlled ctl).kept co at_ obj
  have kind := (F.kinds w).1 ww l aw
  have words (far : windowLoc l = false) (one : ∀ u, l ≠ .hand u) : G.Reads e := by
    obtain ⟨t,r,k,op,ev,fit|⟨⟨u,eq⟩,_⟩⟩ := F.reached far (.inr we) ni at_
    swap; · exact absurd eq (one u)
    cases op with
    | rmw => rw [Exec.Reads,Exec.acc?,ev]; rfl
    | read => rw [Exec.Reads,Exec.acc?,ev]; rfl
    | _ => cases l <;> cases fit
  have soft (data : (G.wv w).obj = false) : G.Reads e := by rw [data] at obj; cases obj
  cases l with
  | cell u r c' =>
    obtain ⟨u',rfl,_⟩ := Cells.cover F.full at_ (.inr we) ni
    exact cell_kept F.full co next aw at_ obj
  | byte => exact soft (kind ctl)
  | heap => exact soft (kind ctl)
  | hand => exact soft (kind ctl)
  | _ => exact words rfl nofun

/-- **Nothing touches `.local` memory.** -/
theorem nonlocal {l : Loc} (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e l) : G.space l ≠ .local := by
  intro loc
  rw [v.index.part.events.space] at loc
  obtain ⟨n,c',t,j,rfl⟩ : ∃ n c t j, l = .byte n (some (c,some t)) j := by
    change program.V.spaceOf l = _ at loc
    rcases l with ⟨_,_|⟨_,_|_⟩,_⟩|_|_|_|_|_|_|_|_ <;> simp only [Vars.spaceOf] at loc <;> first
      | exact ⟨_,_,_,_,rfl⟩ | cases loc | (split at loc <;> cases loc)
  rcases F.whole.outer_access mem ni at_ (.inr (.inr ⟨_,_,_,_,rfl⟩)) with ⟨t',i,s,se⟩|⟨_,⟨_,al,_⟩|⟨_,_,_,eq⟩⟩
  · obtain ⟨_,_,_,_,_,-,-,-,-,-,-,-,al⟩ := se.cell
    obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte al
    cases eq
  · obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte al
    cases eq
  cases eq

theorem valid : ¬G.Invalid := by
  rintro (⟨e,x,act,bad⟩|⟨w,e,co,next,obj,no⟩|⟨e,l,st,at_,loc⟩)
  · rw [F.defined act] at bad; cases bad
  · exact no (F.kept co next obj)
  have act : ∃ x, G.acc? e = some x := by
    cases he : G.ev e with
    | init => simp [Exec.strong,Exec.scope?,Exec.acc?,he] at st
    | unit => simp [Exec.acc?,he]
    | own t r k x => cases x <;> simp [Exec.In,Exec.fp,Ev.fp,Exec.strong,Exec.scope?,Exec.acc?,he] at at_ st ⊢
  obtain ⟨x,act⟩ := act
  obtain ⟨ni,mem⟩ := Exec.acc_mem (Option.mem_def.mpr act)
  exact F.nonlocal mem ni at_ loc

/-- **Only an allocator's state is ever owed.** -/
theorem owed (own : (G.wv w).owed = true) : ∃ u, G.In w (.alloc u) := by
  have wr := Exec.writes_of_owed own
  have soft (data : (G.wv w).obj = false) : ∃ u, G.In w (.alloc u) := by
    cases eq : G.wv w <;> rw [eq] at own data <;> first | (cases own) | cases data
  have of_kind {l : Loc} (at_ : G.In w l) (hard : ¬control l) (cell : ∀ u r c, l ≠ .cell u r c) : ∃ u, G.In w (.alloc u) := by
    have kind := (F.kinds w).1 wr l at_
    cases l with
    | alloc u => exact ⟨u,at_⟩
    | cell => exact absurd rfl (cell _ _ _)
    | byte => exact soft (kind hard)
    | heap => exact soft (kind hard)
    | hand => exact soft (kind hard)
    | wg => rw [show G.wv w = .wg 0 0 from kind] at own; cases own
    | bar => obtain ⟨_,eq,_⟩ := kind; rw [eq] at own; cases own
    | _ => obtain ⟨_,eq⟩ := kind; rw [eq] at own; cases own
  by_cases ni : G.IsInit w
  · obtain ⟨l,z,ev⟩ := ni
    have at_ : G.In w l := by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton_self l
    by_cases ctl : control l
    · obtain ⟨c',j,_,rfl⟩ := ctl
      rw [Exec.wv,ev] at own
      change z.owed = true at own
      rw [v.index.part.events.initial_value ev] at own
      cases own
    refine of_kind at_ ctl ?_
    rintro u r c' rfl
    rw [Exec.wv,ev] at own
    change z.owed = true at own
    rw [v.index.part.events.initial_value ev] at own
    cases own
  cases act : G.acc? w with
  | none => exact (Exec.Writes.acc wr ni act).elim
  | some x =>
  obtain ⟨_,mem⟩ := Exec.acc_mem (Option.mem_def.mpr act)
  have def' := F.defined act
  rcases F.shape act with pl|⟨small,count,fp⟩|⟨used',fp⟩|m
  · exact soft (((F.kinds w).2 x act pl).2 wr)
  · have fresh {o : Strength (Rd × Wr)} {n' : Nat} {tx : Int} {y : Val} (ok : ((Upd.mb n' tx).eval y).isSome) :
        (((Upd.mb n' tx).eval y).getD y).owed = false := by
      obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp ok
      rw [eq]
      cases y <;> simp only [Upd.eval,Upd.mbStep] at eq <;> try cases eq
      split at eq <;> cases eq
      rfl
    have value : (G.wv w).owed = false := by
      cases ev : G.ev w with
      | init => exact (ni ⟨_,_,ev⟩).elim
      | own t r k y =>
        rw [Exec.acc?,ev] at act
        cases y with
        | acc y =>
          obtain ⟨_,op⟩ := y
          cases act
          cases op with
          | fresh => simp [Exec.wv,Exec.acc?,ev,Op.mapR,Val.owed]
          | read => simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
          | rmw o up =>
            cases up <;> cases count
            have := fresh (o := o) def'
            simpa [Exec.wv,Exec.acc?,ev,Op.mapR] using this
          | _ => cases count
        | _ => cases act
      | unit g y =>
        rw [Exec.acc?,ev] at act
        obtain ⟨_,op⟩ := y
        cases act
        cases op with
        | read => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
        | rmw o up =>
          cases up <;> cases count
          have := fresh (o := o) def'
          simpa [Exec.wv,Exec.acc?,ev] using this
        | _ => cases count
    rw [value] at own; cases own
  · rename_i l
    exact of_kind (by rw [Exec.In,show G.fp w = _ from fp]; exact List.mem_singleton_self _) (by rintro ⟨_,_,_,rfl⟩; cases used')
      (by rintro _ _ _ rfl; cases used')
  obtain ⟨u,rfl,n,acc⟩ := Cells.cover F.full m mem ni
  by_cases z : n = 0
  · subst z
    rw [(grant_value F.full acc m).2] at own; cases own
  cases acc with
  | grant => exact absurd rfl z
  | mul lead won at_ site two here turn issue ev fp kind =>
    rcases kind with ⟨_,k⟩|⟨⟨_,k⟩,_⟩
    · simp [Exec.wv,Exec.acc?,ev,k,Val.owed] at own
    simp [Exec.Writes,Exec.acc?,ev,k,Op.writes] at wr
  | load _ _ _ _ _ _ _ ev => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | free cta zero live line name ev =>
    obtain ⟨m,rfl⟩ := F.free_finds (Cells.Acc.free (win := win) (row := 0) (col := 0) cta zero live line name ev) z ev
    simp [Exec.wv,Exec.acc?,ev,Op.mapR,Upd.eval,Val.owed] at own

end Known

section
variable (h) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted)
include h hr hx ad

/-- **`Sound.valid`.** -/
theorem valid : ¬G.Invalid := by
  obtain ⟨v,win,F⟩ := full h hr hx ad
  exact (Known.mk F hr hx).valid

/-- **Only an allocator's state is ever owed.** -/
theorem owed_at : ∀ w, (G.wv w).owed = true → ∃ u, G.In w (.alloc u) := by
  obtain ⟨v,win,F⟩ := full h hr hx ad
  exact fun _ => (Known.mk F hr hx).owed
end

end Lachesis.Gemm.Valid
