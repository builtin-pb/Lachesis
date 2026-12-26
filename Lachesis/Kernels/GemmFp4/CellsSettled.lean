import Kernels.GemmFp4.CellsGates

/-! # Access order between accumulators, loads, and scale copies -/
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

structure Of (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (u a b : Nat) (n : Nat) (e : E) : Prop where
  here : G.In e (.cell u a b)
  low : a < 128
  use : Acc G runs nm u a b n e


include hx in
theorem spaced : G.space (.cell u a b) = .tmem := by rw [hx.space]; rfl

theorem unit_writes (ev : G.ev x = .unit g X) : G.Writes x ↔ X.op.writes = true := by rw [Exec.Writes,Exec.acc?,ev]; rfl

theorem Work.writes (w : Work G runs nm t i k n q o x X) : G.Writes x ↔ X.op.writes = true := by
  obtain ⟨_,_,_,_,_,_,ev,_⟩ := w.issued; exact unit_writes ev

/-- A multiply neither reads nor writes data in another way than these. -/
theorem sum_op (op : (∃ w : Nat, X.op = .write .weak w) ∨ ¬(j = 0 ∧ k = 0) ∧ ∃ w, X.op = .read .weak (.feed .acc) w) :
    X.op.obj = false ∧ (X.op.operand? = none ∧ X.op.writes = true ∨ X.op.operand? = some .acc ∧ X.op.writes = false) := by
  rcases op with ⟨_,op⟩ | ⟨_,_,op⟩ <;> rw [op] <;> [exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩; exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩]

include adm h hr hx ad key total in
theorem load_starts (low : kind t < 4) (did : Did runs t ⟨1,i,1,k,734⟩ m r) (hg : G.ev g = .own t (t,m) 0 (.issue .tcLd)) (ev : G.ev x = .unit g X)
    (data : G.obj x = false) : ∃ m r f, Did runs t ⟨1,i,0,0,725⟩ m r ∧ G.ev f = .own t (t,m) 0 (.fence .tcAfter) ∧ G.BasePath f x := by
  obtain ⟨m',r',less,d⟩ := did.prior adm h hr hx ad (made_epilogue (win := wins ℓ t) low did.inside).2.1 (by earlier)
  obtain ⟨f,_,hf⟩ := d.fence key total fun _ => rfl
  exact ⟨m',r',f,d,hf,(Exec.CausalPo.base (.of (hx.upTo.order hf hg (.inl less)) (.inl (by rw [Exec.tcgen05,Exec.tcgen05,hf,hg]; rfl)) (Exec.allocator_fence hf))).trans
    (Exec.IssueEdge.base ⟨data,by rw [Exec.issueOf,ev]⟩)⟩

/-- Two accesses of an accumulator's turn, one a write, are pipelined. -/
theorem sum_pipe {i j j' : Nat} (hx : X.op.operand? = none ∨ X.op.operand? = some .acc) (hy : Y.op.operand? = none ∨ Y.op.operand? = some .acc)
    (one : X.op.operand? = none ∨ Y.op.operand? = none) : Exec.pipes (sumOp i j,X.op.operand?) (sumOp i j',Y.op.operand?) = true := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx,hy] at one ⊢ <;> first | (simp [Exec.pipes]; done) | simp at one


include adm h hr hx ad key inj total in
theorem order (lt : n < m) (ax : Of G runs nm u a b n x) (ay : Of G runs nm u a b m y) (wr : G.Writes x ∨ G.Writes y) :
    G.BaseCause x y := by
  obtain ⟨inX,low,ax⟩ := ax
  obtain ⟨inY,_,ay⟩ := ay
  have cell : ∃ l, G.In x l ∧ G.space l = .tmem := ⟨_,inX,spaced hx⟩
  cases ay with
  | @sum t i k j n q _ Y at_ work two home col op =>
    obtain ⟨_,above,_,_⟩ := sums_line at_
    obtain ⟨m,r,f,d,hf,st⟩ := work.starts adm h hr hx ad key total (by omega) rfl (sum_op op).1
    cases ax with
    | @sum t' i' k' j' n' q' _ X at' work' two' home' col' op' =>
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain ⟨m',r',g,did,_,hg,ev,_⟩ := work'.issued
      have := (sums_line at').2.2.1
      exact ((passed_on adm h hr hx ad key inj total work'.lead did (i := i') (by earlier) hg rfl ev (unit_data ev (sum_op op').1) cell d hf (by omega))).path st
    | @load t' i' k' m' r' _ g z low' home' did few issue ev col' =>
      have data : G.obj x = false := unit_data ev rfl
      have same : pair t' = pair t := by unfold pair at home ⊢; omega
      by_cases early : k' ≤ 1
      · exact ((loaded_on adm h hr hx ad key inj total low' did (i := i') (by earlier) issue ev data cell work.lead.warp work.lead.first same d hf (by omega))).path st
      · refine ((loaded_on adm h hr hx ad key inj total low' did (i := i'+1) (by earlier) issue ev data cell work.lead.warp work.lead.first same d hf ?_)).path st
        unfold strip at col'
        split at col' <;> omega
    | fill _ _ _ _ col' | use _ _ _ col' => omega
  | @load t i k m r _ g z low' home did few issue ev col =>
    obtain ⟨m₁,r₁,f,d,hf,st⟩ := load_starts adm h hr hx ad key total low' did issue ev (unit_data ev rfl)
    cases ax with
    | @sum t' i' k' j' n' q' _ X at' work' two' home' col' op' =>
      obtain ⟨m',r',g',did',_,hg,ev',_⟩ := work'.issued
      have := (sums_line at').2.2.1
      have same : pair t' = pair t := by unfold pair at home' ⊢; omega
      have fill {m r f} (d : Did runs t ⟨1,i',0,0,725⟩ m r) (hf : G.ev f = .own t (t,m) 0 (.fence .tcAfter)) :=
        filled adm h hr hx ad key inj total work'.lead did' (by earlier) hg rfl ev' (unit_data ev' (sum_op op').1) cell d hf low' same
      rcases (show i' ≤ i by omega).eq_or_lt with rfl | less
      · exact ((fill d hf)).path st
      · obtain ⟨m₂,r₂,before,d₂⟩ := d.prior adm h hr hx ad (made_epilogue (win := wins ℓ t) low' (less.trans d.inside)).2.1 (by earlier)
        obtain ⟨f',_,hf'⟩ := d₂.fence key total fun _ => rfl
        exact (((fill d₂ hf')).path (tc_path hx hf' hf before (.inl rfl) (.inl rfl))).path st
    | load _ _ _ _ _ ev' => rcases wr with wr | wr <;> rw [unit_writes (by assumption)] at wr <;> cases wr
    | fill _ _ _ _ col' | use _ _ _ col' => unfold strip at col; split at col <;> omega
  | @fill t i k q n z _ Y at_ work home unit col _ op =>
    obtain ⟨_,above,_,_⟩ := fills_line at_
    obtain ⟨w,op,_⟩ := op
    cases ax with
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | @fill t' i' k' q' n' z' _ X at' work' home' unit' col' whole op' =>
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain rfl : q' = q := by omega
      obtain ⟨w',op',_⟩ := op'
      exact Exec.BasePath.reach (fill_fill adm h hr hx ad key total low work' at' ⟨w',op'⟩ home' whole work rfl ⟨w,op⟩ (step_order work.step (by omega)))
    | @use t' i' k' j' n' q' _ X at' work' home' col' op' =>
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain ⟨w',op'⟩ := op'
      refine Exec.BasePath.reach (work'.pipe hx work ?_ (by rw [op,op']; rfl))
      rcases step_order work.step (show i' * steps ℓ + k' < i * steps ℓ + k by omega) with l | ⟨rfl,l⟩ <;> earlier
  | @use t i k j n q _ Y at_ work home col op =>
    obtain ⟨_,above,_,few⟩ := sums_line at_
    obtain ⟨w,op⟩ := op
    cases ax with
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | @fill t' i' k' q' n' z' _ X at' work' home' unit' col' _ op' =>
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain ⟨_,_,below,_⟩ := fills_line at'
      obtain ⟨w',op',_⟩ := op'
      obtain rfl : j = reader q' := by unfold reader; split <;> omega
      refine Exec.BasePath.reach (fill_use hx work' work ?_ (by rw [op']; rfl) (by rw [op]; rfl) ⟨_,inX,inY⟩)
      rcases Nat.lt_or_ge (i' * steps ℓ + k') (i * steps ℓ + k) with l | l
      · rcases step_order work.step l with l | ⟨rfl,l⟩ <;> earlier
      · obtain ⟨rfl,rfl⟩ := step_same work'.step work.step (show i' * steps ℓ + k' = i * steps ℓ + k by omega); earlier
    | @use _ _ _ _ _ _ _ X _ work' _ _ op' =>
      obtain ⟨w',op'⟩ := op'
      rcases wr with wr | wr
      · rw [work'.writes,op'] at wr; cases wr
      · rw [work.writes,op] at wr; cases wr

include hx inj in
/-- **A write and another access of one turn** are of one unit, or pipelined. -/
theorem peer (ax : Of G runs nm u a b n x) (ay : Of G runs nm u a b n y) (wr : G.Writes x) :
    (G.SameUnit x y ∧ (G.operand? y).any (· != .acc) = false) ∨ G.BaseCause x y ∨ G.BaseCause y x := by
  obtain ⟨_,_,ax⟩ := ax
  obtain ⟨_,_,ay⟩ := ay
  generalize hn : n = n' at ay
  cases ax with
  | @sum t i k j n q _ X at_ work two home col op =>
    cases ay with
    | load _ _ _ _ _ _ _ | use _ _ _ _ _ => omega
    | fill _ _ _ _ col' => omega
    | @sum t' i' k' j' n' q' _ Y at' work' two' home' col' op' =>
      obtain rfl : i' = i := by omega
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain rfl : q' = q := by omega
      obtain ⟨_,ox⟩ := sum_op op
      obtain ⟨_,oy⟩ := sum_op op'
      have free : X.op.operand? = none := by
        rcases ox with ⟨o,_⟩ | ⟨_,no⟩
        · exact o
        · rw [work.writes,no] at wr; cases wr
      have ox' : X.op.operand? = none ∨ X.op.operand? = some .acc := .inl free
      have oy' : Y.op.operand? = none ∨ Y.op.operand? = some .acc := oy.imp And.left And.left
      rcases Spot.total ⟨1,i',1,k,n⟩ ⟨1,i',1,k',n'⟩ with l | l | l
      · exact .inr (.inl (Exec.BasePath.reach (work.pipe hx work' l (sum_pipe ox' oy' (.inl free)))))
      · injection l with _ _ _ hk hl
        subst hk hl
        obtain ⟨_,_,_,_,_,_,ev,_⟩ := work'.issued
        refine .inl ⟨work.same inj work',?_⟩
        rw [unit_operand ev]
        rcases oy' with o|o <;> rw [o] <;> rfl
      · exact .inr (.inr (Exec.BasePath.reach (work'.pipe hx work l (sum_pipe oy' ox' (.inr free)))))
  | load _ _ _ _ _ ev => rw [unit_writes ev] at wr; cases wr
  | @fill t i k q n z _ X at_ work home unit col _ op =>
    cases ay with
    | load _ _ _ _ _ _ _ | use _ _ _ _ _ => omega
    | sum _ _ _ _ col' => omega
    | @fill t' i' k' q' n' z' _ Y at' work' home' unit' col' _ op' =>
      obtain ⟨rfl,rfl⟩ := step_same (i := i) (i' := i') work.step work'.step (by omega)
      obtain rfl := lead_one work.lead work'.lead (by omega)
      obtain rfl : q' = q := by omega
      cases at_.symm.trans at'
      subst unit unit'
      obtain ⟨_,_,_,_,_,_,ev,_⟩ := work'.issued
      obtain ⟨_,op',_⟩ := op'
      refine .inl ⟨work.same inj work',?_⟩
      rw [unit_operand ev,op']
      rfl
  | use _ work _ _ op => obtain ⟨_,op⟩ := op; rw [work.writes,op] at wr; cases wr

end Lachesis.GemmFp4.Cells
