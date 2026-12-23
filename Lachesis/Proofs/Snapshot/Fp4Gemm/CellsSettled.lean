import Proofs.Snapshot.Fp4Gemm.CellsOrder
import Proofs.Snapshot.Fp4Gemm.CellsWord
import Proofs.Snapshot.Fp4Gemm.LedgerTurns

/-! # The turns of a cell

`turns_of`: the uses of a cell, numbered by `Acc`, are the turns of the general argument (`Exec.Turns`), so no two race and none
reads what the grant left. `Acc.split` says the four kinds of uses at once. With the allocators' words and the pairs' bytes that is all of Tensor Memory (`settled_tensor`). -/
namespace Lachesis.Fp4.Cells
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t s : Thread ℓ} {u a b : Nat}
  {i i' j k k' m n n' q q' : Nat} {p : Spot} {r r' : StepOut Loc} {o o' : AsyncOp} {e f g x y : E} {X Y : Access Loc E .unit}

/-- The use is one of this cell. -/
structure Of (T : Tale v (fun t => (runs t).length) wins) (u a b : Nat) (n : WithTop Nat) (e : E) : Prop where
  here : G.In e (.cell u a b)
  low : a < 128
  use : Acc T u a b n e

theorem spaced (v : View ℓ runs G) : G.space (.cell u a b) = .tmem := by rw [v.index.part.events.space]; rfl

theorem lift_lt {m n : Nat} : ((m : Nat) : WithTop Nat) < ((n : Nat) : WithTop Nat) ↔ m < n := WithTop.coe_lt_coe

theorem lift_inj {m n : Nat} : ((m : Nat) : WithTop Nat) = ((n : Nat) : WithTop Nat) ↔ m = n := WithTop.coe_inj

/-- What an access does, from its unit's event. -/
theorem unit_writes (ev : G.ev x = .unit g X) : G.Writes x ↔ X.op.writes = true := by rw [Exec.Writes,Exec.acc?,ev]; rfl

theorem Work.writes (w : Work T t i k n q o x X) : G.Writes x ↔ X.op.writes = true := by
  obtain ⟨_,_,_,_,_,_,ev,_⟩ := w.issued; exact unit_writes ev

/-- A multiply neither reads nor writes data in another way than these. -/
theorem sum_op (op : (∃ w : Nat, X.op = .write .weak w) ∨ ¬(j = 0 ∧ k = 0) ∧ ∃ w, X.op = .read .weak (.feed .acc) w) :
    X.op.obj = false ∧ (X.op.operand? = none ∧ X.op.writes = true ∨ X.op.operand? = some .acc ∧ X.op.writes = false) := by
  rcases op with ⟨_,op⟩ | ⟨_,_,op⟩ <;> rw [op] <;> [exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩; exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩]

/-- What a unit's access moves: data, not an object's state nor a map's, and none that is left over. -/
structure Moves (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (x : E) (X : Access Loc E .unit) : Prop where
  data : X.op.obj = false
  map : ∀ a ok, X.op.operand? ≠ some (.map a ok)
  one : ¬(X.op.reads = true ∧ X.op.writes = true)
  full : X.op.writes = true → G.wv x ≠ .leftover

/-- **The four kinds of uses**: the grant is turn 0 and the free turn `⊤`, and in between are loads of the epilogue and the lead's work,
which lies between its step's after-fence and commit. -/
theorem Acc.split {n : WithTop Nat} (h : Acc T u a b n x) :
    (n = 0 ∧ ∃ t m r fp y, Did T t ⟨0,0,0,0,643⟩ m r ∧ t.2.val = 0 ∧ rank t = 0 ∧ u / 2 = pair t ∧ v.name x = .own t m 4 0 ∧
      G.ev x = .own t (t,m) 4 (.acc ⟨fp,.rmw .weak (.alloc 0 16) none y⟩)) ∨
    (n = ⊤ ∧ ∃ t m r fp y, Did T t (farewell t 881) m r ∧ t.2.val = 0 ∧ t.1.val = u ∧ v.name x = .own t m 2 1 ∧
      G.ev x = .own t (t,m) 2 (.acc ⟨fp,.rmw .weak (.dealloc 0 16) none y⟩)) ∨
    0 < n ∧ n < ⊤ ∧ b < 512 ∧ ((∃ t i k m r g X, kind t < 4 ∧ t.1.val = u ∧ Did T t ⟨1,i,1,k,734⟩ m r ∧ G.ev g = .own t (t,m) 0 (.issue .tcLd) ∧ G.ev x = .unit g X ∧ Moves G x X) ∨
      ∃ t i k n q o X, Work T t i k n q o x X ∧ 467 < n ∧ n < 611 ∧ o.tcgen05 = true ∧ o.committed = true ∧ u / 2 = pair t ∧ Moves G x X) := by
  have mid (m : Nat) : (0 : WithTop Nat) < ((m+1 : Nat) : WithTop Nat) ∧ ((m+1 : Nat) : WithTop Nat) < ⊤ := ⟨by exact_mod_cast Nat.succ_pos m,WithTop.coe_lt_top _⟩
  cases h with
  | grant did zero even home name ev => exact .inl ⟨rfl,_,_,_,_,_,did,zero,even,home,name,ev⟩
  | free did zero home name ev => exact .inr (.inl ⟨rfl,_,_,_,_,_,did,zero,home,name,ev⟩)
  | load low home did few issue ev col =>
    exact .inr (.inr ⟨(mid _).1,(mid _).2,by unfold strip at col; split at col <;> omega,
      .inl ⟨_,_,_,_,_,_,_,low,home,did,issue,ev,rfl,by simp [Op.operand?],by simp [Op.writes],by simp [Op.writes]⟩⟩)
  | sum at_ work two home col op =>
    have := (by decide : ∀ q ∈ sums, 467 < q ∧ q < 611) _ (List.mem_of_getElem? at_)
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
    refine .inr (.inr ⟨(mid _).1,(mid _).2,by omega,.inr ⟨_,_,_,_,_,_,_,work,this.1,this.2,rfl,rfl,by omega,?_⟩⟩)
    rcases op with ⟨_,op⟩ | ⟨_,_,op⟩
    · exact ⟨by rw [op]; rfl,by rw [op]; simp [Op.operand?],by rw [op]; simp [Op.reads],fun _ => by rw [Exec.wv,Exec.acc?,ev]; dsimp only; rw [op]; exact fun e => by cases e⟩
    · exact ⟨by rw [op]; rfl,by rw [op]; simp [Op.operand?],by rw [op]; simp [Op.writes],by rw [op]; simp [Op.writes]⟩
  | use at_ work home col op =>
    have := (by decide : ∀ q ∈ sums, 467 < q ∧ q < 611) _ (List.mem_of_getElem? at_)
    have := (sums_line at_).2.2.2
    obtain ⟨_,op⟩ := op
    exact .inr (.inr ⟨(mid _).1,(mid _).2,by omega,.inr ⟨_,_,_,_,_,_,_,work,by omega,by omega,rfl,rfl,home,
      by rw [op]; rfl,by rw [op]; simp [Op.operand?],by rw [op]; simp [Op.writes],by rw [op]; simp [Op.writes]⟩⟩)
  | fill at_ work home unit col whole op =>
    obtain ⟨_,late,early,few⟩ := fills_line at_
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
    obtain ⟨z,op,rz⟩ := op
    refine .inr (.inr ⟨(mid _).1,(mid _).2,by omega,.inr ⟨_,_,_,_,_,_,_,work,late,by omega,rfl,rfl,home,
      by rw [op]; rfl,by rw [op]; simp [Op.operand?],by rw [op]; simp [Op.reads],fun _ left => ?_⟩⟩)
    rw [Exec.wv,Exec.acc?,ev] at left; dsimp only at left; rw [op] at left; dsimp only at left
    rcases v.admitted.wf.rv_wf z rz with ⟨obj,_⟩ | ⟨⟨_,e,_⟩,_⟩
    · rw [left] at obj; cases obj
    · rw [left] at e; cases e

/-- The grant and the free of a cell. -/
theorem Of.granted (h : Of T u a b 0 g) : ∃ t m r fp y, Did T t ⟨0,0,0,0,643⟩ m r ∧ t.2.val = 0 ∧ rank t = 0 ∧ u / 2 = pair t ∧ v.name g = .own t m 4 0 ∧
    G.ev g = .own t (t,m) 4 (.acc ⟨fp,.rmw .weak (.alloc 0 16) none y⟩) := by
  rcases h.use.split with ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · cases h
  · exact (lt_irrefl _ h).elim
theorem Of.freed (h : Of T u a b ⊤ f) : ∃ t m r fp y, Did T t (farewell t 881) m r ∧ t.2.val = 0 ∧ t.1.val = u ∧ v.name f = .own t m 2 1 ∧
    G.ev f = .own t (t,m) 2 (.acc ⟨fp,.rmw .weak (.dealloc 0 16) none y⟩) := by
  rcases h.use.split with ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩
  · cases h
  · exact h
  · exact (lt_irrefl _ h).elim

/-- **The grant comes to every fence behind barrier 2 of its pair.** -/
theorem grant_reaches (W : Whole T) (did : Did T t ⟨0,0,0,0,643⟩ m r) (zero : t.2.val = 0) (even : rank t = 0) {fp : List Loc} {y : Val}
    (hg : G.ev g = .own t (t,m) 4 (.acc ⟨fp,.rmw .weak (.alloc 0 16) none y⟩)) (sits : kind s ≠ 5) (same : pair s = pair t)
    (d : Did T s p n r') (part : p.part = 1) (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) : G.BaseCause g f := by
  have once : 0 < uses false s := Nat.one_pos
  have ahead : visit false s 0 < p := by
    rw [Spot.lt_def]; exact .inl (by rw [part]; simp [visit])
  obtain ⟨n',r₁,less,b⟩ := d.before ((visit_iff (visit_line false s 0)).mpr ⟨false,sits,0,once,rfl⟩) ahead
  let z : Thread ℓ := (s.1,⟨0,by rw [T.host.threads]; decide⟩)
  have kz : kind z = 0 := lane_zero rfl
  obtain ⟨m',r₂,a,w,_,_,d',ha,hw,_,tw,path⟩ := b.passed W sits once (t := z) rfl (show kind z ≠ 5 by omega)
  have late : (⟨0,0,0,0,643⟩ : Spot) < visit false z 0 := by
    rw [show visit false z 0 = ⟨0,0,0,0,644⟩ by simp [visit,kz]]; earlier
  exact (granted W did zero even hg d' rfl same late ha).reach.path (path.trans
    (Exec.CausalPo.base (.of (v.index.part.events.order hw hf (.inl less)) (.inr (.inr (.inl (by rw [Exec.tcAfterFence,hf])))) (Exec.not_allocator tw))))

/-- A load starts from its turn's after-fence. -/
theorem load_starts (W : Whole T) (low : kind t < 4) (did : Did T t ⟨1,i,1,k,734⟩ m r) (hg : G.ev g = .own t (t,m) 0 (.issue .tcLd)) (ev : G.ev x = .unit g X)
    (data : G.obj x = false) : ∃ m r f, Did T t ⟨1,i,0,0,725⟩ m r ∧ G.ev f = .own t (t,m) 0 (.fence .tcAfter) ∧ G.BasePath f x := by
  obtain ⟨m',r',less,d⟩ := did.before (made_epilogue (win := wins t) low did.inside).2.1 (by earlier)
  obtain ⟨f,_,hf⟩ := d.fence W fun _ => rfl
  exact ⟨m',r',f,d,hf,(Exec.CausalPo.base (.of (v.index.part.events.order hf hg (.inl less)) (.inl (by rw [Exec.tcgen05,Exec.tcgen05,hf,hg]; rfl)) (Exec.allocator_fence hf))).trans
    (Exec.IssueEdge.base ⟨data,by rw [Exec.issueOf,ev]⟩)⟩

/-- Two accesses of an accumulator's turn, one a write, are pipelined. -/
theorem sum_pipe {i j j' : Nat} (hx : X.op.operand? = none ∨ X.op.operand? = some .acc) (hy : Y.op.operand? = none ∨ Y.op.operand? = some .acc)
    (one : X.op.operand? = none ∨ Y.op.operand? = none) : Exec.pipes (sumOp i j,X.op.operand?) (sumOp i j',Y.op.operand?) = true := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx,hy] at one ⊢ <;> first | (simp [Exec.pipes]; done) | simp at one

/-- **The grant comes to every use of its cells.** -/
theorem from_grant (W : Whole T) {n : WithTop Nat} (ag : Of T u a b 0 g) (pos : 0 < n) (ay : Of T u a b n y) : G.BaseCause g y := by
  obtain ⟨_,_,_,_,_,did,zero,even,home,_,ev⟩ := ag.granted
  rcases ay.use.split with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,did',zero',home',_,ev'⟩ | ⟨_,_,_,⟨_,_,_,_,_,_,_,low,home',did',issue,ev',M⟩ | ⟨_,_,_,_,_,_,_,w,late,_,tc,_,home',M⟩⟩
  · exact absurd pos (lt_irrefl _)
  · exact (granted W did zero even ev did' zero' (by unfold pair at home ⊢; omega) (by earlier) ev').reach
  · obtain ⟨_,_,f,d,hf,st⟩ := load_starts W low did' issue ev' (unit_data ev' M.data)
    exact (grant_reaches W did zero even ev (by omega) (by unfold pair at home ⊢; omega) d rfl hf).path st
  · obtain ⟨_,_,f,d,hf,st⟩ := w.starts W late tc M.data
    exact (grant_reaches W did zero even ev (by rw [w.lead.warp]; decide) (by omega) d rfl hf).path st

/-- **Every use of a cell comes to its free.** -/
theorem to_free (W : Whole T) {n : WithTop Nat} (ax : Of T u a b n x) (lt : n < ⊤) (af : Of T u a b ⊤ f) : G.BaseCause x f := by
  obtain ⟨_,_,_,_,_,did,zero,home,_,ev⟩ := af.freed
  have sync : G.allocator f = true := by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev]
  rcases ax.use.split with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,_,_,⟨_,_,_,_,_,_,_,low,home',did',issue,ev',M⟩ | ⟨_,_,_,_,_,_,_,w,_,early,_,com,home',M⟩⟩
  · exact from_grant W ax (by simp) af
  · exact absurd lt (lt_irrefl _)
  · exact loaded_free W low did' rfl issue ev' (unit_data ev' M.data) (lane_zero zero) (home'.trans home.symm) did ev sync
  · obtain ⟨_,_,_,d,_,hg,ev',_⟩ := w.issued
    exact filled_free W w.lead d (by earlier) d.inside hg com ev' (unit_data ev' M.data) ⟨_,ax.here,spaced v⟩ (lane_zero zero) (by rw [← home',← home]; rfl) did ev sync

/-- **Uses of different turns, one a write, are ordered as their turns.** -/
theorem order (W : Whole T) {n m : WithTop Nat} (lt : n < m) (ax : Of T u a b n x) (ay : Of T u a b m y) (wr : G.Writes x ∨ G.Writes y) :
    G.BaseCause x y := by
  rcases eq_or_ne n 0 with rfl | past
  · exact from_grant W ax lt ay
  rcases eq_or_ne m ⊤ with rfl | open'
  · exact to_free W ax lt ay
  obtain ⟨inX,low,ax⟩ := ax
  obtain ⟨inY,_,ay⟩ := ay
  have cell : ∃ l, G.In x l ∧ G.space l = .tmem := ⟨_,inX,spaced v⟩
  cases ay with
  | grant => exact absurd lt (by simp)
  | @sum t i k j n q _ Y at_ work two home col op =>
    obtain ⟨_,above,_,_⟩ := sums_line at_
    obtain ⟨m,r,f,d,hf,st⟩ := work.starts W (by omega) rfl (sum_op op).1
    cases ax with
    | grant => exact absurd rfl past
    | @sum t' i' k' j' n' q' _ X at' work' two' home' col' op' =>
      have := lift_lt.mp lt
      obtain rfl := lead_one T work.lead work'.lead (by omega)
      obtain ⟨m',r',g,did,_,hg,ev,_⟩ := work'.issued
      have := (sums_line at').2.2.1
      exact ((passed_on W work'.lead did (i := i') (by earlier) hg rfl ev (unit_data ev (sum_op op').1) cell d hf (by omega))).path st
    | @load t' i' k' m' r' _ g z low' home' did few issue ev col' =>
      have := lift_lt.mp lt
      have data : G.obj x = false := unit_data ev rfl
      have same : pair t' = pair t := by unfold pair at home ⊢; omega
      by_cases early : k' ≤ 1
      · exact ((loaded_on W low' did (i := i') (by earlier) issue ev data cell work.lead.warp work.lead.first same d hf (by omega))).path st
      · refine ((loaded_on W low' did (i := i'+1) (by earlier) issue ev data cell work.lead.warp work.lead.first same d hf ?_)).path st
        unfold strip at col'
        split at col' <;> omega
    | fill _ _ _ _ col' | use _ _ _ col' => omega
    | free => exact absurd lt (by simp)
  | @load t i k m r _ g z low' home did few issue ev col =>
    obtain ⟨m₁,r₁,f,d,hf,st⟩ := load_starts W low' did issue ev (unit_data ev rfl)
    cases ax with
    | grant => exact absurd rfl past
    | @sum t' i' k' j' n' q' _ X at' work' two' home' col' op' =>
      have := lift_lt.mp lt
      obtain ⟨m',r',g',did',_,hg,ev',_⟩ := work'.issued
      have := (sums_line at').2.2.1
      have same : pair t' = pair t := by unfold pair at home' ⊢; omega
      have fill {m r f} (d : Did T t ⟨1,i',0,0,725⟩ m r) (hf : G.ev f = .own t (t,m) 0 (.fence .tcAfter)) :=
        filled W work'.lead did' (by earlier) hg rfl ev' (unit_data ev' (sum_op op').1) cell d hf low' same
      rcases (show i' ≤ i by omega).eq_or_lt with rfl | less
      · exact ((fill d hf)).path st
      · obtain ⟨m₂,r₂,before,d₂⟩ := d.before (made_epilogue (win := wins t) low' (less.trans d.inside)).2.1 (by earlier)
        obtain ⟨f',_,hf'⟩ := d₂.fence W fun _ => rfl
        exact (((fill d₂ hf')).path (tc_path v hf' hf before (.inl rfl) (.inl rfl))).path st
    | load _ _ _ _ _ ev' => rcases wr with wr | wr <;> rw [unit_writes (by assumption)] at wr <;> cases wr
    | fill _ _ _ _ col' | use _ _ _ col' => unfold strip at col; split at col <;> omega
    | free => exact absurd lt (by simp)
  | @fill t i k q n z _ Y at_ work home unit col _ op =>
    obtain ⟨_,above,_,_⟩ := fills_line at_
    obtain ⟨w,op,_⟩ := op
    cases ax with
    | grant => exact absurd rfl past
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | @fill t' i' k' q' n' z' _ X at' work' home' unit' col' whole op' =>
      have := lift_lt.mp lt
      obtain rfl := lead_one T work.lead work'.lead (by omega)
      obtain rfl : q' = q := by omega
      obtain ⟨w',op',_⟩ := op'
      exact Exec.BasePath.reach (fill_fill W low work' at' ⟨w',op'⟩ home' whole work rfl ⟨w,op⟩ (step_order work.step (by omega)))
    | @use t' i' k' j' n' q' _ X at' work' home' col' op' =>
      have := lift_lt.mp lt
      obtain rfl := lead_one T work.lead work'.lead (by omega)
      obtain ⟨w',op'⟩ := op'
      refine Exec.BasePath.reach (work'.pipe work ?_ (by rw [op,op']; rfl))
      rcases step_order work.step (show i' * steps ℓ + k' < i * steps ℓ + k by omega) with l | ⟨rfl,l⟩ <;> earlier
    | free => exact absurd lt (by simp)
  | @use t i k j n q _ Y at_ work home col op =>
    obtain ⟨_,above,_,few⟩ := sums_line at_
    obtain ⟨w,op⟩ := op
    cases ax with
    | grant => exact absurd rfl past
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | @fill t' i' k' q' n' z' _ X at' work' home' unit' col' _ op' =>
      have := lift_lt.mp lt
      obtain rfl := lead_one T work.lead work'.lead (by omega)
      obtain ⟨_,_,below,_⟩ := fills_line at'
      obtain ⟨w',op',_⟩ := op'
      obtain rfl : j = reader q' := by unfold reader; split <;> omega
      refine Exec.BasePath.reach (fill_use work' work ?_ (by rw [op']; rfl) (by rw [op]; rfl) ⟨_,inX,inY⟩)
      rcases Nat.lt_or_ge (i' * steps ℓ + k') (i * steps ℓ + k) with l | l
      · rcases step_order work.step l with l | ⟨rfl,l⟩ <;> earlier
      · obtain ⟨rfl,rfl⟩ := step_same work'.step work.step (show i' * steps ℓ + k' = i * steps ℓ + k by omega); earlier
    | @use _ _ _ _ _ _ _ X _ work' _ _ op' =>
      obtain ⟨w',op'⟩ := op'
      rcases wr with wr | wr
      · rw [work'.writes,op'] at wr; cases wr
      · rw [work.writes,op] at wr; cases wr
    | free => exact absurd lt (by simp)
  | free => exact absurd rfl open'

/-- **A write and another access of one turn** are of one unit, or pipelined. -/
theorem peer {n : WithTop Nat} (ax : Of T u a b n x) (ay : Of T u a b n y) (ne : x ≠ y) (wr : G.Writes x) :
    G.SameUnit x y ∨ G.BaseCause x y ∨ G.BaseCause y x := by
  obtain ⟨_,_,ax⟩ := ax
  obtain ⟨_,_,ay⟩ := ay
  generalize hn : n = n' at ay
  cases ax with
  | @grant t m r _ _ _ did zero even home name =>
    cases ay with
    | grant did' zero' even' home' name' =>
      obtain rfl := (id (Prod.ext (Fin.ext (by rw [← own_eq,← own_eq,even,even',← home,← home'])) (Fin.ext (zero.trans zero'.symm))) : t = _)
      obtain ⟨rfl,_⟩ := did.same did'
      exact (ne (v.index.inj (name.trans name'.symm))).elim
    | free => cases hn
    | _ => have := lift_inj.mp (Nat.cast_zero.trans hn); omega
  | @sum t i k j n q _ X at_ work two home col op =>
    cases ay with
    | grant => exact absurd hn (by simp)
    | free => cases hn
    | load _ _ _ _ _ _ _ | use _ _ _ _ _ => have := lift_inj.mp hn; omega
    | fill _ _ _ _ col' => omega
    | @sum t' i' k' j' n' q' _ Y at' work' two' home' col' op' =>
      have := lift_inj.mp hn
      obtain rfl : i' = i := by omega
      obtain rfl := lead_one T work.lead work'.lead (by omega)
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
      · exact .inr (.inl (Exec.BasePath.reach (work.pipe work' l (sum_pipe ox' oy' (.inl free)))))
      · injection l with _ _ _ hk hl
        subst hk hl
        exact .inl (work.same work')
      · exact .inr (.inr (Exec.BasePath.reach (work'.pipe work l (sum_pipe oy' ox' (.inr free)))))
  | load _ _ _ _ _ ev => rw [unit_writes ev] at wr; cases wr
  | @fill t i k q n z _ X at_ work home unit col _ op =>
    cases ay with
    | grant => exact absurd hn (by simp)
    | free => cases hn
    | load _ _ _ _ _ _ _ | use _ _ _ _ _ => have := lift_inj.mp hn; omega
    | sum _ _ _ _ col' => omega
    | @fill t' i' k' q' n' z' _ Y at' work' home' unit' col' _ op' =>
      have := lift_inj.mp hn
      obtain ⟨rfl,rfl⟩ := step_same (i := i) (i' := i') work.step work'.step (by omega)
      obtain rfl := lead_one T work.lead work'.lead (by omega)
      obtain rfl : q' = q := by omega
      cases at_.symm.trans at'
      subst unit unit'
      exact .inl (work.same work')
  | use _ work _ _ op => obtain ⟨_,op⟩ := op; rw [work.writes,op] at wr; cases wr
  | @free t m r _ _ _ did zero home name =>
    cases ay with
    | free did' zero' home' name' =>
      obtain rfl := (id (Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (zero.trans zero'.symm))) : t = _)
      obtain ⟨rfl,_⟩ := did.same did'
      exact (ne (v.index.inj (name.trans name'.symm))).elim
    | grant => cases hn
    | _ => cases hn

/-- Only the grant and the free leave a cell without data. -/
theorem hollow {n : WithTop Nat} (h : Of T u a b n e) (wr : G.Writes e) (left : G.wv e = .leftover) : n = 0 ∨ n = ⊤ := by
  rcases h.use.split with ⟨z,_⟩ | ⟨z,_⟩ | ⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,ev,M⟩ | ⟨_,_,_,_,_,_,_,w,_,_,_,_,_,M⟩⟩
  · exact .inl z
  · exact .inr z
  · exact (M.full ((unit_writes ev).mp wr) left).elim
  · exact (M.full (w.writes.mp wr) left).elim

theorem Of.full {m : Nat} (h : Of T u a b ((m+1 : Nat) : WithTop Nat) e) (wr : G.Writes e) : G.wv e ≠ .leftover := fun left => by
  rcases hollow h wr left with z | z
  · exact Nat.succ_ne_zero m (lift_inj.mp (z.trans Nat.cast_zero.symm))
  · cases z

/-- **A turn that reads has first filled the cell**: the turn's first multiply does, and the step's copy. -/
theorem fill (W : Whole T) {n : WithTop Nat} (ae : Of T u a b n e) (rd : G.Reads e) (data : G.obj e = false) : 0 < n ∧ n ≠ ⊤ ∧
    ∃ m w, 0 < m ∧ Of T u a b m w ∧ G.Writes w ∧ G.wv w ≠ .leftover ∧ w ≠ e ∧ G.BaseCause w e := by
  have use := ae
  obtain ⟨inE,low,ae⟩ := ae
  /- The write that opens a turn of the accumulator. -/
  have opened {t : Thread ℓ} {i m : Nat} {r : StepOut Loc} (hu : u / 2 = pair t) (col : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256)
      (d : Did T t ⟨1,i,1,0,568⟩ m r) : ∃ w X, Work T t i 0 568 (u % 2) (sumOp i 0) w X ∧ X.op.operand? = none ∧ X.op.obj = false ∧ G.Writes w ∧ G.wv w ≠ .leftover ∧
        Of T u a b ((2*i+1 : Nat) : WithTop Nat) w := by
    obtain ⟨⟨w,X,work,⟨z,op⟩,c⟩,_⟩ := d.summed W (j := 0) rfl (q := u % 2) (Nat.mod_lt _ (by decide))
    have of : Of T u a b ((2*i+1 : Nat) : WithTop Nat) w := ⟨(c _).mpr ⟨a,b,by congr 1; omega,low,col⟩,low,
      .sum rfl work (Nat.mod_lt _ (by decide)) (by omega) col (.inl ⟨z,op⟩)⟩
    have wr : G.Writes w := by rw [work.writes,op]; rfl
    exact ⟨w,X,work,by rw [op]; rfl,by rw [op]; rfl,wr,of.full wr,of⟩
  cases ae with
  | grant _ _ _ _ _ ev => rw [Exec.obj,Exec.acc?,ev] at data; cases data
  | free _ _ _ _ ev => rw [Exec.obj,Exec.acc?,ev] at data; cases data
  | @sum t i k j n q _ X at_ work two home col op =>
    refine ⟨by exact_mod_cast Nat.succ_pos _,WithTop.coe_ne_top,((2*i+1 : Nat) : WithTop Nat),?_⟩
    have not_first : ¬(j = 0 ∧ k = 0) := by
      rcases op with ⟨w,op⟩ | ⟨no,_⟩
      · obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
        rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
      · exact no
    obtain ⟨m,r,_,did,_⟩ := work.issued
    have steps_pos : 0 < steps ℓ := by have := work.step; omega
    have before : (⟨1,i,1,0,568⟩ : Spot) < ⟨1,i,1,k,n⟩ := by
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · have := sums_rise (j := 0) (n := 568) rfl at_; earlier
      · earlier
    obtain ⟨m',r',_,d⟩ := did.before (((made_mma work.lead.warp work.lead.first did.inside).2 0 steps_pos).2 work.lead.won 568 (by decide)) before
    obtain ⟨w,Y,first,oy,plain,wr,full,of⟩ := opened (by omega) col d
    have pipe := Exec.BasePath.reach (first.pipe work before (sum_pipe (.inl oy) ((sum_op op).2.imp And.left And.left) (.inl oy)))
    refine ⟨w,by exact_mod_cast Nat.succ_pos _,of,wr,full,?_,pipe⟩
    rintro rfl
    rcases op with ⟨z,op⟩ | ⟨_,z,op⟩
    · obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
      rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
    · rw [work.writes,op] at wr; cases wr
  | @load t i k m r _ g z low' home did few issue ev col =>
    refine ⟨by exact_mod_cast Nat.succ_pos _,WithTop.coe_ne_top,((2*i+1 : Nat) : WithTop Nat),?_⟩
    obtain ⟨m₁,r₁,f,d,hf,st⟩ := load_starts W low' did issue ev (unit_data ev rfl)
    obtain ⟨t',m₂,r₂,_,_,lead,same,com,_⟩ := received W d hf low'
    have steps_pos := Fp4.steps_pos T.host
    obtain ⟨m₃,r₃,_,d₃⟩ := com.before (((made_mma lead.warp lead.first (same ▸ did.inside)).2 0 steps_pos).2 lead.won 568 (by decide)) (by earlier)
    have col' : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256 := by unfold strip at col; split at col <;> omega
    obtain ⟨w,Y,first,oy,plain,wr,full,of⟩ := opened (by rw [same]; unfold pair; omega) col' d₃
    obtain ⟨m₄,r₄,g',d₄,_,hg,ev',_⟩ := first.issued
    refine ⟨w,by exact_mod_cast Nat.succ_pos _,of,wr,full,?_,((filled W lead d₄ (by earlier) hg rfl ev' (unit_data ev' plain) ⟨_,of.here,spaced v⟩ d hf low' same)).path st⟩
    · rintro rfl; rw [unit_writes ev] at wr; cases wr
  | @fill _ _ _ _ _ _ _ X _ work _ _ _ _ op =>
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
    obtain ⟨_,op,_⟩ := op
    rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
  | @use t i k j n q _ X at_ work home col op =>
    obtain ⟨m,r,_,did,_⟩ := work.issued
    obtain ⟨_,above,_,few⟩ := sums_line at_
    obtain ⟨w₀,op⟩ := op
    have small : (b - 464) / 4 < 12 := by omega
    obtain ⟨l,hl⟩ : ∃ l, fills[(b - 464) / 4]? = some l := ⟨_,List.getElem?_eq_getElem (l := fills) small⟩
    obtain ⟨on,_,below,_⟩ := fills_line hl
    have before : (⟨1,i,1,k,l⟩ : Spot) < ⟨1,i,1,k,n⟩ := by earlier
    obtain ⟨m',r',_,d⟩ := did.before (((made_mma work.lead.warp work.lead.first did.inside).2 k work.step).2 work.lead.won l on) before
    obtain ⟨w,Y,copy,⟨z,oy,rz⟩,c⟩ := d.copied W hl (q := 4 * (u % 2) + a / 32) (by omega)
    rw [show 2 * pair t + (4 * (u % 2) + a / 32) / 4 = u by omega,show (4 * (u % 2) + a / 32) % 4 = a / 32 by omega] at c
    have inW : G.In w (.cell u a b) := (c _).mpr ⟨a,b,rfl,low,rfl,by omega,by omega⟩
    obtain rfl : j = reader ((b - 464) / 4) := by unfold reader; split <;> omega
    have of : Of T u a b ((2*(i * steps ℓ + k)+1 : Nat) : WithTop Nat) w := ⟨inW,low,.fill hl copy home rfl (by omega) c ⟨z,oy,rz⟩⟩
    have wr : G.Writes w := by rw [copy.writes,oy]; rfl
    refine ⟨by exact_mod_cast Nat.succ_pos _,WithTop.coe_ne_top,_,w,by exact_mod_cast Nat.succ_pos _,of,wr,
      of.full wr,?_,
      Exec.BasePath.reach (fill_use copy work before (by rw [oy]; rfl) (by rw [op]; rfl) ⟨_,inW,inE⟩)⟩
    rintro rfl
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := copy.issued
    obtain ⟨_,_,_,_,_,_,ev',_⟩ := work.issued
    rw [ev] at ev'; cases ev'; rw [oy] at op; cases op

/-- A use is an ordinary access of its cell. -/
theorem inside {n : WithTop Nat} (h : Of T u a b n e) : G.In e (.cell u a b) ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧ ∀ a ok, G.operand? e ≠ some (.map a ok) := by
  have unit {g : E} {X : Access Loc E .unit} (ev : G.ev e = .unit g X) (M : Moves G e X) : ¬G.IsInit e ∧ ¬G.IsNc e ∧ ∀ a ok, G.operand? e ≠ some (.map a ok) :=
    ⟨fun ⟨_,_,h⟩ => (by rw [ev] at h; cases h),fun ⟨_,_,_,_,_,h⟩ => (by rw [ev] at h; cases h),by rw [unit_operand ev]; exact M.map⟩
  refine ⟨h.here,?_⟩
  rcases h.use.split with ⟨_,_,_,_,_,_,_,_,_,_,_,ev⟩ | ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ | ⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,ev,M⟩ | ⟨_,_,_,_,_,_,_,w,_,_,_,_,_,M⟩⟩
  iterate 2 exact ⟨by simp [Exec.IsInit,ev],by simp [Exec.IsNc,ev],by simp [Exec.operand?,Exec.acc?,ev,Op.mapR,Op.operand?]⟩
  · exact unit ev M
  · obtain ⟨_,_,_,_,_,_,ev,_⟩ := w.issued; exact unit ev M

/-- **The turns of a cell.** -/
theorem turns_of (W : Whole T) : G.Turns (.cell u a b) (Of T u a b) where
  cell := spaced v
  inside := inside
  cover at_ mem init := by obtain ⟨low,n,use⟩ := cover W at_ mem init; exact ⟨n,at_,low,use⟩
  order lt ax ay wr := order W lt ax ay wr
  peer ax ay ne wr := (peer ax ay ne wr).imp_right .inr
  fill use rd data := fill W use rd data
  hollow := hollow

/-- **Tensor Memory is settled**: in a full execution no cell, no allocator's word and no pair's hand-over byte has a race, and
none of their data reads returns leftover contents. -/
theorem settled_tensor (W : Whole T) : ∀ l, Tensor.held l → Settled G l
  | .cell _ _ _, _ => ⟨(turns_of W).race,(turns_of W).fed v.admitted⟩
  | .alloc _, _ => settled_alloc W
  | .hand _, _ => settled_hand W

end Lachesis.Fp4.Cells
