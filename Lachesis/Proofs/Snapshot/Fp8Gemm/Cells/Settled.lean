import Proofs.Snapshot.Fp8Gemm.Cells.Order
import Proofs.Snapshot.Fp8Gemm.Claim

/-! # Tensor Memory is settled

No access of a cell races with another, and no load or accumulating multiply reads what the allocation left there. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant Named

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem freeing : under anywhere 1072 1080 = true := by by_reduction

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {u : Fin ℓ.nctas} {row col : Nat} {t : Thread ℓ} {i j k p : Nat} {x y e f g : E}
  {n m : WithTop Nat}

include F

/-- An operation starts from the after-fence that its lane passed before it in the visit. -/
theorem start_of {q r : Nat} {o : AsyncOp} {z : Access Loc E .unit} (back : ∃ j < k, Event v t r i j)
    (line : program.body[r]? = some (none,.fence .tcAfter)) (issue : Issue v t k q o g) (tc : o.tcgen05 = true) (ev : G.ev e = .unit g z)
    (data : G.obj e = false) : ∃ f, Fenced v t r i f ∧ G.BasePath f e := by
  obtain ⟨j,lt,back⟩ := back
  obtain ⟨f,pos,hf⟩ := back.fence F.total line
  refine ⟨f,⟨j,back,pos,hf⟩,(Exec.CausalPo.base (.of (v.index.part.events.order hf issue.2 (.inl lt)) (.inl ?_) (Exec.allocator_fence hf))).trans
    (Exec.IssueEdge.base ⟨data,by rw [Exec.issueOf,ev]⟩)⟩
  rw [(after_tcgen05 hf).1,Exec.tcgen05,issue.2]
  exact tc.symm

/-- A multiply starts from the fence of its visit. -/
theorem start_mul {q : Nat} {o : AsyncOp} {z : Access Loc E .unit} (warp : t.2.val/32 = 0) (at_ : Event v t p i k)
    (site : p ∈ Defined.Mma.factors.map (·.1)) (issue : Issue v t k q o g) (tc : o.tcgen05 = true) (ev : G.ev e = .unit g z) (data : G.obj e = false) :
    ∃ f, Fenced v t 901 i f ∧ G.BasePath f e := by
  have ok : (901,p) ∈ [(901,1013),(887,1013),(901,928),(901,947),(901,966),(901,985)] ∧ 901 < p := by
    simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl|rfl|rfl|rfl <;> decide
  have path : under looping 901 p = true := List.all_eq_true.mp paths' (901,p) ok.1
  exact start_of F (at_.back (p := 901) F.real (loops (F.present t)) (multiplier warp) path ok.2 le_rfl (by decide))
    mul_fence issue tc ev data

/-- A load starts from the fence of its visit. -/
theorem start_load {q : Nat} {o : AsyncOp} {z : Access Loc E .unit} (four : 4 ≤ t.2.val/32) (at_ : Event v t p i k)
    (site : p ∈ Defined.Output.strips.map (·.1)) (issue : Issue v t k q o g) (tc : o.tcgen05 = true) (ev : G.ev e = .unit g z) (data : G.obj e = false) :
    ∃ f, Fenced v t 1402 i f ∧ G.BasePath f e := by
  have ok : (1402,p) ∈ [(1401,1402),(1402,1737),(1736,1740),(1737,1740),(1402,1403),(1402,1513),(1402,1624),(1402,1735),(1402,1852)] ∧ 1402 < p := by
    simp only [Defined.Output.strips,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl|rfl|rfl|rfl <;> decide
  have path : under anywhere 1402 p = true := List.all_eq_true.mp paths (1402,p) ok.1
  exact start_of F (at_.back (p := 1402) F.real (follows t) (epilogue h four) path ok.2 le_rfl (by decide))
    load_fence issue tc ev data

omit F in
theorem mul_facts {z : Access Loc E .unit} (at_ : G.ev e = .unit g z)
    (kind : (∃ w : Nat, z.op = .write .weak w) ∨ ∃ x, z.op = .read .weak (.feed .acc) x) : G.obj e = false := by
  rw [Exec.obj,Exec.acc?,at_]
  rcases kind with ⟨_,k⟩|⟨_,k⟩ <;> simp [k] <;> rfl

omit F in
theorem small_mul (site : p ∈ Defined.Mma.factors.map (·.1)) : p < 1013 := by
  simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
  omega

omit F in
theorem small_load (site : p ∈ Defined.Output.strips.map (·.1)) : p < 1736 := by
  simp only [Defined.Output.strips,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
  omega

/-- The free follows the fence before it. -/
theorem start_free {z : Val} (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1080)
    (ev : G.ev e = .own t (t,k) 2 (.acc ⟨cells u,.rmw .weak (.dealloc 0 16) none z⟩)) : ∃ f, Last v t f ∧ G.BasePath f e := by
  obtain ⟨j,lt,at_⟩ := earlier F (follows (v := v) t) freeing (by decide) live pc
  obtain ⟨f,pos,hf⟩ := fenced F (lt.trans live) at_ end_after
  exact ⟨f,⟨j,lt.trans live,at_,pos,hf⟩,Exec.CausalPo.base (.of (v.index.part.events.order hf ev (.inl lt))
    (.inr (.inr (.inr (by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev])))) (Exec.allocator_fence hf))⟩

omit F in
theorem spaced (v : View h runs G) {u row col : Nat} : G.space (.cell u row col) = .tmem := by
  rw [v.index.part.events.space]; rfl

/-- A multiply has come to the fence of every later turn. -/
theorem mul_later {z : Access Loc E .unit} {q : Nat} (lead : Leads ℓ u t) (yes : won win t = true) (at_ : Event v t p i k)
    (small : p < 1013) (issue : Issue v t k q (.mma (128*(i%4)) (256,128)) g) (ev : G.ev e = .unit g z) (data : G.obj e = false) (held : ∃ l, G.In e l ∧ G.space l = .tmem) :
    (∀ {x j f}, x.1 = u → 4 ≤ x.2.val/32 → i ≤ j → j % 4 = i % 4 → Fenced v x 1402 j f → G.BaseCause e f) ∧
    (∀ {x j f}, Leads ℓ u x → i < j → j % 4 = i % 4 → Fenced v x 901 j f → G.BaseCause e f) ∧
    (∀ {x f}, x.1 = u → x.2.val = 0 → Last v x f → G.BaseCause e f) := by
  have own {x j f} (cta : x.1 = u) (four : 4 ≤ x.2.val/32) (at' : Fenced v x 1402 j f) (eq : j = i) : G.BaseCause e f := by
    subst eq
    exact comes_mul F lead yes at_ small issue ev data held four cta at'
  refine ⟨fun cta four le _ at' => ?_,fun {x j f} lead' lt turn at' => ?_,fun {x f} cta zero at' => ?_⟩
  · obtain ⟨f',back,path⟩ := since F four at' le
    rcases path with _|path
    · exact own cta four back rfl
    exact (own cta four back rfl).path path
  · obtain ⟨⟨f',back,hop⟩,_⟩ := credited F lead'.self at' lt turn.symm (x := drainer h u) (Paired.symm h lead'.pair) drainer_four
    exact (own (x := drainer h u) rfl drainer_four back rfl).passed held hop
  obtain ⟨t',f',lead',last,fin⟩ := finish F zero at'
  subst cta
  have bound := bounded F lead'.warp last at_ (multiplier lead.warp) ((together h lead.pair).trans (together h lead'.pair).symm)
  obtain ⟨⟨f'',back,hop⟩,_⟩ := settled_up F lead'.self last bound (x := drainer h x.1) (Paired.symm h lead'.pair) drainer_four
  have got := (own (x := drainer h x.1) rfl drainer_four back rfl).passed held hop
  rcases fin with rfl|fin
  · exact got
  exact got.passed held fin

/-- A load has come to the fence of every later visit's multiplies and to the last. -/
theorem load_later {z : Val} {l : Loc} (cta : t.1 = u) (four : 4 ≤ t.2.val/32) (at_ : Event v t p i k) (small : p < 1736)
    (issue : Issue v t k 0 .tcLd g) (ev : G.ev e = .unit g ⟨[l],.read .weak (.feed .tmem) z⟩)
    (held : ∃ l, G.In e l ∧ G.space l = .tmem) :
    (∀ {x j f}, Leads ℓ u x → i < j → j % 4 = i % 4 → Fenced v x 901 j f → G.BaseCause e f) ∧
    (∀ {x f}, x.1 = u → x.2.val = 0 → Last v x f → G.BaseCause e f) := by
  subst cta
  refine ⟨fun {x j f} lead' lt turn at' => ?_,fun {x f} cta zero at' => ?_⟩
  · obtain ⟨_,e',n,wait,hw,hop⟩ := credited F lead'.self at' lt turn.symm (x := t) (Paired.symm h lead'.pair) four
    exact (load_done four at_ small issue ev wait hw).reach.passed held hop
  obtain ⟨t',f',lead',last,fin⟩ := finish F zero at'
  have pair : Paired ℓ t'.1 t.1 := by rw [← cta]; exact Paired.symm h lead'.pair
  have bound := bounded F lead'.warp last at_ (epilogue h four) (together h pair)
  obtain ⟨_,e',n,wait,hw,hop⟩ := settled_up F lead'.self last bound (x := t) pair four
  have got := (load_done four at_ small issue ev wait hw).reach.passed held hop
  rcases fin with rfl|fin
  · exact got
  exact got.passed held fin

/-- **Accesses of different turns, one a write, are ordered as their turns.** -/
theorem order (lt : n < m) (ax : Acc v win u row col n x) (ay : Acc v win u row col m y) (inX : G.In x (.cell u row col))
    (wr : G.Writes x ∨ G.Writes y) : G.BaseCause x y := by
  have held : ∃ l, G.In x l ∧ G.space l = .tmem := ⟨_,inX,spaced v⟩
  cases ay with
  | grant => exact absurd lt (by simp)
  | mul lead yes at_ site two here turn issue ev fp kind =>
    have kind' := kind.imp_right And.left
    obtain ⟨f,fence,st⟩ := start_mul F lead.warp at_ site issue rfl ev (mul_facts ev kind')
    cases ax with
    | grant pair even zero live pc _ hg =>
      refine (granted_mul F zero even live pc hg (leads_cta h lead.pair lead.lead pair even) lead.warp fence).path st
    | mul lead' yes' at' site' two' here' turn' issue' ev' fp' kind'' =>
      have := lift_lt.mp lt
      exact ((mul_later F lead' yes' at' (small_mul site') issue' ev' (mul_facts ev' (kind''.imp_right And.left)) held).2.1
        lead (by omega) (by omega) fence).path st
    | load cta four at' site' _ turn' issue' ev' =>
      have := lift_lt.mp lt
      exact ((load_later F cta four at' (small_load site') issue' ev' held).1 lead (by omega) (by omega) fence).path st
    | free => exact absurd lt (by simp)
  | load cta four at_ site _ turn issue ev =>
    obtain ⟨f,fence,st⟩ := start_load F four at_ site issue rfl ev (by rw [Exec.obj,Exec.acc?,ev]; rfl)
    cases ax with
    | grant pair even zero live pc _ hg =>
      exact (granted_load F zero even live pc hg (by rw [cta]; exact Paired.symm h pair) fence).path st
    | mul lead' yes' at' site' two' here' turn' issue' ev' fp' kind'' =>
      have := lift_lt.mp lt
      exact ((mul_later F lead' yes' at' (small_mul site') issue' ev' (mul_facts ev' (kind''.imp_right And.left)) held).1
        cta four (by omega) (by omega) fence).path st
    | load _ _ _ _ _ _ _ ev' =>
      rcases wr with w|w <;> simp [Exec.Writes,Exec.acc?,ev,ev',Op.writes] at w
    | free => exact absurd lt (by simp)
  | free cta zero live pc name ev =>
    obtain ⟨f,last,st⟩ := start_free F live pc ev
    cases ax with
    | grant pair even zero' live' pc' _ hg =>
      refine joined v (Full.whole F) (Full.opened F) zero' zero even ?_ pc' live' hg (by decide) ev live (by omega) (by omega)
      rw [cta]; exact Paired.symm h pair
    | mul lead' yes' at' site' two' here' turn' issue' ev' fp' kind'' =>
      exact ((mul_later F lead' yes' at' (small_mul site') issue' ev' (mul_facts ev' (kind''.imp_right And.left)) held).2.2 cta zero last).path st
    | load cta' four at' site' _ turn' issue' ev' =>
      exact ((load_later F cta' four at' (small_load site') issue' ev' held).2 cta zero last).path st
    | free => exact absurd lt (lt_irrefl _)

end Lachesis.Gemm.Cells
