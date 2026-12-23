import Proofs.Snapshot.Fp8Gemm.Cells.Settled

/-! # The first multiply of a visit fills the accumulator

The first multiply does not add, so nothing reads what the allocation left; every later read of the visit follows it. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant Named

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem chosen_paths : under chosen 928 1013 = true := by by_reduction
theorem ending : Interval.check ⟨0,1080,[]⟩ program.body := by by_reduction
/-- The grant, the permit's return and the free each lead on. -/
theorem onward : ∀ p ∈ [813,1026,1080], forwards program.body p (p+1) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨by by_reduction,by by_reduction,by by_reduction⟩
theorem adds : program.body[927]? = some (none,.alu (.setp .ne 32 false) 780 [.reg 750,.imm 0]) := by by_reduction
theorem adds_kept : (Region.span 928 928 [927] [780]).check anywhere program.body = true := by by_reduction
theorem zeroed : program.body[891]? = some (none,.alu .mov 750 [.imm 0]) := by by_reduction
theorem zeroed_kept : Interval.check ⟨892,894,[750]⟩ program.body := by by_reduction
theorem turnover : (Region.span 895 999 [894,1002] [750]).check anywhere program.body = true := by by_reduction
theorem still : program.body[894]? = some (none,.alu .mov 753 [.reg 699]) := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {u : Fin ℓ.nctas} {row col : Nat} {t : Thread ℓ} {i j k p : Nat} {x y e f g : E}
  {n m : WithTop Nat}
include F

/-- From any later line of a visit's multiplies, the elected lane has been at the first. -/
theorem first (yes : won win t = true) (warp : t.2.val/32 = 0) (at_ : Event v t p i k) (lo : 928 < p) (hi : p ≤ 1013) :
    ∃ j < k, Event v t 928 i j :=
  at_.back F.real (elects (F.present t) F.real F.elec yes) (multiplier warp) chosen_paths lo hi (by decide)

/-- A first multiply that adds is not its visit's first. -/
theorem again (yes : won win t = true) (warp : t.2.val/32 = 0) (at_ : Event v t 928 i k) (add : ((v.run t).st k).regs 780 ≠ some 0) :
    ∃ j < k, Event v t 928 i j := by
  have live := at_.live
  have begins := (v.header t (multiplier warp) at_.visit.bound (at_.visit.lo.trans live.le)).1
  obtain ⟨m,lt,em,_,all',same'⟩ := (follows (v := v) t).entered (by rw [v.start]; rfl) (F.real t) adds_kept live
    (by simp only [Region.span,at_.line]; decide)
  have pm : ((v.run t).st m).pc = 927 := by simpa [Region.span] using em
  have low : v.head t i ≤ m := by
    by_contra! early
    have := all' _ early at_.visit.lo
    rw [begins] at this
    revert this; decide
  obtain ⟨n,ln,en,_,all,same⟩ := (follows (v := v) t).entered (by rw [v.start]; rfl) (F.real t) turnover (lt.trans live)
    (by simp only [Region.span,pm]; decide)
  have pn : ((v.run t).st n).pc = 894 ∨ ((v.run t).st n).pc = 1002 := by simpa [Region.span] using en
  rcases pn with pn|pn
  · exfalso
    apply add
    have zero := (v.run t).calculate (xs := [0]) (v.start t) rfl ((ln.trans lt).trans live).le zeroed_kept zeroed (by omega) pn.le (fun _ _ _ => rfl)
    obtain ⟨_,_,site,_,frame⟩ := ((v.run t).step (List.getElem?_eq_getElem ((ln.trans lt).trans live))).frame
    change program.body[_]? = _ at site
    rw [pn] at site
    cases site.symm.trans still
    have at715 : ((v.run t).st m).regs 750 = some 0 := by
      rw [same 750 (by simp [Region.span]),frame 750 (by simp [Instr.dsts])]
      exact zero
    have post := ((v.run t).step (List.getElem?_eq_getElem (lt.trans live))).alu (on := true) (vs := [0,0]) (by rw [pm]; exact adds)
      ((F.real t).clean _ (lt.trans live)) rfl (by simp [TState.val,at715])
    simp only [ite_true] at post
    rw [same' 780 (by simp [Region.span]),post]
    rfl
  have inside : v.head t i ≤ n := by
    by_contra! early
    have := all _ early low
    rw [begins] at this
    revert this; decide
  obtain ⟨j,lj,ej⟩ := first F yes warp (⟨⟨at_.visit.bound,inside,by have := at_.visit.hi; omega⟩,by omega,pn⟩ : Event v t 1002 i n) (by decide) (by decide)
  exact ⟨j,by omega,ej⟩

/-- Each multiply writes every cell of both halves of its accumulator, a number. -/
theorem writes (lead : Leads ℓ u t) (yes : won win t = true) (at_ : Event v t p i k) (site : p ∈ Defined.Mma.factors.map (·.1)) (turn : i % 4 = col / 128)
    (low : row < 128) : ∃ e g, Acc v win u row col ((2*i+1 : Nat) : WithTop Nat) e ∧ G.In e (.cell u row col) ∧ G.Writes e ∧ G.wv e ≠ .leftover ∧
      ∃ q, q < 2 ∧ half ℓ t.1 q = u ∧ Issue v t k q (.mma (128*(i%4)) (256,128)) g ∧ G.issueOf e = some g ∧ G.operand? e = none := by
  obtain ⟨⟨p',a₁,b₁,f₁,z₁,e₁⟩,hf,rfl⟩ := List.mem_map.mp site
  have row' := List.getElem?_eq_getElem at_.live
  obtain ⟨_,_,w',ss,⟨flag,_⟩,sides,own,two,units⟩ := multiplies v F.zero (multiplier lead.warp) (F.present t) lead.lead at_.visit row'
    (fun j lt => F.ready t (lt.trans at_.live)) (F.real t row') hf at_.line
  obtain ⟨q,hq,here⟩ : ∃ q < 2, half ℓ t.1 q = u := by
    rcases lead.pair with e|e
    · exact ⟨0,by decide,by rw [half,ite_eq_left lead.lead,e]⟩
    refine ⟨1,by decide,?_⟩
    rw [half,ite_eq_right (by have := lead.lead; omega),e]
    exact (mate_spec h u.isLt).2.2.1
  have hu := List.getElem?_eq_getElem (show q < ((runs t)[k]'at_.live).unit.length by omega)
  obtain ⟨rs,w,eq,_⟩ := Cells.unit h (Nat.mod_lt _ (by decide)) sides (units q _ hu).2
  have at' : ((((runs t)[k]'at_.live).unit)[q]?).bind (·[rs.length]?) = some ⟨slot (half ℓ t.1 q) (i%4),.write .weak w⟩ := by
    rw [hu,Option.bind_some,eq]; simp
  obtain ⟨e,pos⟩ := F.total (.unit t k q rs.length) (by simp only [Prog.evAt,row',Option.bind_some,at',Option.map_some]; rfl)
  obtain ⟨g,y,ev,iss,eq'⟩ := Prog.unit_ev v.index.atName pos row' at'
  obtain ⟨fp,op⟩ := Access.mk.inj eq'
  have op' : y.op = .write .weak w := by revert op; cases y.op <;> simp [Op.mapR]
  have issue : Issue v t k q (.mma (128*(i%4)) (256,128)) g := ⟨iss,v.index.own iss row' (by
    rw [own]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,hu,Option.map_some])⟩
  rw [here] at fp
  refine ⟨e,g,.mul lead yes at_ site hq here turn issue ev fp (.inl ⟨w,op'⟩),?_,?_,?_,q,hq,here,issue,by rw [Exec.issueOf,ev],?_⟩
  · rw [Exec.In,Exec.fp,ev]; change _ ∈ y.fp; rw [fp]; exact in_slot.mpr ⟨rfl,low,turn.symm⟩
  · simp [Exec.Writes,Exec.acc?,ev,op',Op.writes]
  · simp [Exec.wv,Exec.acc?,ev,op']
  simp [Exec.operand?,Exec.acc?,ev,op',Op.operand?]

omit F in
/-- Two accesses that one accumulator's multiplies make in one visit are ordered as their multiplies, by the pipeline. -/
theorem piped {q q' : Nat} (issue : Issue v t k q (.mma (128*(i%4)) (256,128)) f) (issue' : Issue v t j q' (.mma (128*(i%4)) (256,128)) g)
    (hx : G.issueOf x = some f) (hy : G.issueOf y = some g) (lt : k < j)
    (kinds : G.operand? x = none ∧ (G.operand? y = none ∨ G.operand? y = some .acc) ∨ G.operand? x = some .acc ∧ G.operand? y = none) : G.BaseCause x y := by
  refine Exec.Pipe.toBase ⟨f,g,_,_,⟨hx,by rw [Exec.asyncOp,issue.2]⟩,⟨hy,by rw [Exec.asyncOp,issue'.2]⟩,v.index.part.events.order issue.2 issue'.2 (.inl lt),?_,by nofun⟩
  rcases kinds with ⟨a,b|b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp [Exec.pipes]

omit F in
theorem lift_eq {m n : Nat} : ((m : Nat) : WithTop Nat) = ((n : Nat) : WithTop Nat) ↔ m = n := WithTop.coe_inj

omit F in
theorem lift_zero {m : Nat} : ((m : Nat) : WithTop Nat) = 0 ↔ m = 0 := WithTop.coe_eq_zero

omit F in
theorem operand {z : Access Loc E .unit} (ev : G.ev e = .unit g z)
    (kind : (∃ w : Nat, z.op = .write .weak w) ∨ ∃ x, z.op = .read .weak (.feed .acc) x) :
    G.operand? e = none ∧ G.Writes e ∨ G.operand? e = some .acc ∧ ¬G.Writes e := by
  rcases kind with ⟨_,k⟩|⟨_,k⟩ <;> simp [Exec.operand?,Exec.Writes,Exec.acc?,ev,k,Op.operand?,Op.writes]

/-- A write and another access of one turn are one operation's, or two multiplies'. -/
theorem peers (ax : Acc v win u row col n x) (ay : Acc v win u row col m y) (eq' : ¬m ≠ n) (ne : x ≠ y) (wr : G.Writes x) :
    G.SameUnit x y ∨ G.AtomicWith x y ∨ G.BaseCause x y ∨ G.BaseCause y x := by
  cases ax with
  | grant pair lead zero live line name ev =>
    cases ay with
    | grant pair' lead' zero' live' line' name' ev' =>
      exfalso
      have cta := leads_cta h pair lead pair' lead'
      rename_i t k _ t' k' _
      obtain rfl : t = t' := Prod.ext cta (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) single (onward 813 (by decide)) live live' line line'
      exact ne (v.index.inj (name.trans name'.symm))
    | mul | load => exact absurd (lift_zero.mp (not_ne_iff.mp eq')) (by omega)
    | free => exact absurd (not_ne_iff.mp eq') (by first | exact WithTop.top_ne_coe | exact WithTop.coe_ne_top | simp)
  | mul lead yes at_ site two here turn issue ev fp kind =>
    cases ay with
    | grant => exact absurd (lift_zero.mp (not_ne_iff.mp eq').symm) (by omega)
    | load => exact absurd (lift_eq.mp (not_ne_iff.mp eq')) (by omega)
    | free => exact absurd (not_ne_iff.mp eq') (by first | exact WithTop.top_ne_coe | exact WithTop.coe_ne_top | simp)
    | mul lead' yes' at' site' two' here' turn' issue' ev' fp' kind' =>
      have same := lift_eq.mp (not_ne_iff.mp eq')
      rename_i t p i k q g z t' p' i' k' q' g' z'
      obtain rfl : i' = i := by omega
      obtain rfl := leads_same h lead lead' yes yes'
      have opx := (operand ev (kind.imp_right And.left)).resolve_right fun x => x.2 wr
      have opy := operand ev' (kind'.imp_right And.left)
      have ix : G.issueOf x = some g := by rw [Exec.issueOf,ev]
      have iy : G.issueOf y = some g' := by rw [Exec.issueOf,ev']
      rcases Nat.lt_trichotomy k k' with lt|rfl|gt
      · exact .inr (.inr (.inl (piped issue issue' ix iy lt (.inl ⟨opx.1,opy.imp And.left And.left⟩))))
      · left
        obtain rfl : q = q' := by
          unfold half at here here'
          have m := (mate_spec h t.1.isLt).2.2.2
          split at here <;> split at here' <;> try omega
          all_goals
            have := congrArg ℓ.clusters.rank (here.trans here'.symm)
            omega
        obtain rfl := v.index.inj (issue.1.trans issue'.1.symm)
        exact ⟨_,ix,iy⟩
      refine .inr (.inr (.inr (piped issue' issue iy ix gt ?_)))
      rcases opy with o|o
      · exact .inl ⟨o.1,.inl opx.1⟩
      exact .inr ⟨o.1,opx.1⟩
  | load _ _ _ _ _ _ _ ev => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | free cta zero live line name ev =>
    cases ay with
    | grant => exact absurd (not_ne_iff.mp eq') (by first | exact WithTop.top_ne_coe | exact WithTop.coe_ne_top | simp)
    | mul | load => exact absurd (not_ne_iff.mp eq') (by first | exact WithTop.top_ne_coe | exact WithTop.coe_ne_top | simp)
    | free cta' zero' live' line' name' ev' =>
      exfalso
      rename_i t k _ t' k' _
      obtain rfl : t = t' := Prod.ext (cta.trans cta'.symm) (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) ending (onward 1080 (by decide)) live live' line line'
      exact ne (v.index.inj (name.trans name'.symm))

/-- The access's turn, for an access of the cell. -/
def At (v : View h runs G) (win : Nat → Nat → Fin 32) (u : Fin ℓ.nctas) (row col : Nat) (n : WithTop Nat) (e : E) : Prop :=
  Acc v win u row col n e ∧ G.In e (.cell u row col)

/-- **A cell's accesses in turns.** -/
theorem turns : G.Turns (.cell u row col) (At v win u row col) where
  cell := spaced v
  inside := by
    rintro n e ⟨acc,at_⟩
    refine ⟨at_,?_⟩
    cases acc with
    | grant _ _ _ _ _ _ ev | free _ _ _ _ _ ev | load _ _ _ _ _ _ _ ev =>
      simp [Exec.IsInit,Exec.IsNc,Exec.operand?,Exec.acc?,ev,Op.operand?,Op.mapR]
    | mul _ _ _ _ _ _ _ _ ev _ kind =>
      rcases kind with ⟨_,k⟩|⟨⟨_,k⟩,_⟩ <;> simp [Exec.IsInit,Exec.IsNc,Exec.operand?,Exec.acc?,ev,k,Op.operand?]
  cover at_ mem init := by
    obtain ⟨u',eq,n,acc⟩ := Cells.cover F at_ mem init
    obtain rfl := Fin.ext eq
    exact ⟨n,acc,at_⟩
  order lt a b wr := order F lt a.1 b.1 a.2 wr
  peer := by
    intro n x y a b ne wr
    exact peers F a.1 b.1 (not_not.mpr rfl) ne wr
  fill := by
    rintro n e ⟨acc,at_⟩ rd data
    cases acc with
    | grant _ _ _ _ _ _ ev | free _ _ _ _ _ ev =>
      rw [Exec.obj,Exec.acc?,ev] at data; cases data
    | @mul t p i k q _ g y lead yes at' site two here turn issue ev fp kind =>
      refine ⟨by exact_mod_cast Nat.succ_pos _,WithTop.coe_ne_top,?_⟩
      have low : row < 128 := by
        rw [Exec.In,Exec.fp,ev] at at_
        change _ ∈ y.fp at at_
        rw [fp] at at_
        exact (in_slot.mp at_).2.1
      rcases kind with ⟨_,kd⟩|⟨⟨_,kd⟩,add⟩
      · simp [Exec.Reads,Exec.acc?,ev,kd,Op.reads] at rd
      obtain ⟨j,lt,there⟩ : ∃ j < k, Event v t 928 i j := by
        by_cases e : p = 928
        · subst e
          exact again F yes lead.warp at' (add (928,777,774,778,779,780) (by decide) rfl)
        have := small_mul site
        have : 928 ≤ p := by
          simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site
          omega
        exact first F yes lead.warp at' (by omega) (by omega)
      obtain ⟨w,g',acc,inW,wr,real,q',_,_,issue',iw,ow⟩ := writes F (row := row) (col := col) lead yes there (by decide) turn low
      refine ⟨_,w,by exact_mod_cast Nat.succ_pos _,⟨acc,inW⟩,wr,real,?_,piped issue' issue iw (by rw [Exec.issueOf,ev]) lt (.inl ⟨ow,.inr ?_⟩)⟩
      · rintro rfl
        simp [Exec.Writes,Exec.acc?,ev,kd,Op.writes] at wr
      simp [Exec.operand?,Exec.acc?,ev,kd,Op.operand?]
    | @load t p i k _ g y cta four at' site low turn issue ev =>
      refine ⟨by exact_mod_cast Nat.succ_pos _,WithTop.coe_ne_top,?_⟩
      obtain ⟨f,fence,_⟩ := start_load F four at' site issue rfl ev (by rw [Exec.obj,Exec.acc?,ev]; rfl)
      obtain ⟨m,j,_,_,lead,yes,com,_⟩ := received F four fence
      rw [cta] at lead
      obtain ⟨j',_,there⟩ := first F yes lead.warp com (by decide) (by decide)
      obtain ⟨w,g',acc,inW,wr,real,_⟩ := writes F (row := row) (col := col) lead yes there (by decide) turn low
      have ne : w ≠ e := by rintro rfl; simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
      exact ⟨_,w,by exact_mod_cast Nat.succ_pos _,⟨acc,inW⟩,wr,real,ne,
        order F (lift_lt.mpr (by omega)) acc (.load cta four at' site low turn issue ev) inW (.inl wr)⟩
  hollow := by
    rintro n e ⟨acc,at_⟩ wr left
    cases acc with
    | grant => exact .inl rfl
    | free => exact .inr rfl
    | mul _ _ _ _ _ _ _ _ ev _ kind =>
      rcases kind with ⟨_,k⟩|⟨⟨_,k⟩,_⟩ <;> simp [Exec.wv,Exec.acc?,ev,k] at left
    | load _ _ _ _ _ _ _ ev => simp [Exec.wv,Exec.acc?,ev] at left

/-- **Tensor Memory's cells are settled** in a complete view of runs without failures. -/
theorem settled (home row col : Nat) : Settled G (.cell home row col) := by
  by_cases small : home < ℓ.nctas
  · have T := turns F (u := ⟨home,small⟩) (row := row) (col := col)
    exact ⟨T.race,fun rf data => T.fed v.admitted rf data⟩
  have none {e : E} (at_ : G.In e (.cell home row col)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) : False := by
    obtain ⟨u,rfl,_⟩ := Cells.cover F at_ mem init
    exact small u.isLt
  refine ⟨fun ⟨x,y,wr,_,init,_,inX,_⟩ => none inX (.inr wr) init,fun rf _ => ?_⟩
  obtain ⟨_,rd,_,inR⟩ := v.admitted.wf.rf_wf _ _ _ rf
  exact (none inR (.inl rd) (Exec.Reads.not_init rd)).elim

end Lachesis.Gemm.Cells
