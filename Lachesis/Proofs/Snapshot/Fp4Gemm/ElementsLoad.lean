import Proofs.Snapshot.Fp4Gemm.SumsReads
import Proofs.Snapshot.Fp4Gemm.ElementsArithmetic
import Proofs.Snapshot.Fp4Gemm.OutputMemory
import Proofs.Kit.Matrix.Cells

/-! # What the load of a strip got

An epilogue lane's load of its row of the turn's accumulator reads what the turn's last multiply wrote (`load_source`), and leaves
those numbers in its registers (`strip_loaded`). The load of `alpha` reads the launch's bytes (`alpha_loaded`). -/
namespace Lachesis.Fp4.Elements
open Front Static Project Warp Cells
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t s : Thread ℓ} {u a b : Nat}
  {i k m q : Nat} {r : StepOut Loc} {w c g : E} {y : Val}

/-- Write `w` is the half of turn `i`'s last multiply that lands in CTA `2·pair t + q`. -/
def Last (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (i q : Nat) (w : E) : Prop :=
  q < 2 ∧ i < turns ℓ (pair t) ∧ ∃ (fp : List Loc) (n : Nat), Work T t i (steps ℓ - 1) 604 q (sumOp i 3) w ⟨fp,.write .weak n⟩

/-- **A load of a turn's accumulator reads the turn's last multiply.** -/
theorem load_source (W : Whole T) (low : kind s < 4) (did : Did T s ⟨1,i,1,k,734⟩ m r) (few : k < 8)
    (issue : G.ev g = .own s (s,m) 0 (.issue .tcLd)) (ev : G.ev c = .unit g ⟨[.cell s.1 a b],.read .weak (.feed .tmem) y⟩) (row : a < 128)
    (col : 208 * (i % 2) + 32 * strip i k ≤ b ∧ b < 208 * (i % 2) + 32 * strip i k + 32) (rf : G.rf w (.cell s.1 a b) c) :
    ∃ t, pair t = pair s ∧ Last T t i (rank s) w := by
  have ac := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2
  have load : Of T s.1 a b ((2*i+2 : Nat) : WithTop Nat) c := ⟨ac,row,.load low rfl did few issue ev col⟩
  -- the turn's last multiply
  obtain ⟨_,_,_,d,hf,_⟩ := load_starts W low did issue ev (unit_data ev rfl)
  obtain ⟨t,_,_,_,_,lead,same,com,_⟩ := received W d hf low
  have pos := Fp4.steps_pos T.host
  obtain ⟨_,_,_,d₂⟩ := com.before (((made_mma lead.warp lead.first (same ▸ did.inside)).2 (steps ℓ - 1) (by omega)).2 lead.won 604 (by decide)) (by earlier)
  have two : rank s < 2 := rank_lt s
  have mine : s.1.val = 2 * pair t + rank s := by rw [same]; exact (own_eq s).symm
  obtain ⟨z,_,_,nz,iss,evz,_⟩ := d₂.writeSum W (j := 3) rfl two
  have wz := d₂.work (j := 3) rfl two iss evz
  have hz : G.Writes z := by rw [wz.writes]; rfl
  have col' : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256 := by
    have : strip i k < 8 := by unfold strip; split <;> omega
    omega
  have inz : G.In z (.cell s.1 a b) := by
    rw [Exec.In,Exec.fp,evz,mine]; exact mem_sumCells.mpr ⟨a,row,b - 208 * (i % 2),by omega,by congr 1; omega⟩
  have last : Of T s.1 a b ((2*i+1 : Nat) : WithTop Nat) z := ⟨inz,row,.sum rfl wz two mine col' (.inl ⟨_,rfl⟩)⟩
  have ne : z ≠ c := by rintro rfl; rw [unit_writes ev] at hz; cases hz
  suffices w = z by subst this; exact ⟨t,same,two,same ▸ did.inside,_,_,wz⟩
  refine turn_source W last load hz ne (order W (lift_lt.mpr (by omega)) last load (.inl hz)) rf fun κ use wr lo hi => ?_
  obtain ⟨_,_,use⟩ := use
  cases use with
  | grant => exact absurd lo (by rw [not_le]; exact_mod_cast Nat.succ_pos _)
  | free => exact absurd hi (not_le.mpr (WithTop.coe_lt_top _))
  | load _ _ _ _ _ ev' => rw [unit_writes ev'] at wr; cases wr
  | use _ work _ _ op => obtain ⟨_,op⟩ := op; rw [work.writes,op] at wr; cases wr
  | fill _ _ _ _ col'' => omega
  | @sum t' i' k' j' l q' _ X at_ work two' home _ op =>
    obtain rfl : i' = i := by have := lift_le.mp lo; have := lift_le.mp hi; omega
    obtain rfl := lead_one T work.lead wz.lead (by omega)
    obtain rfl : q' = rank s := by omega
    have opX := (sum_op op).2.resolve_right fun o => by rw [work.writes,o.2] at wr; cases wr
    have := work.step; have := (sums_line at_).2.2.2
    by_cases end' : k' = steps ℓ - 1 ∧ j' = 3
    · obtain ⟨rfl,rfl⟩ := end'
      cases at_
      obtain ⟨_,_,D,nw⟩ := work.wrote W (j := 3) rfl two wr
      obtain ⟨rfl,rfl⟩ := D.same d₂
      exact .inl (one_write nw nz)
    · exact .inr (.inl (Exec.BasePath.reach (work.pipe wz (sums_order at_ (j := 3) rfl (by omega)) (sum_pipe (.inl opX.1) (.inl rfl) (.inl opX.1)))))

/-- A register holds what its read returned, where that is a number. -/
theorem whole_value {n x : Nat} (ad : G.Admitted) (rd : G.Reads c) (size : ((G.fp c).map fun l => (G.space l).bits).sum = 32) (e : G.rv c = .num x) (ok : Loaded 4 (G.rv c) n) : n = x := by
  have small := ad.rv_num_lt rd e
  rw [size] at small
  rw [e] at ok
  exact ok.trans (Nat.mod_eq_of_lt small)

/-- **What a strip's load leaves**: register `684 + e` holds the number that the read of the row's column `e` returned, from the
turn's last multiply. -/
theorem strip_loaded (W : Whole T) (low : kind s < 4) (did : Did T s ⟨1,i,1,k,734⟩ m r) (few : k < 8) {e : Nat} (he : e < 32) :
    ∃ c g x t w, G.ev g = .own s (s,m) 0 (.issue .tcLd) ∧ G.issueOf c = some g ∧ G.fp c = [.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)] ∧ G.rv c = .num x ∧
      ((v.run s).st (m+1)).regs (684 + e) = some x ∧ G.rf w (.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)) c ∧ pair t = pair s ∧ Last T t i (rank s) w := by
  have lane := Stage.low_warp T.host low
  have small : strip i k < 8 := by unfold strip; split <;> omega
  have cells : (Prog.env (ℓ.prog program) s).tcCells .s32x32b false (List.range' 684 32).length (tmemAt (2097152 * (s.2.val / 32) + 208 * (i % 2) + 32 * strip i k) 0 0) 0 =
      some ((List.range 32).map fun j => .cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + j)) := by
    rw [show tmemAt (2097152 * (s.2.val / 32) + 208 * (i % 2) + 32 * strip i k) 0 0 = 2^16 * (32 * (s.2.val / 32 % 4)) + (208 * (i % 2) + 32 * strip i k) by
      have : s.2.val / 32 < 4 := by omega
      have : i % 2 < 2 := Nat.mod_lt _ (by decide)
      unfold tmemAt; rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (b := 4) (by omega)]; omega]
    have := locate_lane (n := 32) ℓ program s.1 s.2 0 (a := 208 * (i % 2) + 32 * strip i k) (by omega)
    rwa [Nat.mod_eq_of_lt lane] at this
  have run : Took _ _ (.tcLd .s32x32b false (List.range' 684 32) (.imm (2097152 * (s.2.val / 32) + 208 * (i % 2) + 32 * strip i k)) 0 0) r _ := did.took
  obtain ⟨mt,cs,len,fits,rfl,after⟩ := Shape.fetch did.clean cells run
  have size : e < cs.length := by rw [len]; simpa using he
  have hc := List.getElem?_eq_getElem size
  have cell : ((List.range 32).map fun j => Loc.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + j))[e]? = some (.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)) := by simp [he]
  have both := List.getElem?_zip_eq_some (z := (_,cs[e])).mpr ⟨cell,hc⟩
  obtain ⟨c,name⟩ := W.total (.unit s m 0 e) (by
    simp only [Prog.evAt,did.row,Option.bind_some,List.getElem?_cons_zero,List.getElem?_map,both,Option.map_some]; rfl)
  obtain ⟨b,g,⟨fp,op⟩,hb,iss,ev,rfl,o⟩ := did.unit name
  have issue : G.ev g = .own s (s,m) 0 (.issue .tcLd) := v.index.own iss did.row rfl
  obtain rfl : b = ⟨[.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)],.read .weak (.feed .tmem) cs[e].1⟩ := by
    simpa only [Option.bind_some,List.getElem?_cons_zero,List.getElem?_map,both,Option.map_some,Option.some.injEq,eq_comm] using hb
  have read : op = .read .weak (.feed .tmem) cs[e].1 := op_read o
  subst read
  have rd : G.Reads c := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fpc : G.fp c = [.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)] := by rw [Exec.fp,ev]
  have source {w l} (rf : G.rf w l c) : l = .cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e) ∧ ∃ t, pair t = pair s ∧ Last T t i (rank s) w := by
    have := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2
    rw [Exec.In,fpc] at this
    obtain rfl := List.mem_singleton.mp this
    exact ⟨rfl,load_source W low did few issue ev lane ⟨by omega,by omega⟩ rf⟩
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total c _ rd (by rw [Exec.In,fpc]; exact List.mem_singleton_self _)
  obtain ⟨_,t,same,last⟩ := source rf
  obtain ⟨x,hx⟩ := (v.admitted.wf.rv_wf c rd).number fun w' l' rf' => by
    obtain ⟨_,_,_,_,_,fp',n,work⟩ := source rf'
    obtain ⟨_,_,_,_,_,_,ev',_⟩ := work.issued
    rw [Exec.wv,Exec.acc?,ev']; rfl
  have rv : G.rv c = cs[e].1 := by simp [Exec.rv,Exec.acc?,ev,Op.rv?]
  refine ⟨c,g,x,t,w,issue,by rw [Exec.issueOf,ev],fpc,hx,?_,rf,same,last⟩
  have value := whole_value v.admitted rd (by rw [fpc]; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spaced v]; rfl) hx (n := cs[e].2)
    (by rw [rv]; exact fits _ (List.getElem_mem size))
  rw [after]
  change (Shape.fill _ _ (tcPack false _)).regs _ = _
  have pack : ∀ xs : List Nat, tcPack false xs = xs := by intro xs; cases xs <;> rfl
  rw [pack,← value]
  exact Shape.loaded List.nodup_range' (j := e) (by simp [he]) (by simp [hc])

/-- **`alpha`'s load** returned a number of the launch's four bytes, which its register keeps. -/
theorem alpha_loaded (W : Whole T) (did : Did T s ⟨0,0,0,0,157⟩ m r) : ∃ c x, (∃ o, G.ev c = .own s (s,m) 0 o) ∧ G.rv c = .num x ∧
    ((v.run s).st (m+1)).regs 141 = some x ∧ ∀ j < 4, ∃ l w, ℓ.allocLoc 1 (alpha ℓ + j) = some l ∧ (G.fp c)[j]? = some l ∧ G.IsInit w ∧ G.In w l ∧ G.rf w l c := by
  have h := T.host
  have run : Took _ _ (.ld .weak (.sp .global) 4 [141] (.imm (alpha ℓ))) r _ := did.took
  obtain ⟨ls,at_,four,byte⟩ : ∃ ls, (Prog.env (ℓ.prog program) s).elems (.sp .global) 4 1 (alpha ℓ) = some [ls] ∧ ls.length = 4 ∧
      ∀ j l, ls[j]? = some l → ℓ.allocLoc 1 (alpha ℓ + j) = some l := by
    cases at_ : (Prog.env (ℓ.prog program) s).elems (.sp .global) 4 1 (alpha ℓ) with
    | none => obtain ⟨c,step⟩ := run; simp [Instr.step,loadStep,TState.val,at_] at step
    | some lss =>
      simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff,List.range_one,List.mapM_cons,List.mapM_nil,Option.pure_def,Option.some.injEq,
        Nat.zero_mul,Nat.add_zero] at at_
      obtain ⟨_,_,ls,hls,_,rfl,rfl⟩ := at_
      obtain ⟨len,each⟩ := Front.mapM_getElem? hls
      rw [List.length_range] at len
      refine ⟨ls,rfl,len,fun j l hl => ?_⟩
      have lt : j < 4 := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hl).1
      have := each j
      rw [List.getElem?_range lt,Option.bind_some,hl] at this
      exact Stage.global_heap this
  obtain ⟨cs,len,fits,rfl,after⟩ := Shape.load (ds := [141]) at_ run
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨c,_,ev⟩ := did.own W (k := 0) (j := 0) (x := .acc ⟨ls,.read .weak .ret y.1⟩) rfl
  have fpc : G.fp c = ls := by rw [Exec.fp,ev]; rfl
  have rv : G.rv c = y.1 := by simp [Exec.rv,Exec.acc?,ev,Op.rv?,Op.mapR]
  have rd : G.Reads c := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have source {w l} (rf : G.rf w l c) : G.IsInit w ∧ G.In w l ∧ ∃ k o, l = .heap k o := by
    have al := (v.admitted.wf.rf_wf _ _ _ rf).2.2.2
    rw [Exec.In,fpc] at al
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp al
    have lt : j < 4 := by rw [← four]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨init,aw⟩ := launched W ⟨(alpha ℓ,4),by simp [loaded],by omega,by dsimp only; omega⟩ (byte j l hj) rf
    obtain ⟨k,A,_,_,_,e⟩ := allocLoc_byte (byte j l hj)
    exact ⟨init,aw,_,_,e⟩
  obtain ⟨x,hx⟩ := (v.admitted.wf.rv_wf c rd).number fun w l rf => by
    obtain ⟨init,aw,_,_,rfl⟩ := source rf
    rw [(Valid.init_value v init aw).2]
    exact KLaunch.init_byte_obj ℓ program (p := none) (show Loc.ByteAt (.heap _ _) none from rfl)
  have eight : ∀ l ∈ ls, (G.space l).bits = 8 := fun l hl => by
    obtain ⟨w,rf⟩ := v.admitted.wf.rf_total c l rd (by rwa [Exec.In,fpc])
    obtain ⟨_,_,_,_,rfl⟩ := source rf
    rw [v.index.part.events.space]; rfl
  refine ⟨c,x,⟨_,ev⟩,hx,?_,fun j hj => ?_⟩
  · have value := whole_value v.admitted rd (n := y.2) (by
      rw [fpc]
      match ls, four with
      | [a,b,d,e], _ => simp [eight]) hx (by rw [rv]; exact fits _ (.head _))
    rw [after,← value]; simp [Shape.fill,TState.adv,TState.set]
  · have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
    obtain ⟨w,rf⟩ := v.admitted.wf.rf_total c ls[j] rd (by rw [Exec.In,fpc]; exact List.getElem_mem _)
    obtain ⟨init,aw,_⟩ := source rf
    exact ⟨ls[j],w,byte j _ hl,by rw [fpc]; exact hl,init,aw,rf⟩

end Lachesis.Fp4.Elements
