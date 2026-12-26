import Kernels.GemmFp4.ElementsLast
/-! # The lane's 32 words and the scaling coefficient -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp Exec Cells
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
  {y : Val}
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x c w : E} {o o' : AsyncOp} {r r' : StepOut Loc}


/-- A register holds what its read returned, where that is a number. -/
theorem whole_value {n x : Nat} (ad : G.Admitted) (rd : G.Reads c) (size : ((G.fp c).map fun l => (G.space l).bits).sum = 32) (e : G.rv c = .num x) (ok : Loaded 4 (G.rv c) n) : n = x := by
  have small := ad.rv_num_lt rd e
  rw [size] at small
  rw [e] at ok
  exact ok.trans (Nat.mod_eq_of_lt small)

variable {σ z : State}
include adm h hr hx ad key inj total
/-- **What a strip's load leaves**: register `684 + e` holds the number that the read of the row's column `e` returned, from the
turn's last multiply. -/
theorem strip_loaded (low : kind s < 4) (did : Did runs s ⟨1,i,1,k,734⟩ m r) (few : k < 8)
    (run : Took ((ℓ.prog text.program).env s) σ (callAt s ⟨1,i,1,k,734⟩ (data σ)) r z) {e : Nat} (he : e < 32) :
    ∃ c g x t w, G.ev g = .own s (s,m) 0 (.issue .tcLd) ∧ G.issueOf c = some g ∧ G.fp c = [.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)] ∧ G.rv c = .num x ∧
      z.regs (684 + e) = some x ∧ G.rf w (.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)) c ∧ pair t = pair s ∧ Last G runs nm t i (rank s) w := by
  have lane := Stage.low_warp h low
  have small : strip i k < 8 := by unfold strip; split <;> omega

  obtain ⟨told,own,unit,regs⟩ := strip_shape small lane run
  obtain ⟨n,reg,loaded⟩ := regs (quiet_row adm h hr hx ad did.row) e he
  obtain ⟨c,g,⟨fp',op'⟩,_,iss,ev,fp,op⟩ := did.unit_at key total (q := 0) (j := e)
    (b := ⟨[.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)],.read .weak (.feed .tmem) (told.unit 0 e)⟩)
    (by simp [unit,he])
  have issue : G.ev g = .own s (s,m) 0 (.issue .tcLd) :=
    Prog.ev_own key iss (by rw [ownAt,did.row,Option.bind_some,own];rfl)
  have evt : G.ev c = .unit g ⟨[.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)],.read .weak (.feed .tmem) (told.unit 0 e)⟩ := by
    rw [ev]; dsimp only at fp
    rw [fp,show op' = _ from op_read op]
  clear ev
  have ev := evt
  have rd : G.Reads c := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fpc : G.fp c = [.cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e)] := by rw [Exec.fp,ev]
  have source {w l} (rf : G.rf w l c) : l = .cell s.1 s.2.val (208 * (i % 2) + 32 * strip i k + e) ∧ ∃ t, pair t = pair s ∧ Last G runs nm t i (rank s) w := by
    have := (ad.wf.rf_wf _ _ _ rf).2.2.2
    rw [Exec.In,fpc] at this
    obtain rfl := List.mem_singleton.mp this
    exact ⟨rfl,load_source adm h hr hx ad key inj total low did few issue ev lane ⟨by omega,by omega⟩ rf⟩
  obtain ⟨w,rf⟩ := ad.wf.rf_total c _ rd (by rw [Exec.In,fpc]; exact List.mem_singleton_self _)
  obtain ⟨_,t,same,last⟩ := source rf
  obtain ⟨x,ret⟩ := (ad.wf.rv_wf c rd).number fun w' l' rf' => by
    obtain ⟨_,_,_,_,_,fp',n,work⟩ := source rf'
    obtain ⟨_,_,_,_,_,_,ev',_⟩ := work.issued
    rw [Exec.wv,Exec.acc?,ev']; rfl
  have rv : G.rv c = told.unit 0 e := by simp [Exec.rv,Exec.acc?,ev,Op.rv?]
  refine ⟨c,g,x,t,w,issue,by rw [Exec.issueOf,ev],fpc,ret,?_,rf,same,last⟩

  rw [reg,whole_value ad rd (by rw [fpc]; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,spaced hx]; rfl)
    ret (n := n) (by rw [rv];exact loaded)]

/-- **`alpha`'s load** returned a number of the launch's four bytes, which its register keeps. -/
theorem alpha_loaded (did : Did runs s ⟨0,0,0,0,157⟩ m r)
    (run : Took ((ℓ.prog text.program).env s) σ (callAt s ⟨0,0,0,0,157⟩ (data σ)) r z) : ∃ c x, (∃ o, G.ev c = .own s (s,m) 0 o) ∧ G.rv c = .num x ∧
    z.regs 141 = some x ∧ (G.fp c).length = 4 ∧ ∀ j < 4, ∃ l w, ℓ.allocLoc 1 (alpha ℓ + j) = some l ∧ (G.fp c)[j]? = some l ∧ G.IsInit w ∧ G.In w l ∧ G.rf w l c := by
  change Took _ _ (.ld .weak (.sp .global) 4 [141] (.imm (alpha ℓ))) r _ at run
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨ls,at_,four,byte⟩ : ∃ ls, (Prog.env (ℓ.prog text.program) s).elems (.sp .global) 4 1 (alpha ℓ) = some [ls] ∧ ls.length = 4 ∧
      ∀ j l, ls[j]? = some l → ℓ.allocLoc 1 (alpha ℓ + j) = some l := by
    cases at_ : (Prog.env (ℓ.prog text.program) s).elems (.sp .global) 4 1 (alpha ℓ) with
    | none => simp [Instr.step,loadStep,TState.val,at_] at step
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
      rw [← output_loc (t := s)];exact this

  simp only [Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_some,List.length_singleton,at_,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨rfl,rfl⟩ := step
  obtain ⟨c,_,ev⟩ := did.own key total (k := 0) (j := 0) (x := .acc ⟨ls,.read .weak .ret (told.own 0)⟩) rfl
  have fpc : G.fp c = ls := by rw [Exec.fp,ev]; rfl
  have rv : G.rv c = (told.own 0) := by simp [Exec.rv,Exec.acc?,ev,Op.rv?,Op.mapR]
  have rd : G.Reads c := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have source {w l} (rf : G.rf w l c) : G.IsInit w ∧ G.In w l ∧ ∃ k o, l = .heap k o := by
    have al := (ad.wf.rf_wf _ _ _ rf).2.2.2
    rw [Exec.In,fpc] at al
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp al
    have lt : j < 4 := by rw [← four]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨init,aw⟩ := launched adm h hr hx ad key inj total ⟨(alpha ℓ,4),by simp [loaded],by omega,by dsimp only; omega⟩ (byte j l hj) rf
    obtain ⟨_,_,_,_,e⟩ := KLaunch.allocLoc_heap (byte j l hj)
    exact ⟨init,aw,_,_,e⟩
  obtain ⟨x,ret⟩ := (ad.wf.rv_wf c rd).number fun w l rf => by
    obtain ⟨init,aw,_,_,rfl⟩ := source rf
    exact soft_write adm h hr hx ad (by trivial) aw (ad.wf.rf_wf _ _ _ rf).1
  have eight : ∀ l ∈ ls, (G.space l).bits = 8 := fun l hl => by
    obtain ⟨w,rf⟩ := ad.wf.rf_total c l rd (by rwa [Exec.In,fpc])
    obtain ⟨_,_,_,_,rfl⟩ := source rf
    rw [hx.space]; rfl
  refine ⟨c,x,⟨_,ev⟩,ret,?_,by rw [fpc];exact four,fun j hj => ?_⟩
  · have value := whole_value ad rd (n := (told.own 0).loaded 4 (pick.num 0)) (by
      rw [fpc]
      match ls, four with
      | [a,b,d,e], _ => simp [eight]) ret (by rw [rv]; exact Val.loads _ _ _)
    simpa [TState.adv,TState.set] using congrArg some value
  · have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
    obtain ⟨w,rf⟩ := ad.wf.rf_total c ls[j] rd (by rw [Exec.In,fpc]; exact List.getElem_mem _)
    obtain ⟨init,aw,_⟩ := source rf
    exact ⟨ls[j],w,byte j _ hl,by rw [fpc]; exact hl,init,aw,rf⟩

end Lachesis.GemmFp4.Elements
