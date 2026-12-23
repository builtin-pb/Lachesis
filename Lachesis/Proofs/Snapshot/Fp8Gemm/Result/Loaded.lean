import Proofs.Snapshot.Fp8Gemm.Result.Arithmetic
import Proofs.Snapshot.Fp8Gemm.Cells.Last

/-! # The sums an epilogue thread scales

The number a strip's arithmetic starts from is what the thread's load of the accumulator returned, and that load read the
cell from the visit's last multiply. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output

/-- The line of a strip's load. -/
def loadAt : Nat → Nat | 0 => 1403 | 1 => 1513 | 2 => 1624 | _ => 1735

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem loads_ok : (List.range 4).all (fun s =>
    (match program.body[loadAt s]? with
      | some (none,.tcLd .s32x32b false ds (.reg _) 0 0) => ds == (List.range 32).map ((sheet s).sum+·)
      | _ => false) &&
    (Region.span (loadAt s+1) ((sheet s).store+3) [loadAt s] ((List.range 32).map ((sheet s).sum+·))).check Cells.anywhere program.body) = true := by by_reduction

/-- A matrix load leaves in its registers what its reads returned. -/
theorem load_values {e : Env Nat Loc} {s z : State} {r : StepOut Loc} {ds : List Nat} {x addr : Nat} {ls : List Loc}
    (run : Took e s (.tcLd .s32x32b false ds (.reg x) 0 0) r z) (hx : s.regs x = some addr) (small : addr < 2^32)
    (cells : e.tcCells .s32x32b false ds.length addr 0 = some ls) (once : ds.Nodup) (ok : z.fault = false) :
    ∃ vs : List (Val × Nat), vs.length = ls.length ∧ (∀ c ∈ vs, Loaded 4 c.1 c.2) ∧
      r.unit = [(ls.zip vs).map fun (l,y) => ⟨[l],.read .weak (.feed .tmem) y.1⟩] ∧
      ∀ (j d : Nat) (y : Val × Nat), ds[j]? = some d → vs[j]? = some y → z.regs d = some y.2 := by
  obtain ⟨⟨mt,cs⟩,step⟩ := run
  have at_ : tmemAt addr 0 0 = addr := by unfold tmemAt; omega
  simp only [Instr.step,TState.val,hx,Option.bind_eq_bind,Option.bind_some,at_,cells,Option.bind_eq_some_iff,
    Option.guard_eq_some'] at step
  obtain ⟨_,⟨len,vals⟩,step⟩ := step
  unfold tcIssue at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨⟨r',s'⟩,met,rfl,rfl⟩ := step
  have pack : ∀ xs : List Nat, tcPack false xs = xs := by intro xs; cases xs <;> rfl
  refine ⟨cs,len,vals,by simp,fun j d y hd hy => ?_⟩
  rcases meetStep_cases met with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
  swap; · cases ok
  have fold := fold_set once hd hy s
  rw [pack,List.zip_map_right,List.foldl_map]
  exact fold

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t : Thread ℓ} {i k s q e : Nat}

include F in
theorem Full.out : Output.Whole v := ⟨F.total,F.real,F.sch⟩

theorem strip_load : ∀ s < 4, (Defined.Output.strips.map fun b => (b.1,b.2.2)).contains (loadAt s,s) = true := by decide

include F in
/-- The line a region is entered from, in the same visit, with the registers held since. -/
theorem entered {d : Client} {p z n : Nat} {ks : List Nat} (at_ : Cells.Event v t p i k) (role : View.assigned t d)
    (ok : (Region.span (n+1) z [n] ks).check Cells.anywhere program.body = true) (lt : n < p) (hz : p ≤ z)
    (low : (Reader.sites d).header ≤ n) : ∃ j < k, Cells.Event v t n i j ∧ ∀ r ∈ ks, ((v.run t).st k).regs r = ((v.run t).st (j+1)).regs r := by
  obtain ⟨j,before,en,_,all,keep⟩ := (Cells.follows (v := v) t).entered (by rw [v.start]; rfl) (F.real t) ok at_.live
    (by simp only [Region.span,at_.line]; simp; omega)
  have pc : ((v.run t).st j).pc = n := by simpa [Region.span] using en
  refine ⟨j,before,⟨⟨at_.visit.bound,?_,before.trans at_.visit.hi⟩,before.trans at_.live,pc⟩,keep⟩
  by_contra! early
  have := all _ early at_.visit.lo
  rw [(v.header t role at_.visit.bound (at_.visit.lo.trans at_.live.le)).1] at this
  simp [Region.span] at this
  omega

include F in
/-- **The number an epilogue thread scales** at a store of strip `s` in visit `i` is what its load returned from the
thread's lane of the visit's accumulator. -/
theorem sum_read (four : 4 ≤ t.2.val/32) (hs : s < 4) (hq : q < 4) (at_ : Cells.Event v t ((sheet s).store+q) i k) (he : e < 32) :
    ∃ c g n j, j < k ∧ Cells.Event v t (loadAt s) i j ∧ Cells.Issue v t j 0 .tcLd g ∧
      G.ev c = .unit g ⟨[.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)],.read .weak (.feed .tmem) (.num n)⟩ ∧
      ((v.run t).st k).regs ((sheet s).sum+e) = some n ∧
      ∃ m j' w q' f, Cells.Final v win t.1 m i j' ∧ G.rf w (.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)) c ∧ G.Writes w ∧
        Cells.half ℓ m.1 q' = t.1 ∧ q' < 2 ∧ Cells.Issue v m j' q' (.mma (128*(i%4)) (256,128)) f ∧ G.issueOf w = some f ∧
        G.fp w = Cells.slot t.1 (i%4) := by
  have role := Cells.epilogue h four
  have ok := List.all_eq_true.mp loads_ok s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true] at ok
  obtain ⟨form,region⟩ := ok
  have order : loadAt s < (sheet s).store+q ∧ 1130 ≤ loadAt s := by
    have : ∀ s < 4, loadAt s < (sheet s).store ∧ 1130 ≤ loadAt s := by decide
    have := this s hs; omega
  obtain ⟨j,lt,here,keep⟩ := entered F at_ role region order.1 (by omega) order.2
  have hb : ∃ b ∈ Defined.Output.strips, b.1 = loadAt s ∧ b.2.2 = s := by
    have := strip_load s hs
    simp only [List.contains_iff_mem,List.mem_map,Prod.mk.injEq] at this
    obtain ⟨b,hb,x,y⟩ := this
    exact ⟨b,hb,x,y⟩
  obtain ⟨b,hb,hp,strip⟩ := hb
  have row := List.getElem?_eq_getElem here.live
  have real := F.real t row
  obtain ⟨ds,site,len⟩ := Defined.Output.ports b hb
  rw [hp] at site
  rw [site] at form
  have regs : ds = (List.range 32).map ((sheet s).sum+·) := by simpa using form
  have aim := Defined.Output.aimed v F.zero F.total role here.visit.bound here.visit.lo here.visit.hi here.live.le hb (by rw [hp]; exact here.line)
  have cells : (Prog.env (ℓ.prog program) t).tcCells .s32x32b false ds.length (Defined.Output.place (t.2.val/32) i b.2.2) 0 = some (Cells.row t.1 t.2 i s) := by
    rw [len,strip,show Defined.Output.place (t.2.val/32) i s = 2^16*(32*(t.2.val/32%4)) + (128*(i%4) + 32*s) by
      unfold Defined.Output.place; omega]
    exact locate_lane ℓ program t.1 t.2 0 (by omega)
  have run := Flow.took (by rw [here.line]; exact site) rfl real.fault real
  obtain ⟨vs,size,loaded,unit,values⟩ := load_values run aim (by unfold Defined.Output.place; omega) cells
    (by rw [regs]; exact List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range) ((F.real t).clean _ (by have := at_.live; omega))
  have size' : vs.length = 32 := by simpa [Cells.row] using size
  have hy := List.getElem?_eq_getElem (show e < vs.length by omega)
  have hl : (Cells.row t.1 t.2 i s)[e]? = some (.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)) := by simp [Cells.row,he]
  have at' : ((((runs t)[j]'here.live).unit)[0]?).bind (·[e]?) =
      some ⟨[.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)],.read .weak (.feed .tmem) (vs[e]'(by omega)).1⟩ := by
    have z : ((Cells.row t.1 t.2 i s).zip vs)[e]? = some (.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e),vs[e]'(by omega)) :=
      List.getElem?_zip_eq_some.mpr ⟨hl,hy⟩
    rw [unit]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,z,Option.map_some]
  obtain ⟨c,pos⟩ := F.total (.unit t j 0 e) (by simp only [Prog.evAt,row,Option.bind_some,at',Option.map_some]; rfl)
  obtain ⟨g,y,ev,iss,eq⟩ := Prog.unit_ev v.index.atName pos row at'
  have own : (((runs t)[j]'here.live).own[0]?) = some [.issue .tcLd] :=
    (Cells.loads v F.zero F.total role here.visit row hb (by rw [hp]; exact here.line) real).1
  have issue : Cells.Issue v t j 0 .tcLd g := ⟨iss,v.index.own iss row (by rw [own]; rfl)⟩
  have ev' : G.ev c = .unit g ⟨[.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)],.read .weak (.feed .tmem) (vs[e]'(by omega)).1⟩ := by
    obtain ⟨fp,op⟩ := y
    obtain ⟨rfl,o⟩ := Access.mk.inj eq
    rw [ev]
    cases op <;> simp [Op.mapR] at o
    obtain ⟨rfl,rfl,rfl⟩ := o
    rfl
  obtain ⟨m,j',w,q',f,n,fin,rf,ww,half,two,isw,iw,fpw,wv⟩ := Cells.load_source F (l := .cell 0 0 0) rfl four here
    (List.mem_map.mpr ⟨b,hb,hp⟩) (Nat.mod_lt _ (by decide)) (by omega) issue ev'
  -- the load returned a number below 2^32, so the register holds it
  have rd : G.Reads c := by rw [Exec.Reads,Exec.acc?,ev']; rfl
  have fpc : G.fp c = [.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e)] := by rw [Exec.fp,ev']
  have rv : G.rv c = (vs[e]'(by omega)).1 := by simp [Exec.rv,Exec.acc?,ev',Op.rv?]
  obtain ⟨num,hn⟩ : ∃ num, G.rv c = .num num := by
    refine (v.admitted.wf.rv_wf c rd).number fun w' l' rf' => ?_
    have := (v.admitted.wf.rf_wf _ _ _ rf').2.2.2
    rw [Exec.In,fpc] at this
    obtain rfl := List.mem_singleton.mp this
    obtain rfl := v.admitted.wf.rf_unique w' w _ c rf' rf
    rw [wv]; rfl
  have small := v.admitted.rv_num_lt rd hn
  rw [fpc] at small
  have bits32 : (G.space (.cell t.1 (t.2.val%128) (128*(i%4)+32*s+e))).bits = 32 := by rw [Cells.spaced v]; rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bits32] at small
  have reg := values e ((sheet s).sum+e) _ (by rw [regs]; simp [he]) hy
  have same : (vs[e]'(by omega)).2 = num := by
    have := loaded _ (List.getElem_mem (show e < vs.length by omega))
    rw [← rv,hn] at this
    exact this.trans (Nat.mod_eq_of_lt small)
  rw [← rv,hn] at ev'
  refine ⟨c,g,num,j,lt,here,issue,ev',?_,m,j',w,q',f,fin,rf,ww,half,two,isw,iw,fpw⟩
  rw [keep _ (List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩),reg,same]

end Lachesis.Gemm.Result
