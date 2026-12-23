import Proofs.Snapshot.Fp8Gemm.Chart
import Proofs.Snapshot.Fp8Gemm.Inputs.Conclusion
import Proofs.Snapshot.Fp8Gemm.Inputs.Consume
import Proofs.Snapshot.Fp8Gemm.Output.Ship
import Proofs.Snapshot.Fp8Gemm.Shared.Words
import Proofs.Kit.Matrix.Unit
import Proofs.Snapshot.Fp8Gemm.Traffic.Scalar
import Proofs.Snapshot.Fp8Gemm.Traffic.Control

/-! # Who touches the staging strips and the scale row

Three kinds of access reach the shared bytes from 512 to 33792: an epilogue thread's store, an epilogue thread's load of
the scale row, and the read of a strip by the copy that ships it. Each is given with its record, its site and its bytes. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Traffic

/-- An event's record and place in it. -/
theorem located_own {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog program).evAt runs (name e) = some ((G.ev e).mapE name)) {e : E} {t : Thread ℓ} {rec : Thread ℓ × Nat}
    {k : Nat} {ev : Ev Loc} (he : G.ev e = .own t rec k ev) :
    ∃ i m r st, rec = (t,i) ∧ name e = .own t i k m ∧ (runs t)[i]? = some r ∧ r.own[k]? = some st ∧ st[m]? = some ev := by
  obtain ⟨i,m,eq,pos,at_⟩ := Prog.own_name hn he
  simp only [ownAt,Option.bind_eq_some_iff] at at_
  obtain ⟨r,hr,st,hs,hm⟩ := at_
  exact ⟨i,m,r,st,eq,pos,hr,hs,hm⟩

/-- The scale row's loads. -/
def loads : List Nat := [1387,1388,1389,1390,1391,1392,1393,1394,1503,1504,1505,1506,1507,1508,1509,1510,
  1614,1615,1616,1617,1618,1619,1620,1621,1725,1726,1727,1728,1729,1730,1731,1732]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem reads_at : program.body.zipIdx.all (fun (l,p) => match l.2 with
    | .ld q (.sp .shared) .. => ([553,767,862,1139,818,1087].contains p || loads.contains p) && q == .weak
    | _ => true) = true := by by_reduction

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem stores_at : [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825].all
    (fun p => program.body[p]?.any fun l => match l with | (none,.st .weak (.sp .shared) 4 _ _) => true | _ => false) = true := by
  by_reduction

theorem alloc_line : program.body[813]? = some (none,.alloc (.disp 679 32 0) (.reg 680)) := by by_reduction

/-- These have no asynchronous unit. -/
def alone : Instr Nat → Bool
  | .ld .. | .st .. | .waitLoop .. | .mbInit .. | .arrive .. => true
  | _ => false

theorem unitless {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {i : Instr Nat} (h : alone i = true)
    (run : Took e s i r z) : r.unit = [] := by
  obtain ⟨c,step⟩ := run
  cases i <;> simp only [alone,Bool.false_eq_true] at h
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst r; rfl

/-- Nor has an allocation, whose accesses are all its lanes'. -/
theorem alloc_unitless {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {a n : Src Nat} (run : Took e s (.alloc a n) r z) :
    r.unit = [] := by
  obtain ⟨c,step⟩ := run
  have meet {i : Instr Nat} {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {s' : Option State}
      (step : meetStep e s i x ord mt rest s' ok = some (r,z)) : r.unit = [] := by
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    split at step <;> cases step <;> rfl
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,step⟩ := step
  unfold tcStep at step
  dsimp only at step
  split at step
  all_goals
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    exact meet step

theorem store_site {t pc off n : Nat} (s : StoreAt t pc off n) :
    pc ∈ [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825] := by
  rcases s with ⟨rfl,_⟩|⟨_,i,hi,j,hj,rfl,_⟩
  · decide
  interval_cases i <;> interval_cases j <;> decide

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {home j : Nat} {e : E}

/-- A store of an epilogue thread. -/
structure Stored (v : View h runs G) (e : E) (t : Thread ℓ) (i q off n : Nat) : Prop where
  pc : ((v.run t).st i).pc = q
  live : i < (runs t).length
  site : StoreAt t.2.val q off n
  ev : ∃ fp w, G.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak w⟩)

/-- Every write of these bytes after the launch is an epilogue thread's store. -/
theorem stored (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (lo : 512 ≤ j) (hi : j < 33792) :
    ∃ t i q off n, t.1.val = home ∧ off ≤ j ∧ j < off + n*4 ∧ Stored v e t i q off n := by
  obtain ⟨t,i,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  obtain ⟨rfl,off,n,s,l,r',_⟩ := ((writers h (v.run t) (v.start t) hit row).data hit (by omega)).resolve_left (by omega)
    |>.resolve_left (by omega) |>.resolve_right (by omega)
  have live := (List.getElem?_eq_some_iff.mp row).1
  refine ⟨t,i,_,off,n,rfl,l,r',rfl,live,s,?_⟩
  obtain ⟨g,op,site,_,run⟩ := hit.issued ((v.run t).step row)
  have form := List.all_eq_true.mp stores_at _ (store_site s)
  have site' : program.body[((v.run t).st i).pc]? = some (g,op) := site
  rw [site',Option.any_some] at form
  split at form <;> try contradiction
  rename_i eq
  cases eq
  obtain ⟨⟨⟩,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  cases he : G.ev e with
  | init l w => exact (real ⟨_,_,he⟩).elim
  | unit f x =>
    obtain ⟨t',i',u,m,r',x',eq,row',there,_⟩ := Prog.unit_name v.index.atName he
    rw [eq] at pos
    cases pos
    cases row.symm.trans row'
    simp at there
  | own t' rec k x =>
    obtain ⟨i',m,r',st,rfl,eq,row',hs,hm⟩ := located_own v.index.atName he
    rw [eq] at pos
    cases pos
    cases row.symm.trans row'
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hs
      subst st
      rw [List.getElem?_map] at hm
      obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hm
      exact ⟨_,_,rfl⟩
    | k+1 => simp at hs

/-- A load of the scale row. -/
structure Fetched (v : View h runs G) (e : E) (t : Thread ℓ) (i : Nat) : Prop where
  pc : ((v.run t).st i).pc ∈ loads
  live : i < (runs t).length
  ev : ∃ fp w, G.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret w⟩)

/-- Every read of these bytes by a thread is a load of the scale row. -/
theorem fetched (rd : G.Reads e) (th : G.IsThread e) (pure : ¬G.Writes e) (at_ : G.In e (octet home j)) (lo : 512 ≤ j)
    (hi : j < 33792) : ∃ t i, t.1.val = home ∧ 33280 ≤ j ∧ Fetched v e t i := by
  obtain ⟨t,i,r,pos,row,hit⟩ := Inspects.record v.index.atName rd th at_ pure
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨rfl,-⟩ := examines h (v.run t) (v.start t) hit row
  obtain ⟨g,op,site,_,run⟩ := hit.touch.issued ((v.run t).step row)
  have site' : program.body[((v.run t).st i).pc]? = some (g,op) := site
  have own := List.all_eq_true.mp checks _ (List.mem_of_getElem? site')
  change (avoidsShared op || Inspects.other op || ownAccess op) = true at own
  rw [hit.touch.shared run,hit.own run,Bool.false_or,Bool.false_or] at own
  unfold ownAccess at own
  split at own <;> try contradiction
  · rename_i q sp size ds addr
    obtain ⟨_,val,pointer,m,hm,d,hd,loc⟩ := hit.load run
    obtain rfl : sp = .shared := by
      by_contra ne
      exact Warp.not_shared ne loc
    have form := List.all_eq_true.mp reads_at _ (List.mk_mem_zipIdx_iff_getElem?.2 site')
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at form
    obtain ⟨where_,rfl⟩ := form
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h (v.run t) (v.start t) live.le site' (by simp [inspect])
    simp only [inspect] at vals
    obtain ⟨w,hw,rfl⟩ := Warp.mapM_one vals
    cases hw.symm.trans pointer
    have at_ {off : Nat} (eq : val + m*size + d = base (ℓ.clusters.rank t.1) off) (lt : off < 230400) : off = j := by
      rw [eq] at loc
      exact (Loc.byte.inj (Option.some.inj ((h.located layout (t := t.2) .here lt (by decide) (Nat.mod_one _)).symm.trans loc))).2.2
    simp only [profile] at ok
    have low : 33280 ≤ j ∧ ((v.run t).st i).pc ∈ loads := by
      split_ifs at ok with one two <;> simp only [Bool.and_eq_true,beq_iff_eq] at ok
      · obtain ⟨⟨rfl,hn⟩,ok⟩ := ok
        obtain ⟨k,hk,rfl⟩ := in_slots.mp ok
        have := at_ (by rw [base_add,base_add]) (by omega)
        omega
      · obtain ⟨⟨rfl,hn⟩,rfl⟩ := ok
        have := at_ (by rw [base_add,base_add]) (by omega)
        omega
      obtain ⟨⟨rfl,hn⟩,ok⟩ := ok
      obtain ⟨k,hk,rfl⟩ := in_slots.mp ok
      have := at_ (by rw [base_add,base_add]) (by omega)
      refine ⟨by omega,?_⟩
      rcases where_ with w|w
      · simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Bool.or_eq_true,beq_iff_eq] at w one two
        omega
      simpa using w
    refine ⟨t,i,rfl,low.1,low.2,live,?_⟩
    obtain ⟨cs,step⟩ := run
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    obtain ⟨t',rec,k,x,he⟩ := th
    obtain ⟨i',m,r',st,rfl,eq,row',hs,hm⟩ := located_own v.index.atName he
    rw [eq] at pos
    cases pos
    cases row.symm.trans row'
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hs
      subst st
      rw [List.getElem?_map] at hm
      obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hm
      exact ⟨_,_,he⟩
    | k+1 => simp at hs
  · obtain ⟨ns,vals,ok⟩ := Traffic.placed h (v.run t) (v.start t) live.le site' (by simp [inspect])
    simp only [inspect] at vals
    obtain ⟨w,hw,rfl⟩ := Warp.mapM_one vals
    obtain ⟨off,rfl,small,aligned⟩ := query (p := ((v.run t).st i).pc) (r := ℓ.clusters.rank t.1) (v := w) ok
    have := within (hit.wait run hw (h.barrier layout .here (by omega) aligned))
    omega
  obtain ⟨_,_,_,bad⟩ := pointer_bounds h (v.run t) (v.start t) live.le hit.touch site' run
  omega

/-- The read of a strip by its copy. -/
structure Shipping (v : View h runs G) (e : E) (t : Thread ℓ) (i s : Nat) : Prop where
  small : s < 4
  pc : ((v.run t).st i).pc = shipPC s
  live : i < (runs t).length
  ev : ∃ f ls w, G.ev e = .unit f ⟨ls,.read .weak (.feed .src) w⟩ ∧ G.ev f = .own t (t,i) 0 (.issue .bulkGroup) ∧
    ∀ l ∈ ls, ∃ j, l = octet t.1 j ∧ strip s ≤ j ∧ j < strip s + 8192

/-- **Every asynchronous read of shared memory** is a strip's copy, or a multiply's read of the input stages. -/
theorem unit_reader {win : Nat → Nat → Fin 32} (real : ∀ t, (v.run t).Sound) (team : ∀ u, Iterations.Workers v u win) (rd : G.Reads e) (un : ¬G.IsThread e) (pure : ¬G.Writes e)
    (at_ : G.In e (octet home j)) :
    (∃ t i s, t.1.val = home ∧ strip s ≤ j ∧ j < strip s + 8192 ∧ Shipping v e t i s) ∨
      ∃ (u : Fin ℓ.nctas) (D : Inputs.Box) (n o : Nat), Inputs.UseByte v u win D n o e ∧
        D.atByte ℓ u o = octet home j := by
  cases he : G.ev e with
  | init l w => simp [Exec.Reads,Exec.acc?,he] at rd
  | own t r k x => exact (un ⟨_,_,_,_,he⟩).elim
  | unit f x =>
  obtain ⟨t,i,u,m,r,x',pos,row,there,issue,eq⟩ := Prog.unit_name v.index.atName he
  obtain ⟨us,hu,hm⟩ := Option.bind_eq_some_iff.mp there
  have both := Access.mk.inj eq
  have mem : octet home j ∈ x'.fp := by rw [← both.1]; simpa only [Exec.In,Exec.fp,he] using at_
  have quiet : x'.op.writes = false := by
    have := congrArg Op.writes both.2
    rw [Warp.writes_mapR,Warp.writes_mapR] at this
    rw [← this]
    simpa [Exec.Writes,Exec.acc?,he] using pure
  have hit : Touch r (octet home j) false := .unit (List.mem_of_getElem? hu) (List.mem_of_getElem? hm) mem quiet
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨g,op,site,_,run⟩ := hit.issued ((v.run t).step row)
  have site' : program.body[((v.run t).st i).pc]? = some (g,op) := site
  have pass := List.all_eq_true.mp classified _ (List.mk_mem_zipIdx_iff_getElem?.2 site')
  change (avoidsShared op || accepts ((v.run t).st i).pc (g,op)) = true at pass
  rw [hit.shared run,Bool.false_or] at pass
  have none' (a : alone op = true) : False := by rw [unitless a run] at hu; simp at hu
  unfold accepts at pass
  split at pass <;> (first | contradiction | (rename_i eq'; cases eq')) <;> try exact (none' rfl).elim
  · obtain ⟨into,dims,us',rfl,only,_⟩ := Words.multiply run
    obtain ⟨w,shape⟩ := only us (List.mem_of_getElem? hu) x' (List.mem_of_getElem? hm) quiet ⟨_,mem,rfl⟩
    obtain ⟨fp',op⟩ := x'
    cases shape
    have ev : G.ev e = .unit f ⟨fp',.read .weak (.feed .src) w⟩ := he.trans (by congr 1; exact Access.mapR_read eq)
    obtain ⟨t,k,i,j',p,out,unit,stamp,row,pos,col,issue,pc,step⟩ := Inputs.Matrix.decode v ev (by
      rw [Exec.asyncOp,v.index.own issue row (v := .issue (.mma into dims)) (by
        have lt := (List.getElem?_eq_some_iff.mp hu).1
        simp [lt])])
    obtain ⟨_,_,_,_,all⟩ := Inputs.Matrix.consume (t := t) (team t.1) rfl ev stamp row pos col issue pc step
    obtain ⟨D,o,_,_,_,eq,used⟩ := all _ mem
    exact .inr ⟨_,_,_,_,used,eq⟩
  · obtain ⟨s,hs,hp,ps,ls,ld,w,rfl,bytes,hls,hld⟩ := ship h (v.run t) (v.start t) live.le site' run
    have inside := fun l hl => taken (t := t.2) h (l := l) hs bytes hls hl
    match u with
    | u+1 => simp [storeRec] at hu
    | 0 =>
      simp only [storeRec,List.getElem?_cons_zero,Option.some.injEq] at hu
      subst us
      match m with
      | 0 =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hm
        subst x'
        obtain ⟨j',eq'',l,r'⟩ := inside _ mem
        have same := Loc.byte.inj eq''
        have home' := (Prod.mk.inj (Option.some.inj same.2.1)).1
        refine .inl ⟨t,i,s,home'.symm,by omega,by omega,hs,hp,live,f,ls,w,?_,?_,inside⟩
        · rw [he]; congr 1; exact Access.mapR_read eq
        exact v.index.own issue row (by simp [storeRec])
      | 1 =>
        simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hm
        subst x'
        simp [Op.writes] at quiet
      | m+2 => simp at hm
  · obtain ⟨_,_,_,_,_,hd,hs,hb,hc,map⟩ := intent h (v.run t) (v.start t) live.le site'
    obtain ⟨_,_,_,_,_,ls,ld,lf,_,lm,w,z,_,global,_,_,_,_,rfl⟩ := placedPacket run hd hs hb hc map hu
    have x'in := List.mem_of_getElem? hm
    simp only [List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at x'in
    rcases x'in with (rfl|rfl|rfl)|fill
    · obtain ⟨_,_,loc⟩ := mapM_mem global _ mem
      exact (Warp.not_shared (by decide) loc).elim
    · simp [Op.writes] at quiet
    · simp [Access.signal,Op.writes] at quiet
    split at fill <;> simp at fill
    subst x'
    simp [Op.writes] at quiet
  · rw [alloc_unitless run] at hu; simp at hu
  · obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,units,rfl,_⟩ := step
    obtain ⟨_,_,eq''⟩ := mapM_mem units _ (List.mem_of_getElem? hu)
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq''
    obtain ⟨_,_,_,_,rfl⟩ := eq''
    cases List.mem_singleton.mp (List.mem_of_getElem? hm)
    simp [Access.signal,Op.writes] at quiet
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,units,rfl,_⟩ := step
  obtain ⟨_,_,eq''⟩ := mapM_mem units _ (List.mem_of_getElem? hu)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq''
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := eq''
  have x'in := List.mem_of_getElem? hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at x'in
  rcases x'in with rfl|rfl <;> simp [Access.signal,Op.writes] at quiet

/-- None reads the first 512 bytes: the control words, the replies and the allocation's address. -/
theorem shipping (real : ∀ t, (v.run t).Sound) (team : ∃ win, ∀ u, Iterations.Workers v u win) (rd : G.Reads e) (un : ¬G.IsThread e) (pure : ¬G.Writes e)
    (at_ : G.In e (octet home j)) (hi : j < 33792) :
    ∃ t i s, t.1.val = home ∧ strip s ≤ j ∧ j < strip s + 8192 ∧ Shipping v e t i s :=
  (unit_reader v real team.choose_spec rd un pure at_).resolve_right fun ⟨_,D,_,_,_,eq⟩ => by
    have := D.bounds
    have := (Loc.byte.inj eq).2.2
    omega

end
end Lachesis.Gemm.Output
