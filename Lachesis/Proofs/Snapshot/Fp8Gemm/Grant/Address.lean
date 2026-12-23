import Proofs.Snapshot.Fp8Gemm.Grant.Handle
import Proofs.Snapshot.Fp8Gemm.Warp.Rejoin
import Proofs.Snapshot.Fp8Gemm.Traffic.Control
import Proofs.Snapshot.Fp8Gemm.Iterations.Identify
import Proofs.Kit.Matrix.Handoff

/-! # Everyone reads the address 0

Each CTA's allocating lane stores the address once. The lanes of its warp load it past the warp barrier that follows,
the epilogue's threads past barrier 6, so every load returns the 0 that was stored. -/
namespace Lachesis.Gemm.Grant
open Front Project Flow Prog Named Lachesis.Gemm.Traffic

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t s : Thread ℓ} {i j k : Nat} {r : StepOut Loc} {e f q : E}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "U" => Fin.val (Prod.fst t)

/-- The instructions that publish the address have not failed. -/
def Opened (v : View h runs G) : Prop := ∀ (t : Thread ℓ) i r, (runs t)[i]? = some r →
  [813,814,817,818,1086,1087].contains ((v.run t).st i).pc = true →
  Valid (Prog.env (ℓ.prog program) t) ((v.run t).st i) r ((v.run t).st (i+1)) ∧
    (i+1 < (runs t).length → ((v.run t).st (i+1)).fault = false)

theorem Opened.of_valid (real : ∀ t i r, (runs t)[i]? = some r →
    Valid (Prog.env (ℓ.prog program) t) ((v.run t).st i) r ((v.run t).st (i+1))) : Opened v :=
  fun t _ _ row _ => ⟨real t _ _ row,fun lt => (real t _ _ (List.getElem?_eq_getElem lt)).fault⟩

/-- The allocating lane's store of the address. -/
def Stored (v : View h runs G) (u : Nat) (e : E) : Prop :=
  ∃ t k r st, t.1.val = u ∧ t.2.val = 0 ∧ ((v.run t).st k).pc = 813 ∧ ((v.run t).st (k+1)).pc = 814 ∧ (runs t)[k]? = some r ∧
    st = (if ℓ.clusters.rank u % 2 = 0 then 7 else 3) ∧ v.name e = .own t k st 0 ∧
    G.ev e = .own t (t,k) st (.acc ⟨bytes u 384 4,.write .weak 0⟩)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem first : Interval.check ⟨814,817,[]⟩ program.body := by by_reduction
theorem second : Interval.check ⟨815,818,[]⟩ program.body := by by_reduction
theorem third : Interval.check ⟨1087,1087,[]⟩ program.body := by by_reduction
theorem loadM : program.body[818]? = some (none,.ld .weak (.sp .shared) 4 [683] (.shared 1408)) := by by_reduction
theorem loadE : program.body[1087]? = some (none,.ld .weak (.sp .shared) 4 [908] (.shared 1408)) := by by_reduction
theorem keptM : Interval.check ⟨819,1081,[683]⟩ program.body := by by_reduction
theorem keptE : Interval.check ⟨1088,1852,[908]⟩ program.body := by by_reduction
theorem single : Interval.check ⟨0,813,[]⟩ program.body := by by_reduction
end

variable (W : Whole v) (O : Opened v)

include W in
theorem Stored.of_row (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩)
    (good : ((X).st (k+1)).fault = false) (lead : t.2.val = 0) (pc : ((X).st k).pc = 813) :
    ∃ e st x, Stored v U e ∧ G.ev e = .own t (t,k) st (.acc x) := by
  rcases clean v W row ne pc with ⟨_,bad⟩|⟨mt,mid,w,given,rfl,next⟩
  · rw [bad] at good; cases good
  rw [lead,ite_eq_left (by rfl)] at given
  have go : ((X).st (k+1)).pc = 814 := by rw [next]; change ((X).st k).pc+1 = _; rw [pc]
  cases given with
  | @even v' pv x w even more tail =>
    have at_ : ownAt runs t k 7 0 = some (.acc ⟨bytes U 384 4,.write .weak 0⟩) := by rw [ownAt,row]; rfl
    obtain ⟨e,pos⟩ := W t k pc at_
    have ev := v.index.own pos row (by simpa [ownAt,row] using at_)
    exact ⟨e,_,_,⟨t,k,_,7,rfl,lead,pc,go,row,by simp [even],pos,ev⟩,ev⟩
  | @odd w odd =>
    have at_ : ownAt runs t k 3 0 = some (.acc ⟨bytes U 384 4,.write .weak 0⟩) := by rw [ownAt,row]; rfl
    obtain ⟨e,pos⟩ := W t k pc at_
    have ev := v.index.own pos row (by simpa [ownAt,row] using at_)
    exact ⟨e,_,_,⟨t,k,_,3,rfl,lead,pc,go,row,by simp [odd],pos,ev⟩,ev⟩

theorem Stored.unique {u : Nat} (x : Stored v u e) (y : Stored v u f) : e = f := by
  obtain ⟨t,k,r,_,ht,h0,pc,go,row,rfl,pos,_⟩ := x
  obtain ⟨t',k',r',_,ht',h0',pc',go',row',rfl,pos',_⟩ := y
  obtain rfl : t = t' := Prod.ext (Fin.ext (ht.trans ht'.symm)) (Fin.ext (h0.trans h0'.symm))
  have : k = k' := by
    rcases Nat.lt_trichotomy k k' with lt|eq|gt
    · have := (v.run t).past_head single (by rw [go]; decide) lt (List.getElem?_eq_some_iff.mp row').1.le
      omega
    · exact eq
    have := (v.run t).past_head single (by rw [go']; decide) gt (List.getElem?_eq_some_iff.mp row).1.le
    omega
  subst this
  exact v.index.inj (pos.trans pos'.symm)

include W in
/-- Every write of the address is the store. -/
theorem Stored.cover {u : Fin ℓ.nctas} (wr : G.Writes e) (real : ¬G.IsInit e) (hj : j < 4)
    (at_ : G.In e (octet u.val (384+j))) : Stored v u e := by
  obtain ⟨t,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  have info := writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row
  obtain ⟨_,_,pc,home⟩ := ((info.data hit (by omega)).resolve_left (by omega)).resolve_right (by rintro (⟨_,_,_,_,_⟩|_) <;> omega)
  obtain ⟨st,x,zero,name,ev,mem,stage,go,_⟩ := allocated v W row pc pos at_ (by simp)
  rw [home] at mem ⊢
  have cell {u'' : Nat} : octet t.1.val (384+j) ∉ cells u'' := fun m => by obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp m; cases eq
  cases stage with
  | save lead is =>
    obtain rfl := List.mem_singleton.mp is
    exact ⟨t,k,_,_,rfl,zero,pc,go,row,by rw [ite_eq_left lead],name,ev⟩
  | keep lead is =>
    obtain rfl := List.mem_singleton.mp is
    exact ⟨t,k,_,_,rfl,zero,pc,go,row,by rw [ite_eq_right (by omega)],name,ev⟩
  | take _ is => obtain rfl := List.mem_singleton.mp is; exact ((List.mem_append.mp mem).elim cell cell).elim
  | own _ is | peer _ is | look _ is | give _ is | ask _ is | free _ is =>
    obtain rfl := List.mem_singleton.mp is; simp [Ev.fp] at mem

theorem run_grant {r : StepOut Loc} (row : (runs t)[k]? = some r) (pc : ((X).st k).pc = 813)
    (good : Valid Eₜ ((X).st k) r ((X).st (k+1))) : r ≠ ⟨[],[]⟩ := by
  have live : k < (runs t).length := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨ha,hn⟩ := Iterations.Mma.grantArgs v live.le pc
  have run := Flow.took (by rw [pc]; exact Iterations.Mma.grant) rfl good.fault good
  rcases (paired h (t := t)).record ha hn (space h) run with ⟨⟨i,rfl⟩,_⟩|⟨mt,mid,w,_,rfl,_⟩ <;> simp [syncEvs]

include W O in
/-- The allocating lane has stored the address before any later line of its own. -/
theorem Stored.present (lead : t.2.val = 0) (lt : k < (runs t).length) (pc : 813 < ((X).st k).pc)
    (hi : ((X).st k).pc ≤ 817) : ∃ e i st x, Stored v U e ∧ i < k ∧ ((X).st i).pc = 813 ∧ G.ev e = .own t (t,i) st (.acc x) := by
  obtain ⟨i,before,at_,_,_⟩ := Interval.source (X) first (by rw [v.start]; rfl) lt.le pc hi
  have row := List.getElem?_eq_getElem (before.trans lt)
  obtain ⟨good,clean⟩ := O t i _ row (by rw [at_]; rfl)
  obtain ⟨e,st,x,stored,ev⟩ := Stored.of_row v W row (run_grant v row at_ good) (clean (by omega)) lead at_
  exact ⟨e,i,st,x,stored,before,at_,ev⟩

set_option maxRecDepth 8000 in
/-- An epilogue lane past barrier 6 has waited there. -/
theorem waited_six (row : (runs t)[k]? = some r) (pc : ((X).st k).pc = 1086)
    (good : Valid Eₜ ((X).st k) r ((X).st (k+1))) (clean : ((X).st (k+1)).fault = false) :
    Waits runs U (Crews.name true) t k := by
  have ok := List.all_eq_true.mp Crews.sites (1086,906,907,true) (by decide)
  simp only [Crews.good,Bool.and_eq_true,beq_iff_eq,ite_true] at ok
  have at_ : program.body[((X).st k).pc]? = some (none,.bar (.reg 906) (.reg 907) .sync) := pc ▸ ok.1.1.2
  obtain ⟨hx,-,-⟩ := Crews.operands v (List.getElem?_eq_some_iff.mp row).1.le at_
  obtain ⟨z,step⟩ := Flow.took at_ rfl good.fault good
  obtain ⟨mt,id,m,q,y,w,hid,_,_,⟨_,bad⟩|⟨eq,_⟩⟩ := Named.shape (.inl rfl) step
  · rw [clean] at bad; contradiction
  obtain rfl : id = 6 := by
    simp only [TState.barId,hx,Crews.number,Crews.six,pc,Option.bind_eq_bind,Option.bind_some] at hid
    exact (Option.some.inj hid).symm
  refine ⟨_,row,?_⟩
  rw [eq]
  refine .own (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) (List.mem_singleton.2 rfl)
    (List.mem_singleton.2 rfl) rfl

/-- The lane of a CTA that allocates. -/
def allocator (h : Host ℓ program a b c) (u : Fin ℓ.nctas) : Thread ℓ := (u,⟨0,by rw [Scheduler.threads h]; decide⟩)

include W O in
/-- **A load of the address follows its store.** -/
theorem Stored.loaded (pc : ((X).st j).pc = 818 ∨ ((X).st j).pc = 1087) {st : Nat} {x : Access Loc Empty .thread}
    (hq : G.ev q = .own t (t,j) st (.acc x)) (plain : G.tcgen05 q = false) (live : j < (runs t).length) :
    ∃ e, Stored v U e ∧ G.BasePath e q := by
  have ordinary {e : E} (stored : Stored v U e) : G.tcgen05 e = false := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ev⟩ := stored
    rw [Exec.tcgen05,ev]
  rcases pc with pc|pc
  · obtain ⟨i,lt,at_,go,_⟩ := Interval.source (X) second (by rw [v.start]; rfl) live.le (by omega) (by omega)
    have row := List.getElem?_eq_getElem (lt.trans live)
    obtain ⟨good,clean⟩ := O t i _ row (by rw [at_]; rfl)
    have site : program.body[((X).st i).pc]? = some (none,.barWarp (.imm full)) := by rw [at_]; exact Iterations.Mma.syncWarp
    obtain ⟨mt,eq,_⟩ := Rejoin.record (Flow.took site rfl good.fault good) (.inr (clean (by omega)))
    have warp := mma_warp v (by omega) (by omega) row (by rw [eq]; simp [syncEvs])
    obtain ⟨z,pos,hz⟩ := v.index.acquire hq lt row (q := 1) (by rw [eq]; rfl) rfl rfl
    obtain ⟨i',y,_,pc',live',_,hy,path⟩ := Rejoin.seen v.run v.index v.issued v.met v.admitted
      (by rw [Scheduler.threads h]) (s := allocator h t.1) (by rfl) (by rw [warp]; simp [allocator]) site pos
    obtain ⟨e,i0,st',x',stored,before,_,he⟩ := Stored.present v W O (t := allocator h t.1) rfl live' (by omega) (by omega)
    exact ⟨e,stored,(Exec.path_plain (v.index.part.events.order he hy (.inl before)) (.inl (ordinary stored)) (by rw [Exec.tcgen05,hy])).trans
      (path.trans (Exec.path_plain (v.index.part.events.order hz hq (.inl lt)) (.inl (by rw [Exec.tcgen05,hz])) plain))⟩
  obtain ⟨i,lt,at_,go,_⟩ := Interval.source (X) third (by rw [v.start]; rfl) live.le (by omega) (by omega)
  have row := List.getElem?_eq_getElem (lt.trans live)
  obtain ⟨good,clean⟩ := O t i _ row (by rw [at_]; rfl)
  have wait := waited_six v row at_ good (clean (by omega))
  have C : Crew runs U (Crews.name true) (Crews.seats t.1 true) 160 := Crews.crew v t.1 true
  obtain ⟨r',u,row',shape⟩ := C.arrive (C.only wait)
  cases row.symm.trans row'
  obtain ⟨y,hy⟩ := C.wait wait row shape
  obtain ⟨w,pos,hw⟩ := v.index.acquire hq lt row hy rfl rfl
  obtain ⟨a',i',hit,_,posA,path⟩ := passes v.index C v.admitted
    (fun s hs => congrArg _ (Crews.mem_seats.mp hs).1) (t := allocator h t.1)
    (Crews.mem_seats.mpr ⟨rfl,by simp [Crews.uses,allocator]⟩) wait rfl pos
  obtain ⟨u',ha⟩ := arrived v.index C hit posA
  obtain ⟨r'',row'',touch⟩ := hit
  have live' := (List.getElem?_eq_some_iff.mp row'').1
  have at6 : ((v.run (allocator h t.1)).st i').pc = 817 := by
    obtain ⟨_,_,mem,_,_,_,rfl,_⟩ := Crews.touched v row'' touch
    rcases Crews.role v row'' (by simp [syncEvs]) mem with ⟨z,_⟩|⟨_,bad⟩
    · exact z
    simp [allocator] at bad
  obtain ⟨e,i0,st',x',stored,before,_,he⟩ := Stored.present v W O (t := allocator h t.1) rfl live' (by omega) (by omega)
  exact ⟨e,stored,(Exec.path_plain (v.index.part.events.order he ha (.inl before)) (.inl (ordinary stored)) (by rw [Exec.tcgen05,ha]; rfl)).trans
    (path.trans (Exec.path_plain (v.index.part.events.order hw hq (.inl lt)) (.inl (by rw [Exec.tcgen05,hw])) plain))⟩

theorem load_record {e : Env Nat Loc} {s z : State} {r : StepOut Loc} {d addr : Nat} {x : Src Nat} {ls : List Loc}
    (run : Took e s (.ld .weak (.sp .shared) 4 [d] x) r z) (hx : s.val e x = some addr)
    (space : e.bytes (.sp .shared) 4 4 addr = some ls) :
    ∃ y n, Loaded 4 y n ∧ r = ⟨[[.acc ⟨ls,.read .weak .ret y⟩]],[]⟩ ∧ z.regs d = some n ∧ z.pc = s.pc+1 := by
  obtain ⟨cs,step⟩ := run
  have el : e.elems (.sp .shared) 4 1 addr = some [ls] := by
    unfold Env.bytes at space
    unfold Env.elems
    simp only [List.range_one,List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.add_zero,Nat.mul_one]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at space ⊢
    obtain ⟨x,hx,ys⟩ := space
    refine ⟨x,hx,ls,ys,?_⟩
    simp
  simp only [Instr.step,loadStep,hx,Option.bind_eq_bind,Option.bind_some,List.length_singleton,el,
    Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,⟨len,ok⟩,rfl,rfl⟩ := step
  obtain ⟨⟨y,n⟩,rfl⟩ := List.length_eq_one_iff.mp len
  exact ⟨y,n,ok _ (List.mem_singleton_self _),rfl,by simp [TState.set,TState.adv],rfl⟩

include W O in
/-- **A load of the address returns 0.** -/
theorem read_zero (pc : ((X).st j).pc = 818 ∨ ((X).st j).pc = 1087) {st : Nat} {y : Val}
    (hq : G.ev q = .own t (t,j) st (.acc ⟨bytes U 384 4,.read .weak .ret y⟩)) (live : j < (runs t).length) : y = .num 0 := by
  obtain ⟨e,stored,path⟩ := Stored.loaded v W O pc hq (by rw [Exec.tcgen05,hq]) live
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩ := id stored
  have fp : G.fp e = G.fp q := by rw [Exec.fp,Exec.fp,he,hq]; rfl
  have wv : G.wv e = .num 0 := by simp [Exec.wv,Exec.acc?,he,Op.mapR]
  have rv : G.rv q = y := by simp [Exec.rv,Exec.acc?,hq,Op.mapR,Op.rv?]
  have reads : G.Reads q := by rw [Exec.Reads,Exec.acc?,hq]; rfl
  have writes : G.Writes e := by rw [Exec.Writes,Exec.acc?,he]; rfl
  have ne : e ≠ q := by rintro rfl; cases he.symm.trans hq
  have cause := v.admitted.base_cause path (Exec.proxy_own he) (Exec.proxy_own hq)
  rw [← rv,← wv]
  refine v.admitted.rv_eq reads (fun l hl => ?_) fp (.inr ⟨0,8,wv,fun l hl => ?_,by positivity⟩)
  · obtain ⟨w,rf⟩ := v.admitted.wf.rf_total q l reads hl
    obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
    have atE : G.In e l := by rw [Exec.In,fp]; exact hl
    by_cases init : G.IsInit w
    · exact (v.admitted.no_read_init rf (by simp [Exec.IsNc,hq]) init writes atE (by simp [Exec.IsInit,he]) ne cause).elim
    have mem : l ∈ bytes U 384 4 := by rw [Exec.In,Exec.fp,hq] at hl; exact hl
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp mem
    have same := Stored.cover v W (u := t.1) wr init (List.mem_range.mp hn) atW
    rwa [same.unique v stored] at rf
  rw [Exec.fp,hq] at hl
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
  rw [v.index.part.events.space]; rfl

include W O in
theorem loaded_zero {d : Nat} (pc : ((X).st j).pc = 818 ∨ ((X).st j).pc = 1087)
    (site : program.body[((X).st j).pc]? = some (none,.ld .weak (.sp .shared) 4 [d] (.shared 1408))) (live : j < (runs t).length)
    (seen : ∀ ev, ownAt runs t j 0 0 = some ev → ∃ e, v.name e = .own t j 0 0) : ((X).st (j+1)).regs d = some 0 := by
  have row := List.getElem?_eq_getElem live
  obtain ⟨good,_⟩ := O t j _ row (by rcases pc with pc|pc <;> rw [pc] <;> rfl)
  have addr : ((X).st j).val Eₜ (.shared 1408) = some (base (ℓ.clusters.rank U) 384) := rfl
  obtain ⟨y,n,load,eq,reg,_⟩ := load_record (Flow.took site rfl good.fault good) addr (space h)
  have at_ : ownAt runs t j 0 0 = some (.acc ⟨bytes U 384 4,.read .weak .ret y⟩) := by rw [ownAt,row,eq]; rfl
  obtain ⟨q,pos⟩ := seen _ at_
  have hq := v.index.own pos row (by simpa [ownAt,row] using at_)
  obtain rfl := read_zero v W O pc hq live
  rw [reg,show n = 0 from load]

include W O in
/-- **The two registers that hold the address hold 0** wherever they are read, in a view that keeps its loads. -/
theorem handles (seen : ∀ (t : Thread ℓ) j, ((v.run t).st j).pc = 818 ∨ ((v.run t).st j).pc = 1087 →
      ∀ ev, ownAt runs t j 0 0 = some ev → ∃ e, v.name e = .own t j 0 0) (live : k ≤ (runs t).length) :
    (818 < ((X).st k).pc → ((X).st k).pc ≤ 1081 → ((X).st k).regs 683 = some 0) ∧
    (1087 < ((X).st k).pc → ((X).st k).pc ≤ 1852 → ((X).st k).regs 908 = some 0) := by
  constructor <;> intro lo hi
  · obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (X) keptM (by rw [v.start]; rfl) live lo hi
    rw [keep _ List.mem_cons_self]
    exact loaded_zero v W O (.inl pc) (pc ▸ loadM) (lt.trans_le live) (seen t j (.inl pc))
  obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (X) keptE (by rw [v.start]; rfl) live lo hi
  rw [keep _ List.mem_cons_self]
  exact loaded_zero v W O (.inr pc) (pc ▸ loadE) (lt.trans_le live) (seen t j (.inr pc))

end Lachesis.Gemm.Grant
