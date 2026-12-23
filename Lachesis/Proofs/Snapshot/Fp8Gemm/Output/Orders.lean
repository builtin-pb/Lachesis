import Proofs.Snapshot.Fp8Gemm.Named.Order
import Proofs.Snapshot.Fp8Gemm.Output.Turns
import Proofs.Snapshot.Fp8Gemm.Output.Accesses

/-! # Orders between the epilogue's accesses

Number a thread's records by its uses of barrier 1. An access of one use reaches the accesses of every later use, in any
thread of the epilogue: directly if a thread performs both, through the storing thread's proxy fence if a copy reads
what was stored, and through the copy's group wait and a later such fence if a store follows the copy. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Named Traffic

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

/-- The other warps skip every copy. -/
def rests : Chart where
  choice p := if [1492,1602,1713,1830].contains p then some true else none
  live p := !((1493 ≤ p && p ≤ 1497) || (1603 ≤ p && p ≤ 1608) || (1714 ≤ p && p ≤ 1719) || (1831 ≤ p && p ≤ 1836))
  mark _ := false
  lap := 1852
  gain := 0
  height _ := 0

theorem rests_ok : rests.check program.body = true := by by_reduction

/-- Straight pieces, from the store or fence to the barrier. -/
theorem pieces : [(1347,3),(1484,7),(1594,7),(1705,7),(1822,7)].all (fun p => descends program.body p.1 p.2) = true := by
  by_reduction

/-- The first store of a strip, seven lines above the meeting that hands the strip to its copy. -/
theorem sites_of : ∀ vec : Bool, ∀ s < 4, ∀ c < 4, storePC s + 7 ∈ meets ∧ stage vec (storePC s + c) = stage vec (storePC s + 7) ∧
    stage vec (storePC s + 7) = 2*s + vec.toNat ∧ stage vec (shipPC s) = 2*s + vec.toNat + 1 ∧ passed commits (shipPC s) = s := by
  intro vec s hs c hc
  interval_cases s <;> interval_cases c <;> cases vec <;> decide

/-- The nine meetings are told apart by their stage. -/
theorem stages : ∀ vec : Bool, ∀ p ∈ meets, stage vec p < uses vec ∧ ((vec = false ∧ p = 1350) ∨
    ∀ q ∈ meets, stage vec p = stage vec q → (vec = false ∧ q = 1350) ∨ p = q) := by decide

/-- Commits before a meeting, from its stage. -/
theorem commits_by : ∀ vec : Bool, ∀ p ∈ meets, passed commits p = (stage vec p + 1 - vec.toNat)/2 := by decide

theorem commit_sites : ∀ p ∈ commits, p ∉ meets ∧ p+1 ∉ meets ∧ ∀ s < 4, shipPC s ≠ p := by
  intro p hp
  refine ⟨by revert p; decide,by revert p; decide,fun s hs => ?_⟩
  interval_cases s <;> revert p <;> decide

theorem fences : [1488,1598,1709,1826].all (fun p => program.body[p]? == some (none,.fence (.proxy (.sp .shared)))) = true := by
  by_reduction

theorem group_sites : commits.all (fun p => program.body[p]? == some (none,.groupCommit true) &&
    program.body[p+1]? == some (none,.asyncWait (.groupRead 1))) = true := by by_reduction

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t t' : Thread ℓ} {i j k : Nat} {x y : E} {r : StepOut Loc}

/-- The execution is of whole runs of valid steps. -/
structure Whole (v : View h runs G) : Prop where
  total : Total (ℓ.prog program) runs v.name
  real : ∀ t, (v.run t).Sound
  sch : (ℓ.prog program).Scheduled runs

/-- Its workers, with each cluster's elections. -/
theorem Whole.team (w : Whole v) : ∃ win, ∀ u, Iterations.Workers v u win :=
  Iterations.Workers.issued v (Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements) w.sch w.total

variable (w : Whole v)
/-- How often a thread has used barrier 1 before a record. -/
noncomputable abbrev used (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (k : Nat) : Nat := turn runs t.1 (Crews.name false) t k
local notation "T" => used runs

theorem role {p : Nat} (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) (at_ : ((v.run t).st k).pc = p)
    (lo : 1081 < p) (hi : p < 1853) : 4 ≤ t.2.val/32 := by
  obtain ⟨_,s⟩ := (v.log t).chose
  obtain ⟨_,left,right⟩ := s.range (by omega) (by omega) row ne
  rw [at_] at left right
  revert left right
  unfold job
  split_ifs <;> simp only [Job.beginAt,Job.finish,Reader.sites] <;> intro left right <;> omega

theorem member (four : 4 ≤ t.2.val/32) : t ∈ Crews.seats t.1 false :=
  Crews.mem_seats.mpr ⟨rfl,by simp [Crews.uses,four]⟩

variable (v) in
include v in
theorem listens (four : 4 ≤ t.2.val/32) (hit : Hit runs t.1 (Crews.name false) t k) :
    Waits runs t.1 (Crews.name false) t k := by
  refine (Crews.waiting v).mpr ⟨hit,fun pc => ?_⟩
  obtain ⟨r,row,touch⟩ := hit
  obtain ⟨_,_,mem,_,_,_,rfl,_⟩ := Crews.touched v row touch
  rcases Crews.role v row (by simp [syncEvs]) mem with ⟨_,z⟩|⟨no,_⟩
  · omega
  exact no pc

include w

theorem Whole.event {k m : Nat} {ev : Ev Loc} (at_ : ownAt runs t i k m = some ev) :
    ∃ e, v.name e = .own t i k m ∧ G.ev e = .own t (t,i) k ev := by
  obtain ⟨e,he⟩ := w.total (.own t i k m) (by simp [Prog.evAt,at_])
  exact ⟨e,he,Prog.ev_own v.index.atName he at_⟩

theorem Whole.turned (lt : k < (runs t).length) : (visits (vec ℓ)).live ((v.run t).st k).pc = true ∧
    T t k = uses (vec ℓ) * laps v t k + stage (vec ℓ) ((v.run t).st k).pc :=
  Output.turned v w.real (fun t => v.shown w.total t 20) lt

omit w in
variable (v) in
/-- A use of the barrier and where it is. -/
theorem meeting (hit : Hit runs t.1 (Crews.name false) t k) :
    k < (runs t).length ∧ ((v.run t).st k).pc ∈ meets := by
  have lt := lt_length hit.choose_spec.1
  refine ⟨lt,?_⟩
  obtain ⟨r,row,touch⟩ := hit
  obtain ⟨_,no,mem,_⟩ := Crews.touched v row touch
  revert no mem
  simp only [Crews.table,Crews.six,meets,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  omega

omit w in
/-- What a use of `t'` waited for: the arrival of any thread of the epilogue at the same use. -/
theorem partner (four : 4 ≤ t.2.val/32) (four' : 4 ≤ t'.2.val/32) (same : t.1 = t'.1) {ev : Ev Loc} {m : Nat}
    (hy : G.ev y = .own t' (t',j) k ev) (lt : m < T t' j) :
    ∃ e q i, Hit runs t.1 (Crews.name false) t i ∧ T t i = m ∧ v.name e = .own t i 2 0 ∧
      G.BasePath e q ∧ G.po q y ∧ G.tcgen05 e = false ∧ G.tcgen05 q = false ∧ ∃ u, G.ev e = .own t (t,i) 2 (arrival (.bar t.1 (Crews.name false)) 128 u) := by
  have C : Crew runs t.1 (Crews.name false) (Crews.seats t.1 false) 128 := Crews.crew v t.1 false
  have one : ∀ s ∈ Crews.seats t.1 false, s.1.val = t.1.val := fun s hs => congrArg _ (Crews.mem_seats.mp hs).1
  simp only [used,← same] at lt
  obtain ⟨j',before,hit,eq⟩ := turn_prior lt
  have waits : Waits runs t.1 (Crews.name false) t' j' := by
    rw [same] at hit ⊢; exact listens v four' hit
  obtain ⟨r,u,row,shape⟩ := C.arrive hit
  obtain ⟨val,hv⟩ := C.wait waits row shape
  obtain ⟨q,pos,hq⟩ := v.index.acquire hy before row hv rfl rfl
  obtain ⟨e,i,hi,eq',posE,path⟩ := passes v.index C v.admitted one (member four) waits eq pos
  obtain ⟨z,he⟩ := arrived v.index C hi posE
  exact ⟨e,q,i,hi,eq',posE,path,v.index.part.events.order hq hy (.inl before),by rw [Exec.tcgen05,he]; rfl,
    by rw [Exec.tcgen05,hq],z,he⟩

omit w in
/-- An access of an earlier use precedes a later use's arrival in its thread. -/
theorem earlier (quiet : ¬Hit runs t.1 (Crews.name false) t i) (hit : Hit runs t.1 (Crews.name false) t k)
    (le : T t i ≤ T t k) : i < k := by
  rcases Nat.lt_trichotomy i k with lt|eq|gt
  · exact lt
  · exact (quiet (eq ▸ hit)).elim
  have := turn_lt hit gt
  unfold used at le
  omega

omit w in
variable (v) in
include v in
/-- Both accesses are a thread's. -/
theorem direct (four : 4 ≤ t.2.val/32) (four' : 4 ≤ t'.2.val/32) (same : t.1 = t'.1) {p q : Ev Loc} {k k' : Nat}
    (hx : G.ev x = .own t (t,i) k p) (hy : G.ev y = .own t' (t',j) k' q) (quiet : ¬Hit runs t.1 (Crews.name false) t i)
    (px : G.tcgen05 x = false) (py : G.tcgen05 y = false) (lt : T t i < T t' j) : G.BasePath x y := by
  obtain ⟨e,q,i',hit,eq,_,path,after,pe,pq,u,he⟩ := partner (v := v) four four' same hy lt
  have before := earlier quiet hit eq.ge
  exact (Exec.CausalPo.ordinary (v.index.part.events.order hx he (.inl before)) px pe).base.trans
    (path.trans (Exec.CausalPo.ordinary after pq py).base)

omit w in
theorem used_mono (le : i ≤ k) : T t i ≤ T t k := tally.mono _ le

omit w in
theorem level {vec : Bool} {m m' p q : Nat} (eq : uses vec * m + p = uses vec * m' + q) (hp : p < uses vec) (hq : q < uses vec) :
    m = m' ∧ p = q := by
  revert eq hp hq
  cases vec <;> simp only [uses,Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Records of equally many uses stand at the same stage of visits with the same number. -/
theorem Whole.same_stage (hi : i < (runs t).length) (hk : k < (runs t').length) (eq : T t i = T t' k)
    (small : stage (vec ℓ) ((v.run t).st i).pc < uses (vec ℓ)) (small' : stage (vec ℓ) ((v.run t').st k).pc < uses (vec ℓ)) :
    laps v t i = laps v t' k ∧ stage (vec ℓ) ((v.run t).st i).pc = stage (vec ℓ) ((v.run t').st k).pc :=
  level ((w.turned hi).2.symm.trans (eq.trans (w.turned hk).2)) small small'

/-- The meeting that ends a strip's stores, with the stores and the fence just above it. -/
theorem Whole.close (hit : Hit runs t.1 (Crews.name false) t k) {s : Nat} (hs : s < 4)
    (eq : stage (vec ℓ) ((v.run t).st k).pc = 2*s + (vec ℓ).toNat) (live : vec ℓ = false → ((v.run t).st k).pc ≠ 1350) :
    7 ≤ k ∧ ∀ m ≤ 7, ((v.run t).st (k-m)).pc = storePC s + 7 - m := by
  obtain ⟨lt,mem⟩ := meeting v hit
  obtain ⟨here,-,st,-⟩ := sites_of (vec ℓ) s hs 0 (by decide)
  have pc : ((v.run t).st k).pc = storePC s + 7 := by
    rcases (stages (vec ℓ) _ mem).2 with ⟨no,yes⟩|all
    · exact (live no yes).elim
    rcases all _ here (eq.trans st.symm) with ⟨_,bad⟩|same
    · exfalso; revert bad; clear eq st here; interval_cases s <;> decide
    exact same
  have ok : descends program.body (storePC s) 7 = true := by
    have all := List.all_eq_true.mp pieces
    interval_cases s
    · exact all (1484,7) (by decide)
    · exact all (1594,7) (by decide)
    · exact all (1705,7) (by decide)
    · exact all (1822,7) (by decide)
  have down := fun m (hm : m ≤ 7) => (v.run t).descend (by rw [v.start]; rfl) (w.real t) ok lt pc hm
  exact ⟨(down 7 le_rfl).1,fun m hm => (down m hm).2⟩

omit w in
variable (v) in
/-- No access site is one of the barrier's. -/
theorem not_hit (no : ((v.run t).st k).pc ∉ meets) : ¬Hit runs t.1 (Crews.name false) t k :=
  fun hit => no (meeting v hit).2

/-- A record of a line without a choice. -/
theorem Whole.record (lt : k < (runs t).length) {op : Instr Nat} (site : program.body[((v.run t).st k).pc]? = some (none,op)) :
    Took ((ℓ.prog program).env t) ((v.run t).st k) op (runs t)[k] ((v.run t).st (k+1)) := by
  have valid := w.real t (List.getElem?_eq_getElem lt)
  exact took site rfl valid.fault valid

/-- Every step of a complete run had its operands and no fault. -/
theorem Whole.ready (le : k ≤ (runs t).length) : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j) := fun j lt =>
  ⟨_,_,w.real t (List.getElem?_eq_getElem (by omega))⟩
theorem Whole.clean (lt : k < (runs t).length) : ∀ j ≤ k, ((v.run t).st j).fault = false := fun j le => (w.real t).clean _ (by omega)

/-- One arithmetic line. -/
theorem Whole.alu {op : AluOp} {d : Nat} {args : List (Src Nat)} {xs : List Nat} (lt : k < (runs t).length)
    (site : program.body[((v.run t).st k).pc]? = some (none,.alu op d args)) (vals : args.mapM (((v.run t).st k).val ((ℓ.prog program).env t)) = some xs)
    (arity : args.length = op.arity := by rfl) (det : op.unspec xs = none := by rfl) :
    ((v.run t).st (k+1)).regs d = some (op.apply xs) := by
  rw [((v.run t).step (List.getElem?_eq_getElem lt)).alu site ((w.real t).clean (v.run t) lt) (on := true) rfl vals arity det]
  simp [TState.adv,TState.set]

/-- A line leaves the registers it does not name. -/
theorem Whole.frame {g : Guard Nat} {o : Instr Nat} {d : Nat} (lt : k+1 < (runs t).length)
    (site : program.body[((v.run t).st k).pc]? = some (g,o)) (no : d ∉ Instr.dsts o) :
    ((v.run t).st (k+1)).regs d = ((v.run t).st k).regs d := by
  obtain ⟨_,_,_,line,facts⟩ := Warp.stepFacts (w.real t (List.getElem?_eq_getElem (show k < (runs t).length by omega)))
  cases site.symm.trans line
  exact facts.regs ((w.real t).clean (v.run t) lt) d no

omit w in
theorem outside {q n off : Nat} (st : StoreAt t.2 q off n) : q ∉ meets ∧ 1081 < q ∧ q < 1853 := by
  have := store_site st
  clear st
  revert this q
  decide

/-- At the meeting that ends a strip's stores, each thread has just issued the fence between the proxies, a fence of its CTA's
asynchronous accesses there. -/
theorem Whole.close_fence (hit : Hit runs t.1 (Crews.name false) t k) {s : Nat} (hs : s < 4)
    (eq : stage (vec ℓ) ((v.run t).st k).pc = 2*s + (vec ℓ).toNat) :
    7 ≤ k ∧ (∀ m ≤ 7, ((v.run t).st (k-m)).pc = storePC s + 7 - m) ∧ ∃ g, G.ev g = .own t (t,k-3) 0 (.fence (.proxy (.sp .shared))) ∧
      ∀ z, G.proxy z = .async → G.originCta z = t.1 → (∀ l, G.In z l → ∃ m, l = octet t.1 m) → G.ProxyFence g g z := by
  have lk := (meeting v hit).1
  have live : vec ℓ = false → ((v.run t).st k).pc ≠ 1350 := by
    intro no bad
    have := (w.turned lk).1
    rw [bad,no] at this
    revert this; decide
  obtain ⟨seven,down⟩ := w.close hit hs eq live
  have fence : program.body[((v.run t).st (k-3)).pc]? = some (none,.fence (.proxy (.sp .shared))) := by
    rw [down 3 (by omega)]
    have all := List.all_eq_true.mp fences
    clear * - all hs
    interval_cases s <;> exact beq_iff_eq.mp (all _ (by decide))
  obtain ⟨⟨⟩,step⟩ := w.record (t := t) (k := k-3) (by omega) fence
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨g,_,hg⟩ := w.event (t := t) (i := k-3) (k := 0) (m := 0) (ev := .fence (.proxy (.sp .shared)))
    (by simp [ownAt,List.getElem?_eq_getElem (show k-3 < (runs t).length by omega),← step.1])
  have upTo := v.index.part.events
  have ⟨_,_,_,_,_,_,_,sp,ho,_⟩ := upTo
  refine ⟨seven,down,g,hg,fun z asy org inside => ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr ((upTo.own_cta hg).trans org.symm)),?_⟩⟩
  rw [hg]
  refine ⟨rfl,asy,fun l hl => ?_⟩
  obtain ⟨m,rfl⟩ := inside l hl
  rw [upTo.own_cta hg,ho,sp]
  exact ⟨rfl,fun _ => rfl⟩

/-- **A stored strip reaches its copy.** -/
theorem Whole.before_copy {q off n s : Nat} (hx : Stored v x t i q off n) (hy : Shipping v y t' j s) (same : t.1 = t'.1)
    (four : 4 ≤ t.2.val/32) (four' : 4 ≤ t'.2.val/32) {cl : Nat} (hc : cl < 4) (hq : q = storePC s + cl)
    (inside : ∀ l, G.In x l → ∃ m, l = octet t.1 m) (lt : T t i < T t' j) : G.Cause x y := by
  obtain ⟨fp,val,ex⟩ := hx.ev
  obtain ⟨f,ls,val',ey,ef,strip'⟩ := hy.ev
  have pc := hx.pc
  have quiet := not_hit v (t := t) (k := i) (by rw [pc]; exact (outside hx.site).1)
  obtain ⟨e,q',k,hit,eq,_,path,after,pe,pq,u,he⟩ := partner (v := v) four four' same ef lt
  have facts := sites_of (vec ℓ) s hy.small cl hc
  have lk := (meeting v hit).1
  have small : stage (vec ℓ) ((v.run t).st i).pc < uses (vec ℓ) := by
    rw [pc,hq,facts.2.1]; exact (stages (vec ℓ) _ facts.1).1
  have st := (w.same_stage hx.live lk eq.symm small (stages (vec ℓ) _ (meeting v hit).2).1).2
  rw [pc,hq,facts.2.1,facts.2.2.1] at st
  obtain ⟨seven,down,g,hg,covers⟩ := w.close_fence hit hy.small st.symm
  have before := earlier quiet hit eq.ge
  have above : i < k-3 := by
    by_contra! ge
    have := down (k-i) (by omega)
    rw [show k-(k-i) = i by omega,pc,hq] at this
    omega
  have upTo := v.index.part.events
  have tail : G.BasePath g f := (Exec.CausalPo.ordinary (upTo.order hg he (.inl (by omega)))
    (by rw [Exec.tcgen05,hg]) pe).base.trans (path.trans (Exec.CausalPo.ordinary after pq
      (by rw [Exec.tcgen05,ef]; rfl)).base)
  have crosses : G.BasePath x g := (Exec.CausalPo.ordinary (upTo.order ex hg (.inl above))
    (by rw [Exec.tcgen05,ex]) (by rw [Exec.tcgen05,hg])).base
  have ⟨_,_,_,_,_,_,_,sp,_⟩ := upTo
  have px : G.proxy x = .generic := by simp [Exec.proxy,ex]
  have py : G.proxy y = .async := by
    refine Exec.proxy_async ey rfl (c := .bulkGroup) (by simp [Exec.asyncOp,ef]) rfl ?_
    intro l hl
    obtain ⟨m,rfl,_⟩ := strip' l hl
    rw [sp]; exact (by decide : Space.shared ≠ .tmem)
  have ne : G.proxy x ≠ G.proxy y := by rw [px,py]; decide
  refine .inl (.cross (fun e => ne (e ▸ rfl)) crosses.reach (.inl px) (.inr (covers y py (by rw [Exec.originCta,ey]; exact (upTo.own_cta ef).trans (congrArg Fin.val same.symm)) fun l hl => ?_))
    (tail.trans (Exec.IssueEdge.base ⟨by simp [Exec.obj,Exec.acc?,ey,Op.obj],by simp [Exec.issueOf,ey]⟩)))
  rw [Exec.In,Exec.fp,ey] at hl
  exact (strip' l hl).imp fun _ h => by rw [same]; exact h.1

/-- Only the epilogue's first warp ships. -/
theorem Whole.first {s : Nat} (hs : s < 4) (pc : ((v.run t).st j).pc = shipPC s) (live : j < (runs t).length) : t.2.val%128 < 32 := by
  by_contra ne
  have here := ((v.run t).charted (by rw [v.start]; rfl) (w.real t) rests rests_ok (fun k lt g q b' site on _ => by
    have use {q' p z d r dest : Nat} {c : Cmp} (mem : (q',p,(c,z,false),0,d,r,dest) ∈ lanes) (at_ : ((v.run t).st k).pc = p)
        (low : r = 926 ∧ 1105 < q' ∧ q' < 1853) (out : ((AluOp.setp c z false).apply [t.2.val%128/32*32,0] != 0) = b') :
        g.eval ((ℓ.prog program).env t) ((v.run t).st k) = some b' := by
      obtain ⟨rfl,lo,hi⟩ := low
      exact out ▸ tested v (test_of (List.mem_append_right _ mem)).1 (test_of (List.mem_append_right _ mem)).2 lt.le at_
        (fun j hj e => lane v (hj.le.trans lt.le) (by omega) (by omega)) site
    have yes : ((AluOp.setp .ne 32 false).apply [t.2.val%128/32*32,0] != 0) = true :=
      (by decide : ∀ n < 128, ¬n < 32 → ((AluOp.setp .ne 32 false).apply [n/32*32,0] != 0) = true) _ (Nat.mod_lt _ (by decide)) ne
    simp only [rests,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at on
    split_ifs at on with one
    obtain rfl := Option.some.inj on
    rcases one with at_|at_|at_|at_
    · exact use (.head _) at_ (by decide) yes
    · exact use (.tail _ (.head _)) at_ (by decide) yes
    · exact use (.tail _ (.tail _ (.head _))) at_ (by decide) yes
    exact use (.tail _ (.tail _ (.tail _ (.head _)))) at_ (by decide) yes) live).1
  rw [pc] at here
  have small := hs
  revert here
  clear * - small
  interval_cases s <;> decide

/-- Two later groups' commits and the wait that follows the second, before a later meeting. -/
theorem Whole.waited (lt : k < (runs t).length) (meet : ((v.run t).st k).pc ∈ meets)
    (no : ((v.run t).st i).pc ∉ commits) (before : i < k)
    (two : tally (fun j => commits.contains ((v.run t).st j).pc) i + 2 ≤ tally (fun j => commits.contains ((v.run t).st j).pc) k)
    {p : Ev Loc} (hx : G.ev x = .own t (t,i) 0 p) :
    ∃ b m, m < k ∧ G.ev b = .own t (t,m) 0 (.asyncWait (.groupRead 1)) ∧ G.CommitsBetween true x b 2 ∧
      ∃ p ∈ commits, ((v.run t).st m).pc = p+1 := by
  have upTo := v.index.part.events
  have commit {m : Nat} (hm : m < k) (at_ : commits.contains ((v.run t).st m).pc = true) :
      ((v.run t).st (m+1)).pc = ((v.run t).st m).pc+1 ∧ m+1 < k ∧ ∃ e, G.ev e = .own t (t,m) 0 (.commitGroup true) ∧
        ∃ b, G.ev b = .own t (t,m+1) 0 (.asyncWait (.groupRead 1)) := by
    have mem : ((v.run t).st m).pc ∈ commits := by simpa using at_
    have both := List.all_eq_true.mp group_sites _ mem
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    obtain ⟨⟨⟩,step⟩ := w.record (t := t) (k := m) (by omega) both.1
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    have next : ((v.run t).st (m+1)).pc = ((v.run t).st m).pc+1 := by rw [← step.2]; rfl
    have apart : m+1 ≠ k := by rintro rfl; exact (commit_sites _ mem).2.1 (next ▸ meet)
    obtain ⟨e,_,he⟩ := w.event (t := t) (i := m) (k := 0) (m := 0) (ev := .commitGroup true)
      (by simp [ownAt,List.getElem?_eq_getElem (show m < (runs t).length by omega),← step.1])
    obtain ⟨⟨⟩,step'⟩ := w.record (t := t) (k := m+1) (by omega) (by rw [next]; exact both.2)
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step'
    obtain ⟨b,_,hb⟩ := w.event (t := t) (i := m+1) (k := 0) (m := 0) (ev := .asyncWait (.groupRead 1))
      (by simp [ownAt,List.getElem?_eq_getElem (show m+1 < (runs t).length by omega),← step'.1])
    exact ⟨next,by omega,e,he,b,hb⟩
  obtain ⟨m,hm,at_,num⟩ := tally.prior (hit := fun j => commits.contains ((v.run t).st j).pc) (n := tally (fun j => commits.contains ((v.run t).st j).pc) i) (i := k) (by omega)
  obtain ⟨m',hm',at_',num'⟩ := tally.prior (hit := fun j => commits.contains ((v.run t).st j).pc) (n := tally (fun j => commits.contains ((v.run t).st j).pc) i + 1) (i := k) (by omega)
  have le : i < m := by
    rcases Nat.lt_trichotomy i m with l|rfl|g
    · exact l
    · exact (no (by simpa using at_)).elim
    have := tally.strict (hit := fun j => commits.contains ((v.run t).st j).pc) at_ g
    omega
  have le' : m < m' := by
    by_contra! g
    have := tally.mono (fun j => commits.contains ((v.run t).st j).pc) g
    omega
  obtain ⟨_,_,e,he,_⟩ := commit hm at_
  obtain ⟨next,last,e',he',b,hb⟩ := commit hm' at_'
  exact ⟨b,m'+1,last,hb,⟨e,upTo.order hx he (.inl le),⟨_,_,_,he⟩,e',upTo.order he he' (.inl le'),⟨_,_,_,he'⟩,
    upTo.order he' hb (.inl (by omega))⟩,_,by simpa using at_',next⟩

/-- **A copy has read its strip before the strip is stored again.** Its group is complete two strips on, before the
fence that ends that strip's stores. -/
theorem Whole.after_copy {q off n s : Nat} (hx : Shipping v x t i s) (hy : Stored v y t' j q off n) (same : t.1 = t'.1)
    (four : 4 ≤ t.2.val/32) (four' : 4 ≤ t'.2.val/32) {cl : Nat} (hc : cl < 4) (hq : q = storePC s + cl)
    (lt : T t i < T t' j) : G.Cause x y := by
  obtain ⟨fp,val,ey⟩ := hy.ev
  obtain ⟨f,ls,val',ex,ef,strip'⟩ := hx.ev
  have facts := sites_of (vec ℓ) s hx.small cl hc
  have ti := (w.turned hx.live).2
  have tj := (w.turned hy.live).2
  rw [hx.pc,facts.2.2.2.1] at ti
  rw [hy.pc,hq,facts.2.1,facts.2.2.1] at tj
  -- the strip two on, and the meeting that ends its stores
  obtain ⟨s',L,hs',num,turn,after⟩ : ∃ s' L, s' < 4 ∧ 4*laps v t i + s + 2 ≤ 4*L + s' ∧ T t i + 3 ≤ uses (vec ℓ)*L + (2*s'+(vec ℓ).toNat) ∧
      uses (vec ℓ)*L + (2*s'+(vec ℓ).toNat) < T t' j := by
    have small := hx.small
    refine ⟨(s+2)%4,laps v t i + (s+2)/4,Nat.mod_lt _ (by decide),by omega,?_,?_⟩
    all_goals
      have : (s+2)/4 = if s < 2 then 0 else 1 := by split_ifs <;> omega
      have : (s+2)%4 = if s < 2 then s+2 else s-2 := by split_ifs <;> omega
      revert ti tj lt
      cases vec ℓ <;> simp only [uses,Bool.toNat_false,Bool.toNat_true] <;> split_ifs at * <;> omega
  obtain ⟨e,q',k,hit,eq,_,path,late,pe,pq,u,he⟩ := partner (v := v) four four' same ey after
  obtain ⟨lk,meet⟩ := meeting v hit
  obtain ⟨sameLap,st⟩ := level ((w.turned lk).2.symm.trans eq) (stages (vec ℓ) _ meet).1 (by
    clear * - hs'; cases vec ℓ <;> simp only [uses,Bool.toNat_false,Bool.toNat_true] <;> omega)
  have quiet := not_hit v (t := t) (k := i) (by
    rw [hx.pc]; have small := hx.small; clear * - small; interval_cases s <;> decide)
  have before := earlier quiet hit (by omega)
  obtain ⟨seven,down,g,hg,covers⟩ := w.close_fence hit hs' st
  have first := w.first hx.small hx.pc hx.live
  obtain ⟨b,m,hm,hb,group,p,hp,wait⟩ := w.waited lk meet (by
    rw [hx.pc]; exact fun bad => (commit_sites _ bad).2.2 s hx.small rfl) before (by
      rw [shipped v w.real first hx.live,shipped v w.real first lk,hx.pc,facts.2.2.2.2,commits_by (vec ℓ) _ meet,sameLap,st]
      omega) ef
  have above : m < k-3 := by
    by_contra! ge
    have here := down (k-m) (by omega)
    rw [show k-(k-m) = m by omega,wait] at here
    have : k-m ≤ 3 := by omega
    revert here hp
    generalize k-m = d at this
    clear * - this hs'
    interval_cases s' <;> interval_cases d <;> revert p <;> decide
  have upTo := v.index.part.events
  have ⟨_,_,_,_,_,_,_,sp,_⟩ := upTo
  have issued : G.Issued x f .bulkGroup := ⟨by simp [Exec.issueOf,ex],by simp [Exec.asyncOp,ef]⟩
  have px : G.proxy x = .async := by
    refine Exec.proxy_async ex rfl issued.2 rfl ?_
    intro l hl
    obtain ⟨m,rfl,_⟩ := strip' l hl
    rw [sp]; exact (by decide : Space.shared ≠ .tmem)
  have py : G.proxy y = .generic := by simp [Exec.proxy,ey]
  have ne : G.proxy x ≠ G.proxy y := by rw [px,py]; decide
  have done : G.CompletedBy x b := ⟨Exec.obj_unit ex,.inr ⟨f,.bulkGroup,issued,
    by simp [Exec.TrackedByArm,hb,group,Exec.operand?,Exec.acc?,ex,Op.operand?]⟩⟩
  have toFence : G.BasePath b g := (Exec.CausalPo.ordinary (upTo.order hb hg (.inl above)) (by rw [Exec.tcgen05,hb]) (by rw [Exec.tcgen05,hg])).base
  have tail : G.BasePath g y := (Exec.CausalPo.ordinary (upTo.order hg he (.inl (by omega))) (by rw [Exec.tcgen05,hg]) pe).base.trans
    (path.trans (Exec.CausalPo.ordinary late pq (by rw [Exec.tcgen05,ey])).base)
  refine .inl (.cross (fun e => ne (e ▸ rfl)) (done.reach.path toFence)
    (.inr (.inl (covers x px (by rw [Exec.originCta,ex]; exact upTo.own_cta ef) fun l hl => ?_))) (.inl py) tail)
  rw [Exec.In,Exec.fp,ex] at hl
  exact (strip' l hl).imp fun _ h => h.1

end
end Lachesis.Gemm.Output
