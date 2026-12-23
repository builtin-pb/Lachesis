import Proofs.Snapshot.Fp8Gemm.Grant.Hand
import Proofs.Snapshot.Fp8Gemm.Named.Order
import Proofs.Snapshot.Fp8Gemm.Crews

/-! # The allocation's address is 0

Every byte the address is read from was written by the allocation of the reader's own CTA, whose lane waited, or read a
byte handed over by a lane that waited, for 512 free columns out of 512. -/
namespace Lachesis.Gemm.Grant
open Front Project Flow Prog

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {i j k : Nat} {r : StepOut Loc} {e : E}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "U" => Fin.val (Prod.fst t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

/-- The tensor instructions of the program, by site. -/
inductive Kind (p : Nat) : Instr Nat → Prop
  | grant : p = 813 → Kind p (.alloc (.disp 679 32 0) (.reg 680))
  | yield : p = 1026 → Kind p .relinquish
  | free : p = 1080 → Kind p (.dealloc (.reg 683) (.reg 904))
  | multiply {a b i en : Nat} {ms : List (Src Nat)} : p ∈ [928,947,966,985] →
      Kind p (.mma .f8f6f4 (.reg 742) 0 (.reg a) none (.reg b) (.reg i) ms none (.reg en))
  | load {ds : List Nat} {x : Nat} : p ∈ [1403,1513,1624,1735] → ds.length = 32 →
      Kind p (.tcLd .s32x32b false ds (.reg x) 0 0)

def kind (p : Nat) : Flow.Line → Bool
  | (none,.alloc (.disp 679 32 0) (.reg 680)) => p == 813
  | (none,.relinquish) => p == 1026
  | (none,.dealloc (.reg 683) (.reg 904)) => p == 1080
  | (none,.mma .f8f6f4 (.reg 742) 0 (.reg _) none (.reg _) (.reg _) _ none (.reg _)) => [928,947,966,985].contains p
  | (none,.tcLd .s32x32b false ds (.reg _) 0 0) => [1403,1513,1624,1735].contains p && ds.length == 32
  | _ => false

theorem kind.holds {p : Nat} {g : Guard Nat} {o : Instr Nat} (h : kind p (g,o)) : g = none ∧ Kind p o := by
  unfold kind at h
  split at h <;> rename_i eq <;> first | contradiction | cases eq
  · exact ⟨rfl,.grant (by simpa using h)⟩
  · exact ⟨rfl,.yield (by simpa using h)⟩
  · exact ⟨rfl,.free (by simpa using h)⟩
  · exact ⟨rfl,.multiply (by simpa using h)⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨rfl,.load (by simpa using h.1) h.2⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem sites : program.body.zipIdx.all (fun (l,p) => Tensor.away l.2 || kind p l) = true := by by_reduction

/-- A record with an event was made by its line. -/
theorem taken (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) {g : Guard Nat} {o : Instr Nat}
    (site : program.body[((X).st k).pc]? = some (g,o)) : Took Eₜ ((X).st k) o r ((X).st (k+1)) := by
  rcases (X).step row with valid|⟨_,empty,_⟩
  · unfold Valid at valid
    rw [show (Eₜ).code[((X).st k).pc]? = some (g,o) from site] at valid
    rcases post_of_step valid with ok|⟨_,empty,_⟩
    · exact ok.2
    exact (ne empty).elim
  exact (ne empty).elim

/-- A location of Tensor Memory's is touched at a tensor site. -/
theorem located {l : Loc} (held : Tensor.held l) {w : Bool} (row : (runs t)[k]? = some r) (hit : Touch r l w) :
    ∃ o, program.body[((X).st k).pc]? = some (none,o) ∧ Kind ((X).st k).pc o ∧ Took Eₜ ((X).st k) o r ((X).st (k+1)) := by
  obtain ⟨g,o,site,_,run⟩ := hit.issued ((X).step row)
  have spec := List.all_eq_true.mp sites ((g,o),((X).st k).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  change (Tensor.away o || kind _ _) = true at spec
  rw [Tensor.only held hit run,Bool.false_or] at spec
  obtain ⟨rfl,which⟩ := kind.holds spec
  exact ⟨o,site,which,run⟩

include h in
/-- Lane 0 performs its warp's allocator operations. -/
theorem leads : (Eₜ).leads = decide (t.2.val % 32 = 0) := by
  have full : ∀ q : Fin 32, (Eₜ).lanes.testBit q.val := by
    have size : (Eₜ).peers = 32 := Warp.peers (by rw [Scheduler.threads h]) t
    unfold Env.peers at size
    intro q
    exact List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist
      (by rw [size,List.length_finRange])) q (List.mem_finRange q)
  unfold Env.leads
  rw [show (List.finRange 32).find? (fun q => (Eₜ).lanes.testBit q.val) = some 0 by
    rw [List.finRange_succ]; exact List.find?_cons_of_pos (by exact full 0)]
  simp only [Option.some.injEq,Fin.ext_iff]
  change decide (0 = t.2.val % 32) = _
  simp only [eq_comm]

/-- The allocation's record, wherever it was made. -/
theorem granted (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) (pc : ((X).st k).pc = 813) :
    ((∃ i, r = ⟨[[meetEv Eₜ ((X).st k) (Nat.pair 512 (base R 384)) i]],[]⟩) ∧ (X).st (k+1) = {(X).st k with fault := true}) ∨
    ∃ mt mid w, (if t.2.val % 32 = 0 then Given R U (mate ℓ U) ((Eₜ).meet ((X).st k).meets) mid else mid = []) ∧
      r = ⟨syncEvs Eₜ ((X).st k) (Nat.pair 512 (base R 384)) false mt ++ (mid ++ [last ((Eₜ).meet ((X).st k).meets) w]),[]⟩ ∧
      (X).st (k+1) = {(X).st k with meets := ((X).st k).meets+1}.adv := by
  have live : k < (runs t).length := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨ha,hn⟩ := Iterations.Mma.grantArgs v live.le pc
  have run := taken v row ne (by rw [pc]; exact Iterations.Mma.grant)
  have key := (paired h (t := t)).record ha hn (space h) run
  simpa only [leads (h := h),decide_eq_true_eq] using key

/-- The view keeps every event of each allocation it shows. A complete execution does; in a stall this says that no
allocation is what blocks. -/
def Whole (v : View h runs G) : Prop := ∀ (t : Thread ℓ) k, ((v.run t).st k).pc = 813 →
  ∀ {st j ev}, ownAt runs t k st j = some ev → ∃ e, v.name e = .own t k st j

theorem fits_zero {v : Val} {b : Nat} (fit : v.fits b 16) (room : (Cond.room 16).eval v = some true) : b = 0 := by
  cases v <;> simp [Cond.eval] at room
  simp only [Val.fits,TmemState.fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
  have cap : b+16 ≤ 16 := fit.1.2
  omega

/-- The grant with its base known. -/
inductive Clean (r u m : Nat) (l : Loc) : List (List (Ev Loc)) → Prop
  | even {v pv x w : Val} (lead : r % 2 = 0) (more : List (List (Ev Loc))) (tail : more = [] ∨ more = [look u .eq 0]) :
      Clean r u m l ([room u 0 v,room m 0 pv,take (cells u ++ cells m) 0 x,look u .eq 0,put u 1,save u 0] ++ more ++
        [done l w])
  | odd {w : Val} (lead : r % 2 = 1) : Clean r u m l [look m .ne 1,save u 0,put m 0,done l w]

/-- An event of a record without units is one of its stages'. -/
theorem staged (row : (runs t)[k]? = some r) (alone : r.unit = []) (pos : (v.name e).record = some (t,k)) :
    ∃ st j x, (r.own[st]?).bind (·[j]?) = some x ∧ v.name e = .own t k st j ∧ G.ev e = .own t (t,k) st x := by
  cases hn : v.name e with
  | init l => rw [hn] at pos; cases pos
  | unit t' i' st j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    obtain ⟨_,_,mem,_⟩ := v.index.unitAt hn row
    rw [alone] at mem
    simp at mem
  | own t' i' st j =>
    rw [hn] at pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    have read := v.index.atName e
    rw [hn] at read
    simp only [Prog.evAt,ownAt,row,Option.bind_some,Option.map_eq_some_iff] at read
    obtain ⟨x,hx,_⟩ := read
    exact ⟨st,j,x,hx,rfl,v.index.own hn row hx⟩

/-- The MMA role's lines are warp 0's. -/
theorem mma_warp (lo : 810 ≤ ((X).st k).pc) (hi : ((X).st k).pc ≤ 1081) (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) :
    t.2.val/32 = 0 := by
  obtain ⟨_,s⟩ := (v.log t).chose
  obtain ⟨_,left,right⟩ := s.range (by omega) (by omega) row ne
  revert left right
  unfold job
  split_ifs <;> simp only [Job.beginAt,Job.finish,Reader.sites] <;> intro left right <;> omega

/-- **What an event of the allocation holds**, but at the rendezvous: it is a stage of the performing lane's record, and
the base that lane chose fits what its own CTA's allocator showed. -/
theorem allocation {l : Loc} (row : (runs t)[k]? = some r) (pc : ((X).st k).pc = 813) (pos : (v.name e).record = some (t,k))
    (at_ : G.In e l) (apart : ∀ u w m, l ≠ .meet u w m) : ∃ b cs st x, t.2.val = 0 ∧ v.name e = .own t k st 0 ∧
      G.ev e = .own t (t,k) st x ∧ l ∈ x.fp ∧ Stage R U (mate ℓ U) b cs st x ∧ ((X).st (k+1)).pc = 814 ∧ k < (runs t).length ∧
      (R % 2 = 0 → ∃ y, ownAt runs t k 2 0 = some (.acc ⟨[.alloc U],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) y⟩) ∧
        y.fits b 16 ∧ (b = 0 → cs = cells U ++ cells (mate ℓ U))) ∧
      (R % 2 = 1 → ownAt runs t k 2 0 = some (.acc ⟨[.hand (mate ℓ U)],
        .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩) ∧ cs = cells U ++ cells (mate ℓ U)) := by
  have ne : r ≠ ⟨[],[]⟩ := by
    rintro rfl
    obtain ⟨_,_,_,hx,_⟩ := staged v row rfl pos
    simp at hx
  have flat (n : Nat) : l ≠ (Eₜ).meet n := by rw [Warp.env_meet]; exact fun eq => apart _ _ _ eq
  rcases granted v row ne pc with ⟨⟨i,rfl⟩,_⟩|⟨mt,mid,w,given,rfl,next⟩
  · obtain ⟨st,j,x,hx,_,ev⟩ := staged v row rfl pos
    have mem : l ∈ x.fp := by simpa [Exec.In,Exec.fp,ev] using at_
    rcases st with _|st <;> rcases j with _|j <;> simp [meetEv] at hx
    subst hx; exact (flat _ (by simpa [Ev.fp] using mem)).elim
  obtain ⟨st,j,x,hx,name,ev⟩ := staged v row rfl pos
  have mem : l ∈ x.fp := by simpa [Exec.In,Exec.fp,ev] using at_
  split at given
  swap
  · subst given
    rcases st with _|_|_|st <;> rcases j with _|_|j <;> simp [syncEvs,last,meetEv] at hx <;> subst hx <;>
      exact (flat _ (by simpa [Ev.fp] using mem)).elim
  obtain ⟨b,cs,own,odd,all⟩ := given.stage (l' := l)
  obtain ⟨rfl,stage⟩ := all flat (flat _) hx mem
  refine ⟨b,cs,st,x,?_,name,ev,mem,stage,by rw [next]; change ((X).st k).pc+1 = _; rw [pc],
    (List.getElem?_eq_some_iff.mp row).1,fun even => ?_,fun o => ⟨?_,(odd o).2⟩⟩
  · have := mma_warp v (by omega) (by omega) row ne; omega
  · obtain ⟨y,first,rest⟩ := own even
    obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil (show mid ≠ [] by rintro rfl; simp at first)
    obtain rfl := Option.some.inj first
    exact ⟨y,by rw [ownAt,row]; rfl,rest⟩
  have first := (odd o).1
  obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil (show mid ≠ [] by rintro rfl; simp at first)
  obtain rfl := Option.some.inj first
  rw [ownAt,row]; rfl

variable (W : Whole v)
include W

/-- Where all its events are kept, the leading lane's base is 0. -/
theorem base_zero {b : Nat} {y : Val} (pc : ((X).st k).pc = 813) (fit : y.fits b 16)
    (at_ : ownAt runs t k 2 0 = some (.acc ⟨[.alloc U],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) y⟩)) : b = 0 := by
  obtain ⟨e,pos⟩ := W t k pc at_
  obtain ⟨r,row,part⟩ := Option.bind_eq_some_iff.mp at_
  have ev := v.index.own pos row part
  have ans := v.admitted.waitsSatisfied e _ (by rw [Exec.acc?,ev]; rfl) rfl
  exact fits_zero fit (by simpa [Op.answers,Op.mapR] using ans)

/-- What is ever written in a pair's hand-over byte: 1 by the even CTA, 0 by the odd. -/
theorem hand_writes {u : Nat} (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (.hand u)) :
    ∃ t k st x, G.ev e = .own t (t,k) st (.acc ⟨[.hand u],.write (.strong .relaxed .cluster) x⟩) ∧ x ≤ 1 := by
  obtain ⟨t,k,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  obtain ⟨o,site,which,run⟩ := located v (l := .hand u) rfl row hit
  have no := Tensor.handed hit run
  have pc : ((v.run t).st k).pc = 813 := by cases which <;> first | contradiction | assumption
  obtain ⟨b,cs,st,x,_,_,ev,mem,stage,_,_,own,_⟩ := allocation v row pc pos at_ (by simp)
  have wrs : ∀ a, x = .acc a → a.op.writes = true := by
    rintro a rfl; simpa [Exec.Writes,ev,Exec.acc?,Warp.writes_mapR] using wr
  refine ⟨t,k,st,?_⟩
  cases stage with
  | take lead is =>
    obtain ⟨_,first,fit,whole⟩ := own lead
    rw [whole (base_zero v W pc fit first)] at is
    obtain rfl := List.mem_singleton.mp is
    simp [Ev.fp] at mem
  | give lead is =>
    obtain ⟨_,first,fit,_⟩ := own lead
    obtain rfl := base_zero v W pc fit first
    obtain rfl := List.mem_singleton.mp is
    simp [Ev.fp] at mem; subst mem; exact ⟨1,ev,le_rfl⟩
  | free _ is => obtain rfl := List.mem_singleton.mp is; simp [Ev.fp] at mem; subst mem; exact ⟨0,ev,by decide⟩
  | look _ is | ask _ is => obtain rfl := List.mem_singleton.mp is; cases wrs _ rfl
  | own _ is | peer _ is | save _ is | keep _ is =>
    obtain rfl := List.mem_singleton.mp is; simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at mem

/-- A one-byte read of the hand-over byte that does not see 0 sees 1. -/
theorem hand_read {u st n : Nat} {o : Strength Rd} {q : Use .thread} (ev : G.ev e = .own t (t,k) st (.acc ⟨[.hand u],.read o q (.num n)⟩))
    (pos : 0 < n) : n = 1 := by
  have reads : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have fp : G.fp e = [.hand u] := by rw [Exec.fp,ev]; rfl
  have val : G.rv e = .num n := by simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e (.hand u) reads (by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl)
  obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have ret := v.admitted.wf.rv_wf e reads
  rw [fp,val] at ret
  rcases ret with ⟨bad,_⟩|⟨⟨m,eq,small⟩,parts⟩
  · cases bad
  cases eq
  have byte : (G.space (.hand u)).bits = 8 := by rw [v.index.part.events.space]; rfl
  have small : n < 256 := by simpa [byte] using small
  have part := (parts w _ rf).2 0 0
  rw [byte] at part
  by_cases init : G.IsInit w
  · obtain ⟨l,z,hw⟩ := init
    obtain rfl : l = .hand u := by simpa [Exec.In,Exec.fp,hw,eq_comm] using atW
    have zero : z = .num 0 := by
      obtain ⟨y,hy⟩ := v.index.part.initial (.hand u)
      obtain rfl := v.index.part.events.init_unique hw hy
      exact (Event.init.inj (hw.symm.trans hy)).2
    have := part 0 rfl (by rw [Exec.fp,hw]; rfl) (by rw [Exec.wv,hw,zero]; rfl)
    simp only [Val.part,Option.some.injEq,bits] at this
    omega
  obtain ⟨t',k',st',x,hw,le⟩ := hand_writes v W wr init atW
  have := part (bits x 0 8) rfl (by rw [Exec.fp,hw]; rfl) (by simp [Exec.wv,Exec.acc?,hw,Op.mapR,Val.part])
  simp only [Val.part,Option.some.injEq,bits] at this
  omega

/-- **The allocation's record with its base known**, wherever its events are all kept. -/
theorem clean (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) (pc : ((X).st k).pc = 813) :
    ((∃ i, r = ⟨[[meetEv Eₜ ((X).st k) (Nat.pair 512 (base R 384)) i]],[]⟩) ∧ (X).st (k+1) = {(X).st k with fault := true}) ∨
    ∃ mt mid w, (if t.2.val % 32 = 0 then Clean R U (mate ℓ U) ((Eₜ).meet ((X).st k).meets) mid else mid = []) ∧
      r = ⟨syncEvs Eₜ ((X).st k) (Nat.pair 512 (base R 384)) false mt ++ (mid ++ [last ((Eₜ).meet ((X).st k).meets) w]),[]⟩ ∧
      (X).st (k+1) = {(X).st k with meets := ((X).st k).meets+1}.adv := by
  refine (granted v row ne pc).imp_right ?_
  rintro ⟨mt,mid,w,given,rfl,next⟩
  refine ⟨mt,mid,w,?_,rfl,next⟩
  split at given
  swap; · rwa [ite_eq_right ‹_›]
  rw [ite_eq_left ‹_›]
  cases given with
  | @even b v' pv x z cs lead fit whole more tail =>
    obtain rfl : b = 0 := base_zero v W (y := v') pc fit (by rw [ownAt,row]; simp [syncEvs,room])
    rw [whole rfl]
    exact Clean.even lead more tail
  | @odd b z lead =>
    have at_ : ownAt runs t k 2 0 = some (.acc ⟨[.hand (mate ℓ U)],
        .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩) := by rw [ownAt,row]; rfl
    obtain ⟨e,pos⟩ := W t k pc at_
    have one := hand_read v W (v.index.own pos row (by simpa [ownAt,row] using at_)) (Nat.succ_pos b)
    obtain rfl : b = 0 := by omega
    exact Clean.odd lead

/-- `allocation` where all its events are kept: the base is 0, and the leading lane takes every column of its pair. -/
theorem allocated {l : Loc} (row : (runs t)[k]? = some r) (pc : ((X).st k).pc = 813) (pos : (v.name e).record = some (t,k))
    (at_ : G.In e l) (apart : ∀ u w m, l ≠ .meet u w m) : ∃ st x, t.2.val = 0 ∧ v.name e = .own t k st 0 ∧
      G.ev e = .own t (t,k) st x ∧ l ∈ x.fp ∧ Stage R U (mate ℓ U) 0 (cells U ++ cells (mate ℓ U)) st x ∧
      ((X).st (k+1)).pc = 814 ∧ k < (runs t).length := by
  obtain ⟨b,cs,st,x,lane,name,ev,mem,stage,next,live,own,peer⟩ := allocation v row pc pos at_ apart
  have both : b = 0 ∧ cs = cells U ++ cells (mate ℓ U) := by
    rcases Nat.mod_two_eq_zero_or_one R with even|odd
    · obtain ⟨_,first,fit,whole⟩ := own even
      have := base_zero v W pc fit first
      exact ⟨this,whole this⟩
    obtain ⟨first,both⟩ := peer odd
    obtain ⟨q,name⟩ := W t k pc first
    obtain ⟨r,row,part⟩ := Option.bind_eq_some_iff.mp first
    have := hand_read v W (v.index.own name row part) (Nat.succ_pos b)
    exact ⟨by omega,both⟩
  rw [both.1,both.2] at stage
  exact ⟨st,x,lane,name,ev,mem,stage,next,live⟩

end Lachesis.Gemm.Grant
