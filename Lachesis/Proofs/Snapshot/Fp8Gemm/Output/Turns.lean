import Proofs.Snapshot.Fp8Gemm.Region
import Proofs.Snapshot.Fp8Gemm.Crews
import Proofs.Snapshot.Fp8Gemm.Words

/-! # Where an epilogue thread stands between two uses of barrier 1

Every path of a visit crosses barrier 1 at the same sites: nine, or eight when one scale serves every column. All
threads read the same flag, so the number of uses before a record tells the site class of the record, whichever visit
it is. The commits of the lanes that ship the strips, the epilogue's first 32, are counted by the same argument. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Named

/-- The barrier's sites. -/
def meets : List Nat := [1350,1491,1501,1601,1612,1712,1723,1829,1842]
/-- The copy's commits. -/
def commits : List Nat := [1496,1607,1718,1835]

def passed (sites : List Nat) (p : Nat) : Nat := if p ≤ 1852 then (sites.filter (· < p)).length else 0

/-- Uses in a visit, with a vector of column scales or one. -/
def uses (vec : Bool) : Nat := 8 + vec.toNat
/-- Uses before a site of the visit. -/
def stage (vec : Bool) (p : Nat) : Nat := if vec then passed meets p else passed (meets.drop 1) p

/-- The scale row's sites, which one scale for all columns skips. -/
def vector (p : Nat) : Bool := (1339 ≤ p && p ≤ 1351) || (1387 ≤ p && p ≤ 1394) || (1503 ≤ p && p ≤ 1510) ||
  (1614 ≤ p && p ≤ 1621) || (1725 ≤ p && p ≤ 1732)

def visits (vec : Bool) : Chart where
  choice p := if p == 1336 then some vec else if [1386,1502,1613,1724].contains p then some !vec else none
  live p := if vec then !(1337 ≤ p && p ≤ 1338) else !vector p
  mark p := meets.contains p
  lap := 1852
  gain := uses vec
  height := stage vec

/-- A shipping lane skips no copy. -/
def ships : Chart where
  choice p := if [1492,1602,1713,1830].contains p then some false else none
  mark p := commits.contains p
  lap := 1852
  gain := 4
  height := passed commits

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem visits_ok (vec : Bool) : (visits vec).check program.body = true := by cases vec <;> by_reduction
theorem ships_ok : ships.check program.body = true := by by_reduction

/-- A branch on one register compared with a number just above it: comparison, branch, the comparison's kind, width and
signedness, the number, condition, register, target. -/
abbrev Test := Nat × Nat × (Cmp × Nat × Bool) × Nat × Nat × Nat × Nat

def decides (code : List Flow.Line) : Test → Bool := fun (q,p,(c,w,sg),n,d,r,dest) =>
  code[q]? == some (none,.alu (.setp c w sg) d [.reg r,.imm n]) && code[p]? == some (some (d,true),.bra dest) &&
    Interval.check ⟨q+1,p,[d]⟩ code

def flags : List Test := [(1335,1336,(.ne,16,false),0,1084,31,1339),(1352,1386,(.eq,16,false),0,1094,31,1395),
  (1498,1502,(.eq,16,false),0,1251,31,1511),(1609,1613,(.eq,16,false),0,1373,31,1622),(1720,1724,(.eq,16,false),0,1495,31,1733)]
def lanes : List Test := [(1395,1492,(.ne,32,false),0,1128,926,1498),(1511,1602,(.ne,32,false),0,1254,926,1609),
  (1622,1713,(.ne,32,false),0,1376,926,1720),(1733,1830,(.ne,32,false),0,1498,926,1837)]

theorem tests : (flags ++ lanes).all (decides program.body) = true := by by_reduction

theorem test_of {q p w d r dest : Nat} {c : Cmp} (mem : (q,p,(c,w,false),0,d,r,dest) ∈ flags ++ lanes) :
    decides program.body (q,p,(c,w,false),0,d,r,dest) = true ∧ q < p :=
  ⟨List.all_eq_true.mp tests _ mem,by
    revert mem
    simp only [flags,lanes,List.cons_append,List.nil_append,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
    omega⟩

theorem flag_load : program.body[20]? = some (none,.ld .weak (.sp .param) 1 [31] (.imm 263448)) := by by_reduction
theorem flag_field : Warp.slotAt 262144 program 1 1 (262144+1304) = true := by by_reduction
theorem flag_kept : Interval.check ⟨21,1853,[31]⟩ program.body := by by_reduction

theorem warp_mask : program.body[1105]? = some (none,.alu (.and 32) 926 [.reg 14,.imm 96]) := by by_reduction
theorem warp_kept : Interval.check ⟨1106,1852,[926]⟩ program.body := by by_reduction
theorem tid_kept : Interval.check ⟨4,1853,[14]⟩ program.body := by by_reduction

theorem listed : ∀ p ∈ meets, ∃ r ∈ Crews.table, r.1 = p ∧ r.2.2.2 = true := by decide

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {i j k p F : Nat}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem tested {q p w n d r dest : Nat} {c : Cmp} {sg : Bool} (ok : decides program.body (q,p,(c,w,sg),n,d,r,dest) = true)
    (lt : q < p)
    (le : k ≤ (runs t).length) (at_ : ((X).st k).pc = p)
    (read : ∀ j < k, ((X).st j).pc = q → ((X).st j).regs r = some F) {g : Guard Nat} {dest' : Nat}
    (site : program.body[((X).st k).pc]? = some (g,.bra dest')) :
    g.eval Eₜ ((X).st k) = some ((AluOp.setp c w sg).apply [F,n] != 0) := by
  simp only [decides,Bool.and_eq_true,beq_iff_eq] at ok
  rw [at_] at site
  cases site.symm.trans ok.1.2
  have := (X).calculate (xs := [F,n]) (v.start t) rfl le ok.2 ok.1.1 (by omega) (by omega)
    (fun j hj e => by simp [TState.val,read j hj e])
  simp [Guard.eval,TState.val,this]

/-- The host's flag: one column scale per column. -/
def vec (ℓ : KLaunch) : Bool := word ℓ 1304 1 == 1

variable (real : ∀ t, (v.run t).Sound) (seen : ∀ t, v.Shown t 20)
include real

include seen in
theorem flag (lt : k < (runs t).length) (lo : 20 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) :
    ((X).st k).regs 31 = some (vec ℓ).toNat := by
  obtain ⟨j,before,at_,_,keep⟩ := Interval.source (X) flag_kept (by rw [v.start]; rfl) lt.le lo hi
  have row := List.getElem?_eq_getElem (before.trans lt)
  have got := (v.loads (off := 1304) (seen t) flag_load flag_field (by decide) rfl
    (by rw [row]; exact real t row) (before.trans lt) at_ rfl (j := 0) rfl (by decide)).1
  rw [keep _ List.mem_cons_self,got]
  have small := h.scales.2.1
  unfold vec
  rcases (show word ℓ 1304 1 = 0 ∨ word ℓ 1304 1 = 1 by omega) with e|e <;> simp [e]

omit real in
/-- The thread's index. -/
theorem tid (le : k ≤ (runs t).length) (lo : 3 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) : ((X).st k).regs 14 = some t.2.val :=
  (X).calculate (xs := [t.2.val]) (v.start t) rfl le tid_kept Scheduler.save_thread lo hi fun i hi' at_ => by
    have := Interval.initial (X) (d := 0) (p := 3) (by by_reduction) (v.start t) rfl (hi'.le.trans le) at_.le
    have arg : (Eₜ).initial 0 = some t.2.val := Scheduler.tid_initial h
    rw [arg] at this
    simp [TState.val,this]

omit real in
/-- The warp in the epilogue, as the copies' branches use it: 32 times its number. -/
theorem lane (le : k ≤ (runs t).length) (lo : 1105 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1852) :
    ((X).st k).regs 926 = some (t.2.val%128/32*32) := by
  have small : t.2.val < 256 := t.2.isLt.trans_eq (Scheduler.threads h)
  rw [(X).calculate (xs := [t.2.val,96]) (v.start t) rfl le warp_kept warp_mask lo hi fun i hi' at_ => by
    simp [TState.val,tid v (hi'.le.trans le) (by omega) (by omega)]]
  exact congrArg some ((by decide : ∀ n < 256, (n &&& 96) % 2^32 = n%128/32*32) _ small)

omit real in
theorem lt_length {r : StepOut Loc} (row : (runs t)[k]? = some r) : k < (runs t).length :=
  (List.getElem?_eq_some_iff.mp row).1

/-- A record uses barrier 1 exactly when it is at one of its sites and did not fail there. -/
theorem hits (next : k+1 < (runs t).length) :
    Hit runs t.1 (Crews.name false) t k ↔ meets.contains ((X).st k).pc = true := by
  have row := List.getElem?_eq_getElem (show k < (runs t).length by omega)
  constructor
  · rintro ⟨r,row',hit⟩
    obtain ⟨_,no,mem,_⟩ := Crews.touched v row' hit
    revert no mem
    simp only [Crews.table,Crews.six,meets,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_cons,
      List.not_mem_nil,or_false,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    omega
  intro mem
  obtain ⟨g,i,site⟩ := (real t).line (X) (show k < (runs t).length by omega)
  have pc : ((X).st k).pc ∈ meets := by simpa using mem
  obtain ⟨⟨p,x,n,w⟩,mem',eq,on⟩ := listed _ pc
  replace eq : p = ((X).st k).pc := eq
  replace on : w = true := on
  subst p w
  have ok := List.all_eq_true.mp Crews.sites _ mem'
  simp only [Crews.good,Bool.and_eq_true,beq_iff_eq,ite_true] at ok
  have at_ := ok.1.1.2
  obtain ⟨hx,-,-⟩ := Crews.operands v (show k ≤ (runs t).length by omega) at_
  have valid := real t row
  obtain ⟨z,step⟩ := Flow.took at_ rfl valid.fault valid
  obtain ⟨mt,id,m,q,y,w,hid,_,_,⟨_,bad⟩|⟨eq,_⟩⟩ := Named.shape (.inl rfl) step
  · rw [(real t).clean (X) next] at bad; contradiction
  have six : Crews.six ((X).st k).pc = false := by
    revert pc; simp only [meets,Crews.six,List.mem_cons,List.not_mem_nil,or_false,Bool.or_eq_false_iff,beq_eq_false_iff_ne]; omega
  obtain rfl : id = 1 := by
    simp only [TState.barId,hx,Crews.number,six,Option.bind_eq_bind,Option.bind_some] at hid
    exact (Option.some.inj hid).symm
  refine ⟨_,row,?_⟩
  rw [eq]
  exact .own (List.mem_append_right _ (List.mem_cons_self)) (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) rfl

include seen

theorem known (lt : k < (runs t).length) {g : Guard Nat} {q : Nat} {b' : Bool}
    (site : program.body[((X).st k).pc]? = some (g,.bra q)) (on : (visits (vec ℓ)).choice ((X).st k).pc = some b') :
    g.eval Eₜ ((X).st k) = some b' := by
  have use {q' p w d r dest : Nat} {c : Cmp} (mem : (q',p,(c,w,false),0,d,r,dest) ∈ flags) (at_ : ((X).st k).pc = p)
      (low : r = 31 ∧ 20 < q' ∧ q' < 1853) (out : ((AluOp.setp c w false).apply [(vec ℓ).toNat,0] != 0) = b') :
      g.eval Eₜ ((X).st k) = some b' := by
    obtain ⟨rfl,lo,hi⟩ := low
    exact out ▸ tested v (test_of (List.mem_append_left _ mem)).1 (test_of (List.mem_append_left _ mem)).2 lt.le at_
      (fun j hj e => flag v real seen (hj.trans lt) (by omega) (by omega)) site
  simp only [visits,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq] at on
  split_ifs at on with one two
  · refine use (.head _) one (by decide) ?_
    obtain rfl := Option.some.inj on; cases vec ℓ <;> rfl
  obtain rfl := Option.some.inj on
  rcases two with at_|at_|at_|at_
  · exact use (.tail _ (.head _)) at_ (by decide) (by cases vec ℓ <;> rfl)
  · exact use (.tail _ (.tail _ (.head _))) at_ (by decide) (by cases vec ℓ <;> rfl)
  · exact use (.tail _ (.tail _ (.tail _ (.head _)))) at_ (by decide) (by cases vec ℓ <;> rfl)
  exact use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) at_ (by decide) (by cases vec ℓ <;> rfl)

/-- Finished visits before a record. -/
def laps (t : Thread ℓ) : Nat → Nat := tally fun j => ((v.run t).st j).pc == 1852

/-- **The number of uses of barrier 1 before a record**, from the record's visit and site. -/
theorem turned (lt : k < (runs t).length) : (visits (vec ℓ)).live ((X).st k).pc = true ∧
    turn runs t.1 (Crews.name false) t k = uses (vec ℓ) * laps v t k + stage (vec ℓ) ((X).st k).pc := by
  have h' := (X).charted (by rw [v.start]; rfl) (real t) (visits (vec ℓ)) (visits_ok _)
    (fun k lt g q b' site on _ => known v real seen lt site on) lt
  refine ⟨h'.1,Eq.trans ?_ h'.2⟩
  classical
  unfold turn
  have eq (j) (hj : j ≤ k) : tally (fun i => decide (Hit runs t.1 (Crews.name false) t i)) j =
      tally (fun i => meets.contains ((X).st i).pc) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [tally,tally,ih (by omega)]
      congr 2
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hits v real (by omega))
  exact eq k le_rfl

omit seen in
/-- A lane of the first warp skips no copy. -/
theorem follows_ships (first : t.2.val%128 < 32) : (X).Follows ships := by
  refine Trace.follows (by rw [v.start]; rfl) (real t) ships_ok fun k lt g q b' site on _ => ?_
  have use {q' p w d r dest : Nat} {c : Cmp} (mem : (q',p,(c,w,false),0,d,r,dest) ∈ lanes) (at_ : ((X).st k).pc = p)
      (low : r = 926 ∧ 1105 < q' ∧ q' < 1853) (out : ((AluOp.setp c w false).apply [0,0] != 0) = b') :
      g.eval Eₜ ((X).st k) = some b' := by
    obtain ⟨rfl,lo,hi⟩ := low
    exact out ▸ tested v (test_of (List.mem_append_right _ mem)).1 (test_of (List.mem_append_right _ mem)).2 lt.le at_
      (fun j hj e => by rw [lane v (hj.le.trans lt.le) (by omega) (by omega),Nat.div_eq_of_lt first]) site
  simp only [ships,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at on
  split_ifs at on with one
  obtain rfl := Option.some.inj on
  rcases one with at_|at_|at_|at_
  · exact use (.head _) at_ (by decide) rfl
  · exact use (.tail _ (.head _)) at_ (by decide) rfl
  · exact use (.tail _ (.tail _ (.head _))) at_ (by decide) rfl
  exact use (.tail _ (.tail _ (.tail _ (.head _)))) at_ (by decide) rfl

omit seen in
/-- The commits of a lane that ships the strips. -/
theorem shipped (first : t.2.val%128 < 32) (lt : k < (runs t).length) :
    tally (fun j => commits.contains ((X).st j).pc) k = 4 * laps v t k + passed commits ((X).st k).pc :=
  ((X).charted (by rw [v.start]; rfl) (real t) ships ships_ok (follows_ships v real first).known lt).2

end

end Lachesis.Gemm.Output
