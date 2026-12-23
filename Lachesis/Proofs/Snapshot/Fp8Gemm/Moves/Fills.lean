import Proofs.Snapshot.Fp8Gemm.Moves.Lap
import Proofs.Snapshot.Fp8Gemm.Visit
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaLocation
import Proofs.Snapshot.Fp8Gemm.Iterations.Location

/-! # The fills of a visit on both sides of the input ring

A leading MMA warp and a loader warp each make `count ℓ` fills a visit. Fill `m` of visit `i` is the fill the base
numbers `i * count ℓ + m`, and the loader's own counter holds `m`. -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader Relay

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ} {i j k m n : Nat}
  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

include h in
theorem split {i' m' : Nat} (lt : m < count ℓ) (lt' : m' < count ℓ) (eq : i*count ℓ+m = i'*count ℓ+m') : i = i' ∧ m = m' := by
  have pos := positive h
  have a := congrArg (· / count ℓ) eq
  have b := congrArg (· % count ℓ) eq
  simp only [Nat.add_comm _ m,Nat.add_comm _ m',Nat.add_mul_div_right _ _ pos,Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt lt,Nat.div_eq_of_lt lt',Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt',Nat.zero_add] at a b
  exact ⟨a,b⟩

/-- A numbering of a lane's fills that keeps to the base's order is the base's, at every record that follows the one line
`key` of its fill. -/
theorem agreed {d : Client} {lo first last back K : Nat} {hit key : Nat → Prop} {letter : Nat → List Nat} {tail keep : List Nat}
    {pass : Nat → Segment → Prop} {f : Nat → Segment} {P S E : Nat → Nat → Nat} (role : View.assigned t d) (le : v.entry t ≤ L)
    (leave : intact last (Reader.sites d).branch keep program.body) (range : ∀ p, hit p → first ≤ p ∧ p < last)
    (head : lo = (Reader.sites d).header) (size : K = count ℓ)
    (track : Track v t (fun k => hit ((X).st k).pc) pass f) (on : ∀ p, key p → hit p)
    (some : ∀ n s, pass n s → s.last ≤ L → ∃ k, s.contains k ∧ key ((X).st k).pc)
    (one : ∀ n s, pass n s → ∀ k k', k ≤ L → k' ≤ L → s.contains k → s.contains k' → key ((X).st k).pc →
      key ((X).st k').pc → k = k')
    (laps : ∀ i ≤ (v.book t).last, Lap (X) (A i) (A (i+1)) K lo first last back hit letter tail
      (fun m => pass (i*K+m)) (P i) (S i) (E i)) :
    ∀ i ≤ (v.book t).last, ∀ m < K, ∀ k, P i m ≤ k → k < P i (m+1) → k ≤ L → hit ((X).st k).pc →
      (∀ n s, pass n s → s.contains k → ∃ k' ≤ k, s.contains k' ∧ key ((X).st k').pc) →
      i*K+m < ((v.book t).last+1)*count ℓ ∧ (f (i*K+m)).contains k := by
  subst size head
  have pos := positive h
  obtain ⟨g,made⟩ := stack v role leave (hit := fun k => hit ((X).st k).pc)
    (spec := fun n s => ∃ i ≤ (v.book t).last, ∃ m < count ℓ, n = i*count ℓ+m ∧ pass n s ∧ s = ⟨S i m,E i m⟩)
    (fun k on => (range _ on).2) (fun i hi => by
      have seg := (laps i hi).segments (i*count ℓ) (fun p on => (range p on).1)
      refine ⟨_,_,(laps i hi).whole,fun n lo hn => ?_,seg.order,seg.find⟩
      obtain ⟨x,y,z,m,lt,rfl,p,eq⟩ := seg.row n lo hn
      exact ⟨x,y,z,i,hi,m,lt,rfl,p,eq⟩)
  intro i hi m lt k from' upto live now after
  have bound : i*count ℓ+m < ((v.book t).last+1)*count ℓ := by
    have := Nat.mul_le_mul_right (count ℓ) (show i+1 ≤ (v.book t).last+1 by omega)
    rw [Nat.succ_mul] at this
    omega
  have rowF (n) (hn : n < ((v.book t).last+1)*count ℓ) : pass n (f n) :=
    (Segments.row track n (Nat.zero_le _) hn).2.2.2
  have rowG (n) (hn : n < ((v.book t).last+1)*count ℓ) : pass n (g n) := by
    obtain ⟨_,_,_,_,_,p,_⟩ := (Segments.row made n (Nat.zero_le _) hn).2.2.2
    exact p
  have same : g (i*count ℓ+m) = ⟨S i m,E i m⟩ := by
    obtain ⟨i',_,m',lt',eq,_,shape⟩ := (Segments.row made _ (Nat.zero_le _) bound).2.2.2
    obtain ⟨a,b⟩ := split (h := h) lt lt' eq
    rw [shape,a,b]
  have y := laps i hi
  have top : k < A ((v.book t).last+1) := by
    have a := y.mono (show m+1 ≤ count ℓ from lt) le_rfl
    have b := (v.grows t).monotone (show i+1 ≤ (v.book t).last+1 by omega)
    by_cases far : P i (count ℓ) ≤ L
    · have := (y.exit far).1; omega
    obtain ⟨q,eq,atQ,l,_⟩ := v.boundary t role hi le
    by_contra! bad
    have := (y.whole.inside l (show q < P i (count ℓ) by omega) (by omega)).2
    have := atQ (by omega)
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp leave).1
    omega
  refine ⟨bound,Segments.agree track made (key := fun k => key ((X).st k).pc) (fun _ => on _)
    ⟨fun n hn => some _ _ (rowF n hn),fun n hn => one _ _ (rowF n hn)⟩
    ⟨fun n hn => some _ _ (rowG n hn),fun n hn => one _ _ (rowG n hn)⟩ live top bound now ?_ ?_⟩
  · rw [same]; exact (y.within m lt k from' upto live).2.2 now
  rintro n hn s (rfl|rfl) inS
  · exact after _ _ (rowF n hn) inS
  exact after _ _ (rowG n hn) inS

namespace Mma

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem leave : intact 1003 1024 [] program.body := by by_reduction

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem lap (w : Worker v win t) (hi : i ≤ (v.book t).last) (le : v.entry t ≤ L) :
    ∃ P, Lap (X) (A i) (A (i+1)) (count ℓ) 853 895 1003 1024 marked (fun _ => ballotPCs) [1006]
        (fun m => pass v win t (i*count ℓ+m)) P P (fun m => P (m+1)-1) := by
  have init := current v w.role w.seen w.lead hi
  obtain ⟨q,pre,gate⟩ := Calculation.move (X) (v.start t) pair_ok init (result_pair ℓ i)
    (Project.Relay.inputs (by decide) rfl rfl)
  have active : (X).reach (q+1) 879 (header ℓ i) := (X).jump_over (v.start t) bypass gate
  obtain ⟨r,chk,test⟩ := Calculation.move (X) (v.start t) test_ok active (result_test h i)
    (Project.Relay.inputs (by decide) rfl rfl)
  have run : (X).reach (r+1) 890 (header ℓ i) := (X).jump_over (v.start t) skip test
  obtain ⟨s,enter,loop⟩ := Calculation.move (X) (v.start t) arm_ok run (result_arm h i)
    (Project.Relay.inputs (by decide) rfl rfl)
  obtain ⟨l,P,walk⟩ := Calculation.loop (X) (v.start t) tick_ok back (positive h)
    (inv:=iter ℓ i) loop (result_tick h i)
    (fun _ _ => Project.Relay.inputs (by decide) rfl rfl)
  have setup := (((pre.join (gate.cross active (by decide))).join chk).join (test.cross run (by decide))).join enter
  have whole := setup.join (walk.passage (by decide))
  rw [← walk.final] at whole
  have grows (m) : P m < P (m+1) := walk.grows (Nat.lt_succ_self m)
  refine ⟨P,?_,whole,?_,?_,?_,?_⟩
  · rw [walk.init]; exact setup
  · rw [walk.init]; exact Trace.Score.of_passage setup (fun le => (init le).1) before
  · intro m lt
    obtain ⟨entry,path⟩ := walk.visit m lt
    have := grows m
    refine ⟨le_rfl,path.le,by omega,project w lt entry path,?_⟩
    have word := (Trace.Score.of_passage path (fun le => (entry le).1) multiply).join (Trace.Score.last path again)
    rwa [List.append_nil,Nat.sub_add_cancel (by omega)] at word
  · intro m lt k lo hi live
    obtain ⟨_,path⟩ := walk.visit m lt
    have := path.bounds lo (show k ≤ P (m+1)-1 by omega) live
    exact ⟨this.1,by omega,fun _ => ⟨lo,by omega⟩⟩
  intro live
  obtain ⟨q,eq,atQ,l,prior⟩ := v.boundary t w.role hi le
  obtain ⟨_,cut⟩ := whole.cut l atQ prior leave
  have ahead : P (count ℓ) ≤ q := by
    by_contra! lt
    have := (whole.inside l lt (by omega)).2
    have := atQ (by omega)
    omega
  have path := cut ahead
  rw [eq]
  refine ⟨by omega,?_,?_⟩
  · have word := (Trace.Score.of_passage path (fun _ => whole.endAt live) after).join (Trace.Score.last path continueAt)
    rwa [List.append_nil] at word
  intro k lo hi live
  have := path.bounds lo (show k ≤ q by omega) live
  exact this

/-- The leader's fills, visit by visit, and their base numbers. -/
theorem Worker.fills (w : Worker v win t) (le : v.entry t ≤ L) :
    ∃ P : Nat → Nat → Nat, ∀ i ≤ (v.book t).last,
      Lap (X) (A i) (A (i+1)) (count ℓ) 853 895 1003 1024 marked (fun _ => ballotPCs) [1006]
        (fun m => pass v win t (i*count ℓ+m)) (P i) (P i) (fun m => P i (m+1)-1) ∧
      ∀ m < count ℓ, ∀ k, P i m ≤ k → k < P i (m+1) → k ≤ L → 900 ≤ ((X).st k).pc → marked ((X).st k).pc →
        w.At ((X).st k).pc (i*count ℓ+m) k := by
  classical
  have all : ∀ i, ∃ P, i ≤ (v.book t).last → Lap (X) (A i) (A (i+1)) (count ℓ) 853 895 1003 1024 marked
      (fun _ => ballotPCs) [1006] (fun m => pass v win t (i*count ℓ+m)) P P (fun m => P (m+1)-1) := by
    intro i
    by_cases hi : i ≤ (v.book t).last
    · obtain ⟨P,z⟩ := lap w hi le
      exact ⟨P,fun _ => z⟩
    exact ⟨id,fun h => (hi h).elim⟩
  choose P laps using all
  refine ⟨P,fun i hi => ⟨laps i hi,fun m lt k lo up live low on => ?_⟩⟩
  obtain ⟨bound,at_⟩ := agreed (key := (· = 900)) w.role le leave (fun p on => by unfold marked at on; omega) rfl rfl
    w.track (by rintro p rfl; unfold marked; omega)
    (fun n s p live => by
      obtain ⟨k,_,occ⟩ := p.acquisition.complete rfl live
      exact ⟨k,⟨occ.lo,occ.hi⟩,occ.pc⟩)
    (fun n s p k k' a b x y u z => p.acquisition.unique ⟨x.1,x.2,a,u⟩ ⟨y.1,y.2,b,z⟩)
    laps i hi m lt k lo up live on (fun n s p inS => by
      rcases low.eq_or_lt with eq|past
      · exact ⟨k,le_rfl,inS,eq.symm⟩
      obtain ⟨j,lt,occ⟩ := p.acquisition.earlier rfl inS live past
      exact ⟨j,lt.le,⟨occ.lo,occ.hi⟩,occ.pc⟩)
  exact ⟨⟨at_.1,at_.2,live,rfl⟩,bound⟩

theorem range : ∀ p, marked p → 895 ≤ p ∧ p < 1003 := fun p on => by unfold marked at on; omega

/-- Where fill `m` of visit `i` starts. -/
noncomputable def opens (w : Worker v win t) (le : v.entry t ≤ L) : Nat → Nat → Nat := (w.fills le).choose

theorem fills (w : Worker v win t) (le : v.entry t ≤ L) (hi : i ≤ (v.book t).last) :
    Lap (X) (A i) (A (i+1)) (count ℓ) 853 895 1003 1024 marked (fun _ => ballotPCs) [1006]
      (fun m => pass v win t (i*count ℓ+m)) (opens w le i) (opens w le i) (fun m => opens w le i (m+1)-1) ∧
    ∀ m < count ℓ, ∀ k, opens w le i m ≤ k → k < opens w le i (m+1) → k ≤ L → 900 ≤ ((X).st k).pc → marked ((X).st k).pc →
      w.At ((X).st k).pc (i*count ℓ+m) k := (w.fills le).choose_spec i hi

/-- The visit and the place in it of a numbered record. -/
theorem locate (w : Worker v win t) (le : v.entry t ≤ L) {p : Nat} (atK : w.At p n k) (low : 900 ≤ p) (on : marked p) :
    ∃ i, v.Within t i k ∧ ∃ m < count ℓ, n = i*count ℓ+m ∧ opens w le i m ≤ k ∧ k < opens w le i (m+1) ∧
      pass v win t n ⟨opens w le i m,opens w le i (m+1)-1⟩ := by
  have pc := atK.pc
  have span := Segments.row w.track n (Nat.zero_le _) atK.bound
  have lo : A 0 ≤ k := span.1.trans atK.lo
  obtain ⟨i,at_⟩ := v.within w.role ((v.lower t 0).trans lo) atK.live
    (show 853 ≤ ((X).st k).pc by unfold marked at on; omega) (show ((X).st k).pc ≤ 1024 by unfold marked at on; omega)
  obtain ⟨y,glue⟩ := fills w le at_.bound
  obtain ⟨m,lt,c,d⟩ := y.find range at_.lo at_.hi atK.live (by rw [pc]; exact on)
  have other := glue m lt k c d atK.live (by omega) (by rw [pc]; exact on)
  have eq := atK.index other
  exact ⟨i,at_,m,lt,eq,c,d,eq ▸ (y.row m lt).2.2.2.1⟩

end Mma

namespace Load

def letter (ℓ : KLaunch) (m : Nat) : List Nat := if m < limit ℓ then [456] else [512]

/-- The counter of the copies at the start of fill `m`: its place along `K` in the first loop, its number in the second. -/
def Counts (v : View h runs G) (t : Thread ℓ) (m k : Nat) : Prop :=
  (((v.run t).st k).pc = 439 → ((v.run t).st k).regs 369 = some (128*m)) ∧
  (((v.run t).st k).pc = 495 → ((v.run t).st k).regs 367 = some m)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem zeroed : doors program.body 439 438 489 ∧ program.body[436]? = some (none,.alu .mov 369 [.imm 0]) ∧
    Interval.check ⟨437,438,[369]⟩ program.body ∧ program.body[438]? = some (none,.alu .mov 371 [.reg 341]) :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
trace_registers tile from text in program.body at 439 => 489 with [369] => [369]
end

theorem tiles {l r : Nat} {p : Nat → Nat} (enter : (X).reach j 410 (state ℓ n)) (pre : (X).Passage j k 410 439)
    (s : (X).Series k l 439 489 (limit ℓ) (front ℓ n) p) (hr : r < limit ℓ) (live : p r ≤ L) : ((X).st (p r)).regs 369 = some (128*r) := by
  induction r with
  | zero =>
    have pc := ((s.visit 0 hr).1 live).1
    have le := pre.le
    rw [s.init] at live pc ⊢
    have ne : j ≠ k := by rintro rfl; have := (enter live).1; omega
    obtain ⟨z,rfl⟩ : ∃ z, k = z+1 := ⟨k-1,by omega⟩
    have before := ((X).door zeroed.1 live pc).resolve_right fun bad => by
      have := (pre.inside (show j ≤ z by omega) (Nat.lt_succ_self z) (by omega)).2; omega
    have zero := (X).calculate (xs := [0]) (v.start t) rfl (j := z) (by omega) zeroed.2.2.1 zeroed.2.1 (by omega) before.le (fun _ _ _ => rfl)
    obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem live)).frame
    change program.body[_]? = _ at site
    rw [before] at site
    cases site.symm.trans zeroed.2.2.2
    rw [frame 369 (by simp [Instr.dsts])]
    exact zero
  | succ r ih =>
    obtain ⟨entry,walk⟩ := s.visit r (by omega)
    have grow : p r < p (r+1) := s.grows (Nat.lt_succ_self r)
    obtain ⟨z,go,out⟩ := Calculation.move (X) (v.start t) tile_ok (i := p r) (vs := [(369,some (128*r))])
      (fun le => ⟨(entry le).1,ih (by omega) le,trivial⟩) (tile_formula _)
    obtain rfl : z = p (r+1)-1 := go.first walk (by omega)
    obtain ⟨pc,at_,_⟩ := out (by omega)
    obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem (show p (r+1)-1 < L by omega))).frame
    change program.body[_]? = _ at site
    rw [pc] at site
    cases site.symm.trans again
    rw [show p (r+1) = p (r+1)-1+1 by omega,frame 369 (by simp [Instr.dsts]),at_]
    have : AluOp.apply (.add 32) [128*r,128] = 128*(r+1) := by
      have := (bounds h).2.2; simp only [AluOp.apply]; omega
    exact congrArg some this

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem lap (w : Worker v win t) (hi : i ≤ (v.book t).last) (le : v.entry t ≤ L) :
    ∃ P S E, Lap (X) (A i) (A (i+1)) (count ℓ) 410 439 543 643 marked (letter ℓ) [544]
      (fun m => pass v win t (i*count ℓ+m)) P S E ∧ ∀ m < count ℓ, S m ≤ L → Counts v t m (S m) := by
  have init := current v w.role (w.seen t rfl rfl) hi
  obtain ⟨k,l,p,pre,s⟩ := first v init
  have choose' := result_choose ℓ (i*count ℓ)
  rw [ite_eq_right (Nat.ne_of_gt (bounds h).1)] at choose'
  obtain ⟨m',bridge,gate⟩ := Calculation.move (X) (v.start t) choose_ok s.out choose'
    (Project.Relay.inputs (by decide) rfl rfl)
  have step := (X).jump_over (v.start t) skip gate
  have test : short ℓ = 0 ↔ 0 < extra ℓ := h.trip_branches.2.2.2.1
  have size : limit ℓ + extra ℓ = count ℓ := (bounds h).2.2.1
  have growp (m) : p m < p (m+1) := s.grows (Nat.lt_succ_self m)
  have warm (m) (lt : m < limit ℓ) : pass v win t (i*count ℓ+m) ⟨p m,p (m+1)-1⟩ ∧ (X).Score (p m) (p (m+1)) [456] ∧
      (X).Passage (p m) (p (m+1)-1) 439 489 := by
    obtain ⟨entry,path⟩ := s.visit m lt
    have := growp m
    refine ⟨⟨.first,project w (fun live => ?_) path⟩,?_,path⟩
    · obtain ⟨pc,g⟩ := entry live
      exact ⟨pc,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.2.2.1,trivial⟩
    have word := (Trace.Score.of_passage path (fun le => (entry le).1) warmup).join (Trace.Score.last path early)
    rwa [List.append_nil,Nat.sub_add_cancel (by omega)] at word
  have counts (m) (lt : m < limit ℓ) (live : p m ≤ L) : Counts v t m (p m) :=
    ⟨fun _ => tiles init pre s lt live,fun bad => by rw [((s.visit m lt).1 live).1] at bad; cases bad⟩
  have finish {P S E : Nat → Nat} (whole : (X).Passage (A i) (P (count ℓ)) 410 543)
      (live : P (count ℓ) ≤ L) : P (count ℓ) < A (i+1) ∧ (X).Score (P (count ℓ)) (A (i+1)) [544] ∧
        ∀ k, P (count ℓ) ≤ k → k < A (i+1) → k ≤ L → 543 ≤ ((X).st k).pc ∧ ((X).st k).pc ≤ 643 := by
    obtain ⟨q,eq,atQ,l,prior⟩ := v.boundary t w.role hi le
    obtain ⟨_,cut⟩ := whole.cut l atQ prior last
    have ahead : P (count ℓ) ≤ q := by
      by_contra! lt
      have := (whole.inside l lt (by omega)).2
      have : ((X).st q).pc = 643 := atQ (by omega)
      omega
    have path := cut ahead
    rw [eq]
    refine ⟨by omega,?_,fun k lo hi live => path.bounds lo (show k ≤ q by omega) live⟩
    have word := (Trace.Score.of_passage path (fun _ => whole.endAt live) sync).join (Trace.Score.last path backedge)
    rwa [List.append_nil] at word
  have opening : (X).Score (A i) (p 0) [] := by
    rw [s.init]; exact Trace.Score.of_passage pre (fun le => (init le).1) prep
  have warmup' := pre.join (s.passage (by decide))
  by_cases pos : 0 < extra ℓ
  · rw [ite_eq_left (test.mpr pos)] at step
    obtain ⟨r,restart,inv⟩ := Calculation.move (X) (v.start t) reload_ok step (result_reload h (i*count ℓ+limit ℓ))
      (Project.Relay.inputs (by decide) rfl rfl)
    obtain ⟨z,q,next⟩ := Calculation.loop (X) (v.start t) more_ok back pos
      (inv := tail ℓ (i*count ℓ+limit ℓ)) inv (result_more h (i*count ℓ+limit ℓ))
      (fun _ _ => Project.Relay.inputs (by decide) rfl rfl)
    have span := (bridge.join (gate.cross step (by decide))).join restart
    have growq (m) : q m < q (m+1) := next.grows (Nat.lt_succ_self m)
    have first' : p (limit ℓ) = l := s.final
    have zero' : q 0 = r := next.init
    have before := span.le
    let P := fun m => if m ≤ limit ℓ then p m else q (m-limit ℓ)
    let S := fun m => if m < limit ℓ then p m else q (m-limit ℓ)
    let E := fun m => if m < limit ℓ then p (m+1)-1 else q (m-limit ℓ+1)-1
    have ends : P (count ℓ) = z := by
      dsimp only [P]; rw [ite_eq_right (by omega),← size,Nat.add_sub_cancel_left]; exact next.final
    have whole : (X).Passage (A i) (P (count ℓ)) 410 543 := by
      rw [ends]; exact (warmup'.join span).join (next.passage (by decide))
    refine ⟨P,S,E,⟨?_,whole,?_,?_,?_,finish (S := S) (E := E) whole⟩,fun m lt live => ?_⟩
    rotate_right
    · by_cases low : m < limit ℓ
      · dsimp only [S] at live ⊢; rw [ite_eq_left low] at live ⊢; exact counts m low live
      obtain ⟨r',rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp low)
      dsimp only [S] at live ⊢
      rw [ite_eq_right low,Nat.add_sub_cancel_left] at live ⊢
      have entry := (next.visit r' (by omega)).1 live
      have big := (bounds h).2.2.2
      exact ⟨fun bad => (by rw [entry.1] at bad; cases bad),
        fun _ => entry.2.2.2.2.2.2.2.2.2.1.trans (congrArg some (Nat.mod_eq_of_lt (by omega)))⟩
    · dsimp only [P]; rw [ite_eq_left (Nat.zero_le _),s.init]; exact pre
    · dsimp only [P]; rw [ite_eq_left (Nat.zero_le _)]; exact opening
    · intro m lt
      by_cases low : m < limit ℓ
      · obtain ⟨a,b,path⟩ := warm m low
        have := growp m; have := path.le
        dsimp only [P,S,E,letter]
        simp only [low,low.le,show m+1 ≤ limit ℓ from low,ite_true]
        exact ⟨le_rfl,this,by omega,a,b⟩
      obtain ⟨r',rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp low)
      obtain ⟨entry,path⟩ := next.visit r' (by omega)
      have := growq r'; have := path.le
      have score : (X).Score (q r') (q (r'+1)) [512] := by
        have word := (Trace.Score.of_passage path (fun le => (entry le).1) remainder).join (Trace.Score.last path late)
        rwa [List.append_nil,Nat.sub_add_cancel (by omega)] at word
      dsimp only [P,S,E,letter]
      simp only [low,show ¬limit ℓ+r'+1 ≤ limit ℓ by omega,ite_false,Nat.add_sub_cancel_left,
        show limit ℓ+r'+1-limit ℓ = r'+1 by omega]
      refine ⟨?_,this,by omega,⟨.rest,project w (fun live => ?_) path⟩,?_⟩
      · cases r' with
        | zero => simp only [Nat.add_zero,le_refl,ite_true]; omega
        | succ r' => rw [ite_eq_right (by omega)]
      · obtain ⟨pc,g⟩ := entry live
        rw [← Nat.add_assoc]
        exact ⟨pc,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.2.2.1,trivial⟩
      cases r' with
      | zero =>
        simp only [Nat.add_zero,le_refl,ite_true]
        rw [first']
        rw [zero'] at score
        exact (Trace.Score.of_passage span (fun le => (s.out le).1) gap).join score
      | succ r' => rw [ite_eq_right (by omega)]; exact score
    intro m lt k from' upto live
    by_cases low : m < limit ℓ
    · obtain ⟨_,_,path⟩ := warm m low
      dsimp only [P,S,E] at from' upto ⊢
      simp only [low,low.le,show m+1 ≤ limit ℓ from low,ite_true] at from' upto ⊢
      have := path.bounds from' (by omega) live
      exact ⟨by omega,by omega,fun _ => ⟨from',by omega⟩⟩
    obtain ⟨r',rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp low)
    obtain ⟨_,path⟩ := next.visit r' (by omega)
    dsimp only [P,S,E] at from' upto ⊢
    simp only [low,show ¬limit ℓ+r'+1 ≤ limit ℓ by omega,ite_false,Nat.add_sub_cancel_left,
        show limit ℓ+r'+1-limit ℓ = r'+1 by omega] at from' upto ⊢
    by_cases early' : k < q r'
    · cases r' with
      | succ r' => rw [ite_eq_right (by omega)] at from'; omega
      | zero =>
        simp only [Nat.add_zero,le_refl,ite_true] at from'
        have := span.inside (first' ▸ from') (zero' ▸ early') live
        exact ⟨by omega,by omega,by unfold marked; omega⟩
    have := path.bounds (not_lt.mp early') (by omega) live
    exact ⟨by omega,by omega,fun _ => ⟨by omega,by omega⟩⟩
  rw [ite_eq_right (mt test.mp pos)] at step
  have size' : count ℓ = limit ℓ := by omega
  have span := bridge.join (gate.cross step (by decide))
  have first' : p (limit ℓ) = l := s.final
  have before := bridge.le
  let P := fun m => if m < limit ℓ then p m else m'+1
  have whole : (X).Passage (A i) (P (count ℓ)) 410 543 := by
    dsimp only [P]; rw [size',ite_eq_right (lt_irrefl _)]; exact warmup'.join span
  have start := (bounds h).1
  refine ⟨P,p,fun m => p (m+1)-1,⟨?_,whole,?_,?_,?_,finish (S := P) (E := P) whole⟩,fun m lt => counts m (by omega)⟩
  · dsimp only [P]; rw [ite_eq_left start,s.init]; exact pre
  · dsimp only [P]; rw [ite_eq_left start]; exact opening
  · intro m lt
    obtain ⟨a,b,path⟩ := warm m (by omega)
    have := growp m; have := path.le
    dsimp only [P,letter]
    simp only [show m < limit ℓ by omega,ite_true]
    split
    · exact ⟨le_rfl,this,by omega,a,b⟩
    have : m+1 = limit ℓ := by omega
    rw [this,first'] at b
    refine ⟨le_rfl,‹_›,by rw [this,first']; omega,a,?_⟩
    simpa using b.join ((Trace.Score.of_passage bridge (fun le => (s.out le).1) done).join (Trace.Score.last bridge choice))
  intro m lt k from' upto live
  obtain ⟨_,_,path⟩ := warm m (by omega)
  dsimp only [P] at from' upto ⊢
  simp only [show m < limit ℓ by omega,ite_true] at from' upto
  by_cases in' : k < p (m+1)
  · have := path.bounds from' (by omega) live
    exact ⟨by omega,by omega,fun _ => ⟨from',by omega⟩⟩
  split at upto
  · omega
  have eq : m+1 = limit ℓ := by omega
  rw [eq,first'] at in'
  have := bridge.bounds (not_lt.mp in') (by omega) live
  exact ⟨by omega,by omega,by unfold marked; omega⟩

/-- A loader's fills, visit by visit, and their base numbers. -/
theorem Worker.fills (w : Worker v win t) (le : v.entry t ≤ L) :
    ∃ P S E : Nat → Nat → Nat, ∀ i ≤ (v.book t).last,
      Lap (X) (A i) (A (i+1)) (count ℓ) 410 439 543 643 marked (letter ℓ) [544]
        (fun m => pass v win t (i*count ℓ+m)) (P i) (S i) (E i) ∧
      (∀ m < count ℓ, ∀ k, P i m ≤ k → k < P i (m+1) → k ≤ L →
        (∀ p, Image v win t p (i*count ℓ+m) (S i m) (E i m) → ∀ site : Part → Nat, ((X).st k).pc = site p →
          (∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) → w.At site (i*count ℓ+m) k)) ∧
      ∀ m < count ℓ, S i m ≤ L → Counts v t m (S i m) := by
  classical
  have all : ∀ i, ∃ P S E, i ≤ (v.book t).last → Lap (X) (A i) (A (i+1)) (count ℓ) 410 439 543 643 marked
      (letter ℓ) [544] (fun m => pass v win t (i*count ℓ+m)) P S E ∧ ∀ m < count ℓ, S m ≤ L → Counts v t m (S m) := by
    intro i
    by_cases hi : i ≤ (v.book t).last
    · obtain ⟨P,S,E,z⟩ := lap w hi le
      exact ⟨P,S,E,fun _ => z⟩
    exact ⟨id,id,id,fun h => (hi h).elim⟩
  choose P S E laps using all
  refine ⟨P,S,E,fun i hi => ⟨(laps i hi).1,fun m lt k lo up live p im site pc range => ?_,(laps i hi).2⟩⟩
  have keys (p : Part) : p.waitAt = 444 ∨ p.waitAt = 500 := by cases p <;> simp [Part.waitAt,Part.openAt]
  have one (n) (s : Segment) (p : Part) (im : Image v win t p n s.first s.last) (k) (live : k ≤ L) (x : s.contains k)
      (pc : ((X).st k).pc = 444 ∨ ((X).st k).pc = 500) : ((X).st k).pc = p.waitAt := by
    have := im.range x live
    cases p <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at this ⊢ <;> omega
  have on : marked ((X).st k).pc := by
    have := range p
    rw [pc]
    cases p <;> simp only [Part.waitAt,Part.openAt,Part.closeAt,marked] at this ⊢ <;> omega
  obtain ⟨bound,at_⟩ := agreed (key := fun p => p = 444 ∨ p = 500) w.role le last
    (fun p on => by unfold marked at on; omega) rfl rfl
    w.track (by rintro p (rfl|rfl) <;> unfold marked <;> omega)
    (fun n s ⟨p,im⟩ live => by
      obtain ⟨k,_,occ⟩ := im.acquisition.complete rfl live
      exact ⟨k,⟨occ.lo,occ.hi⟩,occ.pc ▸ keys p⟩)
    (fun n s ⟨p,im⟩ k k' a b x y u z => im.acquisition.unique ⟨x.1,x.2,a,one n s p im k a x u⟩
      ⟨y.1,y.2,b,one n s p im k' b y z⟩)
    (fun i hi => (laps i hi).1) i hi m lt k lo up live on (fun n s ⟨p',im'⟩ inS => by
      have in' := im'.range inS live
      have same : p' = p := by
        have := range p
        rw [pc] at in'
        cases p <;> cases p' <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at this in' ⊢ <;> omega
      subst p'
      rcases (range p).1.eq_or_lt with eq|past
      · exact ⟨k,le_rfl,inS,by rw [pc,← eq]; exact keys p⟩
      obtain ⟨j,lt,occ⟩ := im'.acquisition.earlier rfl inS live (pc ▸ past)
      exact ⟨j,lt.le,⟨occ.lo,occ.hi⟩,occ.pc ▸ keys p⟩)
  obtain ⟨p',im'⟩ := (Segments.row w.track _ (Nat.zero_le _) bound).2.2.2
  have same : p' = p := by
    have a := range p
    have in' := im'.range at_ live
    rw [pc] at in'
    cases p <;> cases p' <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at a in' ⊢ <;> omega
  subst p'
  exact ⟨bound,p,im',⟨at_.1,at_.2,live,pc⟩⟩

theorem range : ∀ p, marked p → 439 ≤ p ∧ p < 543 := fun p on => by unfold marked at on; omega

/-- Where fill `m` of visit `i` starts. -/
noncomputable def opens (w : Worker v win t) (le : v.entry t ≤ L) : Nat → Nat → Nat := (w.fills le).choose

theorem fills (w : Worker v win t) (le : v.entry t ≤ L) : ∃ S E : Nat → Nat → Nat, ∀ i ≤ (v.book t).last,
    Lap (v.run t) (v.head t i) (v.head t (i+1)) (count ℓ) 410 439 543 643 marked (letter ℓ) [544]
      (fun m => pass v win t (i*count ℓ+m)) (opens w le i) (S i) (E i) ∧
    (∀ m < count ℓ, ∀ k, opens w le i m ≤ k → k < opens w le i (m+1) → k ≤ L →
      (∀ p, Image v win t p (i*count ℓ+m) (S i m) (E i m) → ∀ site : Part → Nat, (((X).st k)).pc = site p →
        (∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) → w.At site (i*count ℓ+m) k)) ∧
    ∀ m < count ℓ, S i m ≤ L → Counts v t m (S i m) := (w.fills le).choose_spec

variable {site : Part → Nat}

theorem on_line (range : ∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) (p : Part) : marked (site p) := by
  have := range p
  cases p <;> simp only [Part.waitAt,Part.openAt,Part.closeAt,marked] at this ⊢ <;> omega

theorem one_part (range : ∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) {p p' : Part}
    (lo : p'.openAt ≤ site p) (hi : site p ≤ p'.closeAt) : p' = p := by
  have := range p
  cases p <;> cases p' <;> simp only [Part.waitAt,Part.openAt,Part.closeAt] at this lo hi ⊢ <;> omega

/-- The visit of a numbered record, its place in it, and the loop and stretch of its fill. -/
theorem locate (w : Worker v win t) (le : v.entry t ≤ L) (atK : w.At site n k) (lines : ∀ p, p.waitAt ≤ site p ∧ site p ≤ p.closeAt) :
    ∃ i, v.Within t i k ∧ ∃ m < count ℓ, n = i*count ℓ+m ∧ opens w le i m ≤ k ∧ k < opens w le i (m+1) ∧
      ∃ (p : Part) (s : Segment), Image v win t p n s.first s.last ∧ s.contains k ∧ ((X).st k).pc = site p ∧ opens w le i m ≤ s.first ∧ Counts v t m s.first ∧
        ∀ j, opens w le i m ≤ j → j ≤ k → 439 ≤ ((X).st j).pc ∧ ((X).st j).pc < 543 ∧ (marked ((X).st j).pc → s.contains j) := by
  obtain ⟨bound,p,_,occ⟩ := id atK
  have pc := occ.pc
  have on := on_line lines p
  have lo : A 0 ≤ k := (Segments.row w.track n (Nat.zero_le _) bound).1.trans occ.lo
  obtain ⟨i,at_⟩ := v.within w.role ((v.lower t 0).trans lo) occ.live
    (show 410 ≤ ((X).st k).pc by unfold marked at on; omega) (show ((X).st k).pc ≤ 643 by unfold marked at on; omega)
  obtain ⟨S,E,all⟩ := fills w le
  obtain ⟨y,glue,counts⟩ := all i at_.bound
  obtain ⟨m,lt,c,d⟩ := y.find range at_.lo at_.hi occ.live (by rw [pc]; exact on)
  obtain ⟨low,_,_,⟨p',im⟩,_⟩ := y.row m lt
  have in' := (y.within m lt k c d occ.live).2.2 (by rw [pc]; exact on)
  have width := im.range (s := ⟨S i m,E i m⟩) in' occ.live
  rw [pc] at width
  obtain rfl := one_part lines width.1 width.2
  have eq := atK.index (glue m lt k c d occ.live p' im site pc lines)
  exact ⟨i,at_,m,lt,eq,c,d,p',⟨S i m,E i m⟩,eq ▸ im,in',pc,low,counts m lt (in'.1.trans occ.live),
    fun j a b => y.within m lt j a (b.trans_lt d) (b.trans occ.live)⟩

end Load
end Lachesis.Gemm.Iterations
