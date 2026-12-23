import Proofs.Snapshot.Fp8Gemm.Moves.Begin
import Proofs.Snapshot.Fp8Gemm.Moves.Rest

/-! # Every warp ends

After the last visit the loaders wait once more for each stage of the input ring, which every leading MMA warp has
returned, and the output warps leave at once. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
local notation "K" => Iterations.count ℓ

variable {C : Stall (ℓ.prog program)} {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {p : Fin 2} {x : Actor} {l : Fin 32} {i j k n : Nat} {d : Client} (team : Workers v u win)
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

include f

/-- All lanes that read replies have the stream's last visit. -/
theorem last_visit (s : Start f (f.stream.extra+1)) (hx : x ∈ readers) : (v.book (T x)).last = f.stream.extra := by
  obtain ⟨le,past⟩ := s.retired f.stream.extra (Nat.lt_succ_self _) x hx
  exact ((f.agreed hx le past).2.mpr rfl).symm

omit f in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem rest_sites : onlyAt 644 714 [649,658,667,676,685,694,703,712] program.body ∧
    (List.range' 644 70).all (fun p => !Trace.meeting program.body p) ∧ Interval.check ⟨0,643,[]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction⟩

omit f in
set_option maxRecDepth 64000 in
theorem exits : program.body.length = 1855 ∧ onlyAt 1853 1855 [] program.body ∧
    (List.range' 1853 2).all (fun p => !Trace.meeting program.body p) := ⟨by by_reduction,by by_reduction,by by_reduction⟩

/-- A waiting lane past its loop is within its role's lines. -/
theorem role_lines (role : View.assigned (T x) d) (wait : C.Waiting (T x) (f.stop x)) (past : 372 < S(x,f.stop x).pc) :
    S(x,f.stop x).pc ≤ (Job.work d).finish ∧ S(x,f.stop x).pc < 1853 := by
  have low : S(x,f.stop x).pc < 1853 := by
    by_contra! high
    have step := (C.tape (T x)).step (List.getElem?_eq_getElem (C.record wait))
    obtain ⟨_,_,_,site,_⟩ := Warp.stepFacts step
    rw [← f.actual] at site
    have small : S(x,f.stop x).pc < program.body.length := (List.getElem?_eq_some_iff.mp site).1
    rw [exits.1] at small
    obtain ⟨_,join|bad⟩ := held f exits.2.1 high small
    · have := join.meets
      rw [← f.actual] at this
      have no := List.all_eq_true.mp exits.2.2 S(x,f.stop x).pc (List.mem_range'.mpr ⟨S(x,f.stop x).pc-1853,by omega,by omega⟩)
      simp [this] at no
    cases bad
  have row := List.getElem?_eq_getElem (C.record wait)
  have some := C.blocks wait row
  obtain ⟨_,g⟩ := (v.log (T x)).chose
  have := (g.range past low row (by intro e; rw [e] at some; simp [Blocks] at some)).2.2
  unfold View.assigned at role
  rw [role] at this
  exact ⟨this,low⟩

include team in
theorem loader_ends (s : Start f (f.stream.extra+1)) (r : Fin 4) (l : Fin 32) :
    ¬C.Waiting (T (loader r l)) (f.stop (loader r l)) := by
  intro wait
  have role := loader_role (h := h) (u := u) r l
  have w := load_worker team r l
  have last := last_visit f s role.reader
  have reach := s.reach role
  rw [← last] at reach
  have cut := (f.cursor (loader r l)).bound
  have enter := leaving (v := v) role (w.seen _ rfl rfl)
  have start := (enter (reach.trans cut)).1
  have low := (v.run (T (loader r l))).past_head rest_sites.2.2 (by rw [start]; decide) reach cut
  have high := (role_lines f role wait (by omega)).1
  change _ ≤ 713 at high
  obtain ⟨_,join|site⟩ := held f (x := loader r l) rest_sites.1 low (Nat.lt_succ_of_le high)
  · have := join.meets
    rw [← f.actual] at this
    have no := List.all_eq_true.mp rest_sites.2.1 S(loader r l,f.stop (loader r l)).pc
      (List.mem_range'.mpr ⟨S(loader r l,f.stop (loader r l)).pc-644,by omega,by omega⟩)
    simp [this] at no
  obtain ⟨j,hj,pc⟩ : ∃ j < 8, S(loader r l,f.stop (loader r l)).pc = 649+9*j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    exact ⟨(S(loader r l,f.stop (loader r l)).pc-649)/9,by omega,by omega⟩
  have row := Rest.query enter reach cut hj pc
  rw [last] at row
  set n := (f.stream.extra+1)*K+j with hn
  have pos := positive h
  have eq : bytes (T (loader r l)).1 (64+8*(n%8)) 8 = Inputs.location ℓ u (Inputs.Channel.empty r,Inputs.slot n) := by
    simp only [Inputs.location,Inputs.rank,Inputs.offset,Inputs.slot]
    rfl
  rw [eq] at row
  obtain ⟨m,less,miss⟩ := C.owed (projects team) (d := size (.empty r)) (w := (Channel.empty r,Inputs.slot n)) (n := n/8) rfl
    (account team).object_at wait row (fun _ => by
      refine ⟨.release (group r),own r,?_⟩
      rintro ⟨e,_,paid⟩
      replace paid : Paid v u win (Inputs.turn (Inputs.slot n) (n/8)) _ _ _ := paid
      rw [unturn] at paid
      cases paid with
      | @release t k _ p r _ w' src hit _ pos' =>
      have bound := hit.bound
      obtain ⟨y,rfl⟩ := place_covers h src.cluster
      have hy : y ∈ readers := w'.role.reader
      rw [last_visit f s hy] at bound
      omega)
  refine empty_paid f team (n := Inputs.turn (Inputs.slot n) m) (fun p l => ?_) r (by rwa [same_slot,lap])
  have role' := leader_role (h := h) (u := u) p l
  have small : Inputs.turn (Inputs.slot n) m < (f.stream.extra+1)*K := by
    unfold Inputs.turn; simp only [Inputs.slot]; omega
  exact (spent f (win := win) (by rw [last_visit f s role'.reader]) (s.reach role') _ small).2 role'

/-- An output lane has nothing left to wait for. -/
theorem output_ends (s : Start f (f.stream.extra+1)) (y : Fin 4 × Fin 32) : ¬C.Waiting (T (crew r y)) (f.stop (crew r y)) := by
  intro wait
  have role := crew_role (h := h) (u := u) (r := r) y
  have last := last_visit f s role.reader
  have reach := s.reach role
  rw [← last] at reach
  have cut := (f.cursor (crew r y)).bound
  obtain ⟨_,z,_⟩ := v.turns (T (crew r y)) role (alive f _)
  have start : S(crew r y,v.head (T (crew r y)) ((v.book (T (crew r y))).last+1)).pc = 1853 := z.visits.exit (reach.trans cut)
  have low := (v.run (T (crew r y))).past_head (Reader.separated .output).2.1 (Nat.lt_of_lt_of_eq (by decide : 1852 < 1853) start.symm) reach cut
  have high := (role_lines f role wait (lt_trans (by decide) low)).2
  change 1852 < _ at low
  omega

end Lachesis.Gemm.Moves
