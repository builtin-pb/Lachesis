import Proofs.Snapshot.Fp8Gemm.Moves.Warp
import Proofs.Snapshot.Fp8Gemm.Moves.Crossed
import Proofs.Snapshot.Fp8Gemm.Inputs.Conclusion

/-! # What the waits of the input ring lack

A leading MMA lane stopped at fill `n` lacks a delivery to that slot at fill `n` or an earlier one, provided nobody of
its warp is known to have committed that fill. A loader lane stopped at fill `n` lacks a return of an earlier fill of
its slot. A loader warp or an MMA warp whose lanes have all gone past a fill owes nothing for it. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Traffic Prologue Iterations Inputs

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {t : Thread ℓ} {x : Actor} {r : Fin 4} {p : Fin 2} {l : Fin 32} {n m i k : Nat}
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v y) k

include f in
/-- An event kept in the stall is no further along its lane, in warp meetings, than a mate stopped at a wait. -/
theorem crossed {y t : Thread ℓ} {j : Nat} {e : {e // C.D e}} (cta : t.1 = y.1) (warp : t.2.val/32 = y.2.val/32)
    (held : Project.Held C.H y j e) (live : j < (C.runs y).length) (wait : C.Waiting t k)
    (quiet : Trace.meeting program.body (S(t,k)).pc = false) : C.clock y j ≤ C.clock t k := by
  have index := v.index
  rw [f.aligned] at index
  rw [f.actual] at quiet
  exact Stall.crossed (Halt.whole h) index cta warp held live straight wait quiet

theorem same_cta {y : Thread ℓ} (here : InCluster ℓ u t) (there : InCluster ℓ u y)
    (rank : ℓ.clusters.rank t.1 = ℓ.clusters.rank y.1) (h : Host ℓ program a b c) : t.1 = y.1 := by
  have lt := h.rank_lt y.1
  exact Fin.ext ((home (r := ⟨_,lt⟩) here rank h).symm.trans (home (r := ⟨_,lt⟩) there rfl h))

set_option maxRecDepth 64000 in
theorem quiet : Trace.meeting program.body 900 = false ∧ ∀ p : Load.Part, Trace.meeting program.body p.waitAt = false :=
  ⟨by by_reduction,fun p => by cases p <;> by_reduction⟩

/-- A pair's commit returns every slot of the pair. -/
theorem own (r : Fin 4) : Seat.release (group r) ∈ (dues (.empty r)).due := (back r (group r)).mpr (by revert r; decide)

/-- The side of its pair on which a rank's `B` lands. -/
def other (r : Fin 4) : Fin 2 := ⟨1-r.val%2,by omega⟩
theorem sends_other : ∀ r, source (group r) .B (other r) = r := by decide

section
variable (team : Workers v u win)
include f team

theorem full_owed (w : Mma.Worker v win t) (here : InCluster ℓ u t) (rank : ℓ.clusters.rank t.1 = lead p)
    (atK : w.At 900 n k) (wait : C.Waiting t k)
    (apart : ∀ y (w' : Mma.Worker v win y) j, y.1 = t.1 → w'.At 997 n j → j < (C.runs y).length → C.clock t k < C.clock y j) :
    ∃ m ≤ n/8, (ledger v u win).Missing (Channel.full p,Inputs.slot n) m := by
  have row := atK.wait
  have eq : bytes t.1 (8*(n%8)) 8 = location ℓ u (Channel.full p,Inputs.slot n) := by
    simp only [location,Inputs.rank,offset,home here rank h,Nat.zero_add,Inputs.slot]
  rw [eq] at row
  obtain ⟨m,lt,no⟩ := C.owed (projects team) (d := size (.full p)) (w := (Channel.full p,Inputs.slot n)) (n := n/8+1) rfl
    (account team).object_at wait row (fun _ => by
      refine ⟨.arm,Finset.mem_insert_self ..,?_⟩
      rintro ⟨e,_,paid⟩
      cases paid with
      | arm w' src hit pos =>
      obtain ⟨q,i,read,stamp,_⟩ := armWait hit pos
      have ask : (ledger v u win).Ask (Channel.empty (lead p),Inputs.slot n) (n/8+1) q :=
        Asked.empty w' src.cluster src.atRank read stamp
      obtain ⟨le,all⟩ := (matched team).acquired ask
      obtain ⟨e',⟨_,paid⟩,_⟩ := all (n/8) (by omega) (.release p) ((back (lead p) p).mpr ((by decide : ∀ p, (lead p).val ∈ returned (lead p)) p))
      replace paid : Paid v u win (turn (Inputs.slot n) (n/8)) _ _ _ := paid
      rw [unturn] at paid
      cases paid with
      | release w'' src' visit _ pos' =>
      have cta := same_cta here src'.cluster (rank.trans src'.atRank.symm) h
      have live := v.index.record (e := e') (by rw [pos']; rfl)
      have := crossed f cta (w.role.mma_warp.trans w''.role.mma_warp.symm) (v.index.heldUnit (v.run _) pos') live
        wait (by rw [atK.pc]; exact quiet.1)
      have := apart _ w'' _ cta.symm visit live
      omega)
  exact ⟨m,by omega,no⟩

theorem empty_owed (w : Load.Worker v win t) (here : InCluster ℓ u t) (rank : ℓ.clusters.rank t.1 = r)
    (atK : w.At Load.Part.waitAt n k) (wait : C.Waiting t k)
    (apart : ∀ y (w' : Load.Worker v win y) j, y.1 = t.1 → w'.At Load.Part.right n j → j < (C.runs y).length →
      C.clock t k < C.clock y j) :
    ∃ m < n/8, (ledger v u win).Missing (Channel.empty r,Inputs.slot n) m := by
  have row := atK.wait
  have eq : bytes t.1 (64+8*(n%8)) 8 = location ℓ u (Channel.empty r,Inputs.slot n) := by
    simp only [location,Inputs.rank,offset,home here rank h,Inputs.slot]
  rw [eq] at row
  refine C.owed (projects team) (d := size (.empty r)) (w := (Channel.empty r,Inputs.slot n)) (n := n/8) rfl
    (account team).object_at wait row (fun _ => ?_)
  refine ⟨.release (group r),own r,?_⟩
  rintro ⟨e,_,paid⟩
  replace paid : Paid v u win (turn (Inputs.slot n) (n/8)) _ _ _ := paid
  rw [unturn] at paid
  cases paid with
  | release w' src hit _ pos =>
  obtain ⟨q,i,read,stamp,_⟩ := hit.before pos
  have read : w'.At 900 (turn (Inputs.slot n) (n/8)) i := by rwa [unturn]
  have ask : (ledger v u win).Ask (Channel.full (group r),Inputs.slot n) (n/8+1) q :=
    Asked.full w' src.cluster src.atRank read stamp
  obtain ⟨le,all⟩ := (matched team).acquired ask
  obtain ⟨e',⟨_,paid⟩,_⟩ := all (n/8) (by omega) (.copy .B (other r)) (due (group r) .B (other r))
  replace paid : Paid v u win (turn (Inputs.slot n) (n/8)) _ _ _ := paid
  rw [unturn] at paid
  cases paid with
  | copy w'' src' visit pos' =>
  have self := sends_other r
  have cta := same_cta here src'.cluster (rank.trans (self ▸ src'.atRank).symm) h
  have live := v.index.record (e := e') (by rw [pos']; rfl)
  have pc : (S(t,k)).pc = 444 ∨ (S(t,k)).pc = 500 := by
    obtain ⟨_,p,_,occ⟩ := atK
    rw [occ.pc]; cases p <;> simp [Load.Part.waitAt,Load.Part.openAt]
  have := crossed f cta (w.role.loader_warp.trans w''.role.loader_warp.symm) (v.index.heldUnit (v.run _) pos') live
    wait (by obtain ⟨_,p,_,occ⟩ := atK; rw [occ.pc]; exact quiet.2 p)
  have := apart _ w'' _ cta.symm visit live
  omega

end

/-- A lane has gone past its part of fill `n`. -/
def Load.Passed (f : Halt v u) (win : Nat → Nat → Fin 32) (x : Actor) (n : Nat) : Prop :=
  ∀ w : Load.Worker v win (T x),
    (Iterations.Load.charge x.1.1 (won win (T x)) → ∃ k < f.stop x, w.At Load.Part.armAt n k) ∧
    (won win (T x) → ∀ d : Input, ∃ k < f.stop x, w.At (fun p => p.copy (ℓ.clusters.rank (T x).1) d) n k)

def Mma.Passed (f : Halt v u) (win : Nat → Nat → Fin 32) (x : Actor) (n : Nat) : Prop :=
  ∀ w : Mma.Worker v win (T x), won win (T x) → ∃ k < f.stop x, w.At 997 n k

set_option maxRecDepth 64000 in
theorem unguarded (p : Load.Part) (r : Nat) (d : Input) : program.body[p.copy r d]?.any (fun l => l.1.isNone) := by
  unfold Load.Part.copy
  rcases Nat.mod_two_eq_zero_or_one r with e|e <;> rw [e] <;> clear e <;>
    rcases d with k|_ <;> (try fin_cases k) <;> cases p <;> by_reduction

theorem lead_task : ∀ p : Fin 2, job (lead p) (0 : Fin 8) = .work .mma := by decide

theorem elected (win : Nat → Nat → Fin 32) (r : Fin 4) (w : Fin 8) :
    ∃ l, Sender u win r (T ((r,w),l)) := by
  let t := T ((r,w),0)
  have cta (l) : (T ((r,w),l)).1 = t.1 := rfl
  refine ⟨win t.1 w,local_to h u _,place_rank h u _,?_⟩
  simp only [won,place_lane,place_warp,beq_iff_eq]
  rfl

theorem armed (w : Load.Worker v win (T x)) (atK : w.At Load.Part.armAt n k) (lt : k < f.stop x) :
    ∃ e, v.name e = .own (T x) k 0 0 := by
  obtain ⟨_,p,im,now⟩ := atK
  obtain ⟨_,sent,_⟩ := im.credit now.lo now.hi now.live now.pc
  have row := List.getElem?_eq_getElem (f.record lt)
  obtain ⟨b,out⟩ := sent.arrive row (h.barrier layout .here (by omega) (by omega)) (by decide) (by decide)
  rw [out] at row
  exact f.event lt row (k := 0) (m := 0) rfl

theorem copied {d : Input} {side : Fin 2} (w : Load.Worker v win (T x)) (src : Sender u win (source p d side) (T x))
    (atK : w.At (fun z => z.copy (ℓ.clusters.rank (T x).1) d) n k) (lt : k < f.stop x) :
    ∃ e, v.name e = .unit (T x) k (which p d side) 2 := by
  have live := f.record lt
  have row := List.getElem?_eq_getElem live
  obtain ⟨_,z,_,now⟩ := atK
  obtain ⟨g,dst,sr,cs,mb,cm,site⟩ := z.source (ℓ.clusters.rank (T x).1) d
  have plain := unguarded z (ℓ.clusters.rank (T x).1) d
  rw [site] at plain
  obtain rfl : g = none := by simpa using plain
  have pc : (S(T x,k)).pc = z.copy (ℓ.clusters.rank (T x).1) d := now.pc
  rw [← pc] at site
  have step := (C.tape (T x)).step row
  rw [← f.actual] at step
  have run : Took ((ℓ.prog program).env (T x)) (S(T x,k)) (.cpBulk .cluster (.sp .global) dst sr (.tile [cs]) (some mb) cm true)
      (C.runs (T x))[k] ((C.tape (T x)).st (k+1)) := by
    rw [f.actual] at step site ⊢
    unfold Valid at step
    rw [show ((ℓ.prog program).env (T x)).code[((C.tape (T x)).st k).pc]? = _ from site] at step
    rcases post_of_step step with ok|⟨bad,_⟩
    · exact ok.2
    simp [Guard.eval] at bad
  obtain ⟨_,d',i,_,at_,_,_,_,_,issued,size,contents⟩ := boxAt h (v.run (T x)) (v.start (T x)) live.le site run
  have within := z.copy_within (ℓ.clusters.rank (T x).1) d
  obtain rfl : d' = d := Load.Part.copy_inj at_.sent src.sends
    ((z.kind at_ (by rw [pc]; unfold Load.Part.armAt at within; omega) (by rw [pc]; exact within.2.le) site).1.symm.trans pc)
  have index := (List.getElem?_eq_some_iff.mp (Inputs.sends p d' side).2).1
  rw [src.atRank] at size
  have at_ := List.getElem?_eq_getElem (size ▸ index)
  obtain ⟨q,_,ps,ls,ld,lf,b,y,_,shape,_⟩ := contents _ _ at_
  obtain ⟨e,he⟩ := f.event (k := 0) (m := which p d' side) lt row (ev := .issue .bulkMb) (by
    rw [issued]; simp [size ▸ index])
  exact v.units he row (j := 2) (by rw [at_,Option.bind_some,shape]; rfl)

theorem released (w : Mma.Worker v win (T x)) (atK : w.At 997 n k) (lt : k < f.stop x)
    (goes : (Iterations.returned (ℓ.clusters.rank (T x).1))[m]? = some i) : ∃ e, v.name e = .unit (T x) k m 0 := by
  have row := List.getElem?_eq_getElem (f.record lt)
  obtain ⟨kind,size,signal⟩ := atK.commit.2.2 _ row
  obtain ⟨b,at_⟩ := signal (show (recipients ℓ (T x).1 (64+8*(n%8)))[m]? = some _ by rw [recipients,List.getElem?_map,goes]; rfl)
  have small := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨e,he⟩ := f.event (k := 0) (m := m) lt row (ev := .issue .commit) (by rw [kind]; simp [small])
  exact v.units he row (j := 0) (by rw [at_]; rfl)

section
variable (team : Workers v u win)
include f team

theorem full_paid (all : ∀ r l, Load.Passed f win (loader r l) n) (p : Fin 2) :
    ¬(ledger v u win).Missing (Channel.full p,Inputs.slot n) (n/8) := by
  rintro ⟨z,due,no⟩
  apply no
  have role (r l) : View.assigned (T (loader r l)) .loader := place_job h u (loader r l)
  cases z with
  | arm =>
    obtain ⟨l,src⟩ := elected (h := h) (u := u) win (lead p) 2
    have w := team.load _ (local_to h u _) (role (lead p) l)
    obtain ⟨k,lt,at_⟩ := (all (lead p) l w).1 (Bool.and_eq_true_iff.mpr ⟨by simp [loader,lead],src.elected⟩)
    obtain ⟨e,he⟩ := armed f w at_ lt
    exact ⟨e,due,Paid.arm w src (by rwa [unturn]) he⟩
  | copy d side =>
    obtain ⟨l,src⟩ := elected (h := h) (u := u) win (source p d side) 2
    have w := team.load _ (local_to h u _) (role (source p d side) l)
    obtain ⟨k,lt,at_⟩ := (all (source p d side) l w).2 src.elected d
    obtain ⟨e,he⟩ := copied f w src at_ lt
    exact ⟨e,due,Paid.copy w src (by rwa [unturn]) he⟩
  | release p' =>
    have : Seat.release p' ∈ insert Seat.arm pieces := due
    simp [pieces] at this

theorem empty_paid (all : ∀ p l, Mma.Passed f win ((lead p,0),l) n) (r : Fin 4) :
    ¬(ledger v u win).Missing (Channel.empty r,Inputs.slot n) (n/8) := by
  rintro ⟨z,due,no⟩
  apply no
  cases z with
  | release p =>
    obtain ⟨l,src⟩ := elected (h := h) (u := u) win (lead p) 0
    have w := team.multiply (T ((lead p,0),l)) (local_to h u _)
      ((place_job h u _).trans (lead_task p)) (by rw [place_rank]; simp [lead])
    obtain ⟨k,lt,at_⟩ := all p l w src.elected
    obtain ⟨m,goes⟩ := List.getElem?_of_mem ((back r p).mp due)
    obtain ⟨e,he⟩ := released f w at_ lt (by rw [src.atRank]; exact goes)
    exact ⟨e,due,Paid.release w src (by rwa [unturn]) goes he⟩
  | arm => have : Seat.arm ∈ returns r := due; unfold returns at this; split at this <;> simp at this
  | copy d s => have : Seat.copy d s ∈ returns r := due; unfold returns at this; split at this <;> simp at this

end

end Lachesis.Gemm.Moves
