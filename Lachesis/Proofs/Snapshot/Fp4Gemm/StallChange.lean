import Proofs.Snapshot.Fp4Gemm.StallAlloc
import Proofs.Snapshot.Fp4Gemm.HandleStops

/-! # Who changes an allocator, and who writes the pair's byte

A CTA's allocator is changed by the one grant of its pair, made by the even CTA's lane 0, and by its own lane 0's return of the
permit and free. The pair's hand-over byte is set by the even CTA's lane 0 and emptied by the odd one's. There are no other changes
(`change`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t s : Thread ℓ} {win : Bool} {σ z : State} {r : StepOut Loc} {i : Instr Nat} {u : Nat} {c : Slot}

def tensorLines : List Nat := [643,872,881]

theorem call_tensor {rank tid c i k p : Nat} {x : Nat → Nat} : (Tensor.away (call ℓ rank tid c i k x p) || draws (call ℓ rank tid c i k x p) || tensorLines.contains p) = true := by
  unfold call
  split_ifs
  · unfold prologue; split <;> rfl
  · unfold loader; split <;> rfl
  · unfold multiplier; split <;> rfl
  · unfold epilogue; split <;> rfl

/-! ## Where the three steps are -/

/-- Warp 0's in its head and in its tail; no other leg, and no other warp, has them. -/
theorem steps_iff {p : Spot} (line : p.pc ∈ tensorLines) : Made t win p ↔ kind t = 0 ∧ (p = ⟨0,0,0,0,643⟩ ∨ p = farewell t 872 ∨ p = farewell t 881) := by
  constructor
  · intro made
    simp only [tensorLines,List.mem_cons,List.not_mem_nil,or_false] at line
    rcases line with e | e | e <;> locate made e with h
    exacts [⟨h.2,.inl h.1⟩,⟨h.2,.inr (.inl h.1)⟩,⟨h.2,.inr (.inr h.1)⟩]
  · rintro ⟨zero,rfl | rfl | rfl⟩
    · exact (made_iff (by decide)).mpr (.inl ⟨rfl,by simp [Role.inHead,role,zero]⟩)
    all_goals exact (made_iff (by simp only [farewell]; decide)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,zero,farewell]⟩))

theorem first_lane (zero : kind t = 0) (lane : t.2.val % 32 = 0) : t.2.val = 0 := by
  unfold kind at zero; split_ifs at zero <;> omega

abbrev grantAt : Spot := ⟨0,0,0,0,643⟩

variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {e : {e // C.D e}} {m k b : Nat}

/-- A record of thread `t` at place `p`. -/
structure Row (T : Tale v live wins) (t : Thread ℓ) (p : Spot) (m : Nat) (r : StepOut Loc) : Prop where
  le : m ≤ live t
  row : (C.runs t)[m]? = some r
  slot : ∃ c : Slot, (tape t (wins t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p
  run : Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t p (data ((v.run t).st m))) r ((v.run t).st (m+1))

section
variable {T : Tale v live wins} {p q : Spot} {m' : Nat} {r' : StepOut Loc}

theorem Row.did (a : Row T t p m r) (ok : ((v.run t).st (m+1)).fault = false) : Did T t p m r := ⟨a.row,a.slot,a.run,ok⟩

theorem Row.same (a : Row T t p m r) (b : Row T t p m' r') : m = m' ∧ r = r' := by
  obtain ⟨c,hc,_,sc⟩ := a.slot; obtain ⟨c',hc',_,sc'⟩ := b.slot
  obtain rfl := (T.order hc hc').2.mp (sc.trans sc'.symm)
  exact ⟨rfl,Option.some.inj (a.row.symm.trans b.row)⟩

/-- A thread's record at an earlier place of its tape. -/
theorem Row.before (a : Row T t p m r) (made : Made t (wins t) q) (lt : q < p) : ∃ m' r', m' < m ∧ Row T t q m' r' := by
  obtain ⟨c,hc,_,rfl⟩ := a.slot
  obtain ⟨m',r',less,d⟩ := Fp4.before T a.le hc made lt
  exact ⟨m',r',less,(less.trans_le a.le).le,d.row,d.slot,d.took⟩

theorem Row.lt (a : Row T t p m r) (b : Row T t q m' r') (h : p < q) : m < m' := by
  obtain ⟨c,hc,_,sc⟩ := a.slot; obtain ⟨c',hc',_,sc'⟩ := b.slot
  exact (T.order hc hc').1.mp (sc ▸ sc' ▸ h)

end

/-- One change of an allocator's word, or of a pair's byte: the grant, lane 0's return of the permit and its free, and the two writes
of the byte. -/
inductive Change (T : Tale v live wins) (e : {e // C.D e}) : Loc → Prop
  | grant {u : Nat} {t : Thread ℓ} {m st b : Nat} {w : Val} {r} (lane : t.2.val = 0) (even : rank t = 0) (at_ : Row T t grantAt m r)
      (home : st = 2 ∧ t.1.val = u ∨ st = 3 ∧ other t = u) (name : v.name e = .own t m st 0)
      (ev : C.H.ev e = .own t (t,m) st (.acc ⟨[.alloc u],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩)) : Change T e (.alloc u)
  | yield {u : Nat} {t : Thread ℓ} {m : Nat} {w : Val} {r} (lane : t.2.val = 0) (at_ : Row T t (farewell t 872) m r) (home : t.1.val = u)
      (name : v.name e = .own t m 2 0) (ev : C.H.ev e = .own t (t,m) 2 (.acc ⟨[.alloc u],.rmw .weak .relinquish none w⟩)) : Change T e (.alloc u)
  | free {u : Nat} {t : Thread ℓ} {m : Nat} {w : Val} {r} (lane : t.2.val = 0) (at_ : Row T t (farewell t 881) m r) (home : t.1.val = u)
      (name : v.name e = .own t m 2 0) (ev : C.H.ev e = .own t (t,m) 2 (.acc ⟨[.alloc u],.rmw .weak (.dealloc 0 16) none w⟩)) : Change T e (.alloc u)
  | gives {c : Nat} {t : Thread ℓ} {m b : Nat} {r} (lane : t.2.val = 0) (home : 2 * pair t = c) (even : rank t = 0) (at_ : Row T t grantAt m r)
      (name : v.name e = .own t m 6 0) (ev : C.H.ev e = .own t (t,m) 6 (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) (b+1)⟩)) : Change T e (.hand c)
  | takes {c : Nat} {t : Thread ℓ} {m : Nat} {r} (lane : t.2.val = 0) (home : 2 * pair t = c) (odd : rank t = 1) (at_ : Row T t grantAt m r)
      (name : v.name e = .own t m 4 0) (ev : C.H.ev e = .own t (t,m) 4 (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) 0⟩)) : Change T e (.hand c)

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

/-- **Every write of an allocator or of a pair's byte is one of these.** -/
theorem change {l : Loc} (kinds : (∃ u, l = .alloc u) ∨ ∃ u, l = .hand u) (wr : C.H.Writes e) (real : ¬C.H.IsInit e) (at_ : C.H.In e l) : Change T e l := by
  obtain ⟨t,m,r,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  have le : m ≤ live t := by
    by_contra! past
    obtain ⟨o,_,_,bad⟩ := T.reach.stray e t m _ pos past wr at_
    rcases kinds with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases bad
  obtain ⟨c,r',row',hc,op,took⟩ := T.placed pos le
  cases row.symm.trans row'
  have held : Tensor.held l := by rcases kinds with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  have line : c.spot.pc ∈ tensorLines := by
    have := call_tensor (ℓ := ℓ) (rank := rank t) (tid := t.2.val) (c := pair t) (i := c.spot.i) (k := stepAt (role t true) ℓ c.spot) (p := c.spot.pc)
      (x := data ((v.run t).st m))
    change (Tensor.away (callAt t c.spot (data ((v.run t).st m))) || draws (callAt t c.spot (data ((v.run t).st m))) || _) = true at this
    simp only [Bool.or_eq_true,List.contains_iff_mem] at this
    rcases this with (a | a) | a
    · rw [Tensor.only held hit took] at a; cases a
    · rcases kinds with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact ((draws_cells a took hit).elim (fun a => (a _).1 rfl) nofun).elim
      · refine ((alone.quiet ?_ took) hit).elim
        generalize callAt t c.spot (data ((v.run t).st m)) = i at a
        cases i <;> first | rfl | cases a
    · exact a
  obtain ⟨zero,spots⟩ := (steps_iff line).mp ⟨c,List.mem_of_getElem? hc,op,rfl⟩
  have R : Row T t c.spot m r := ⟨le,row,⟨c,hc,op,rfl⟩,took⟩
  have good := heads_touch (by rcases spots with e | e | e <;> rw [e] <;> rfl) took (H.clean le) hit
  have own (alone : r.unit = []) := staged_write v row alone pos wr at_
  have no (n : Nat) : l ≠ ((ℓ.prog program).env t).meet n := by rcases kinds with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Warp.env_meet]
  generalize c.spot = p at spots R
  rcases spots with rfl | rfl | rfl
  · obtain ⟨alone,all⟩ := H.host.grant good R.run
    obtain ⟨k,j,x,occ,wr,mem,name,ev⟩ := own alone
    obtain ⟨rfl,lane,g⟩ := all occ wr mem (no _)
    have lane := first_lane zero lane
    cases g with
    | take even home => exact .grant lane even R home name ev
    | cell away => rcases kinds with ⟨u,e⟩ | ⟨u,e⟩ <;> [exact ((away u).1 e).elim; exact ((away u).2.1 e).elim]
    | set even => exact .gives lane rfl even R name ev
    | clear odd => exact .takes lane rfl odd R name ev
    | save _ mem => obtain ⟨_,_,rfl⟩ := mem_bytes.mp mem; rcases kinds with ⟨_,e⟩ | ⟨_,e⟩ <;> cases e
  · obtain ⟨mt,x₁,w,blk,rfl⟩ := H.host.quit good R.run
    obtain ⟨k,j,x,occ,wr,mem,name,ev⟩ := own rfl
    by_cases lane : t.2.val % 32 = 0 <;> cases blk <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,peek,lane] at occ <;> subst occ <;> first
      | (cases wr; done)
      | exact absurd (List.mem_singleton.mp mem) (no _)
      | (obtain rfl := List.mem_singleton.mp mem; exact .yield (first_lane zero lane) R rfl name ev)
  · obtain ⟨mt,x₁,x₂,w,cells,blk,rfl,cell⟩ := H.host.free good R.run
    obtain ⟨k,j,x,occ,wr,mem,name,ev⟩ := own rfl
    by_cases lane : t.2.val % 32 = 0 <;> cases blk <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,peek,lane] at occ <;> subst occ <;> first
      | (cases wr; done)
      | exact absurd (List.mem_singleton.mp mem) (no _)
      | (rcases kinds with ⟨u,e⟩ | ⟨u,e⟩ <;> [exact ((cell _ mem u).1 e).elim; exact ((cell _ mem u).2 e).elim])
      | (obtain rfl := List.mem_singleton.mp mem; exact .free (first_lane zero lane) R rfl name ev)

end Halt
end Lachesis.Fp4
