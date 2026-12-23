import Proofs.Snapshot.Fp4Gemm.StallLate

/-! # What a thread's being past a place says of the others

A thread stopped past a place has returned from what it waited for there. Past a meeting, its whole warp had come there
(`mates`); past a wait for the laps before the `n`-th of a word, those laps were paid, each payment by a thread that
had come to its place (`told`). By these steps alone, a payment of the lap that a stopped thread's parity could mistake for
the one it waits for has that thread past its wait (`StallWord.lean`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

/-- The election before a line that only the elected lane passes with a call. -/
def elections : List (Nat × Nat) := [(611,605),(244,240),(257,248),(266,258),(279,268),(291,281),(301,292),(628,624)]
theorem Role.Ok.elected {r : Role} (ok : r.Ok) : (r.legs.logs.all fun l => elections.all fun (a,b) =>
    !(l.log.any fun x => x.pc == a && x.op.isSome) || l.log.any fun x => x.pc == b && x.op.any (·.mask.isSome)) = true := by by_roles ok

variable {ℓ : KLaunch}

/-- The election before a payment. -/
theorem election_at {t : Thread ℓ} {win : Bool} {c : Slot} (hc : c ∈ tape t win) (op : c.op.isSome) {q : Nat} (line : (c.spot.pc,q) ∈ elections) :
    ∃ c' ∈ tape t win, c'.meets ∧ c'.spot = { c.spot with pc := q } := by
  /- In one leg after the other: where it has the payment, it has the election. -/
  have go {l : Leg} (hl : l ∈ (role t win).legs.logs) (place : Nat → Spot) (same : ∀ n, (place n).pc = n ∧ { place n with pc := q } = place q)
      (h : ∃ a ∈ l.log, a.op = c.op ∧ c.spot = place a.pc) : ∃ b ∈ l.log, b.op.any (·.mask.isSome) ∧ { c.spot with pc := q } = place b.pc := by
    obtain ⟨a,ha,eq,at_⟩ := h
    have := List.all_eq_true.mp (List.all_eq_true.mp (Host.kind_role t win).elected l hl) _ line
    simp only [Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at this
    obtain ⟨b,hb,pb,mask⟩ := this.resolve_left fun no => by
      have := List.any_eq_false.mp no a ha
      simp [eq,op,at_,same] at this
    exact ⟨b,hb,mask,by rw [at_,(same _).2,pb]⟩
  have back := on_tape (t := t) (win := win) (P := fun c' => c'.meets ∧ c'.spot = { c.spot with pc := q })
    (Q := fun l place => ∃ b ∈ l.log, b.op.any (·.mask.isSome) ∧ { c.spot with pc := q } = place b.pc) fun _ => by
      simp only [Leg.slots,List.mem_map]
      exact ⟨fun ⟨_,⟨a,ha,e⟩,m,at_⟩ => ⟨a,ha,by subst e; exact m,by subst e; exact at_.symm⟩,fun ⟨a,ha,m,at_⟩ => ⟨_,⟨a,ha,rfl⟩,m,at_.symm⟩⟩
  exact back.mpr ((tape_iff.mp ⟨c,hc,rfl,rfl⟩).imp (go (by simp [Legs.logs]) _ fun _ => ⟨rfl,rfl⟩) (Or.imp
    (fun ⟨i,hi,h⟩ => ⟨i,hi,h.imp (go (by simp [Legs.logs]) (⟨1,i,0,0,·⟩) fun _ => ⟨rfl,rfl⟩) (Or.imp
      (fun ⟨k,hk,h⟩ => ⟨k,hk,go (by unfold Role.bodyLeg; split_ifs <;> simp [Legs.logs]) (⟨1,i,1,k,·⟩) (fun _ => ⟨rfl,rfl⟩) h⟩)
      (go (by split_ifs <;> simp [Legs.logs]) (⟨1,i,2,0,·⟩) fun _ => ⟨rfl,rfl⟩))⟩)
    (go (by simp [Legs.logs]) (farewell t) fun _ => ⟨rfl,rfl⟩)))

variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {i j k m n u : Nat} {r : StepOut Loc} {c : Slot} {p q : Spot}

theorem Word.Real.off {w : Word} (real : w.Real ℓ) : w.off + 8 ≤ 228352 ∧ w.off % 8 = 0 := by
  cases w with
  | full | empty => simp only [Word.Real] at real; simp only [Word.off,full',empty']; omega
  | accFull => exact (by decide : 80 + 8 ≤ 228352 ∧ 80 % 8 = 0)
  | accEmpty => exact (by decide : 88 + 8 ≤ 228352 ∧ 88 % 8 = 0)
  | paired => exact (by decide : 96 + 8 ≤ 228352 ∧ 96 % 8 = 0)

/-- Thread `t` has come to place `p`. -/
def Come (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) (t : Thread ℓ) (p : Spot) : Prop :=
  ∃ (m : Nat) (c : Slot), m ≤ live t ∧ (tape t (wins t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p

theorem Come.lt {c : Slot} (h : Come live wins t p) (hc : (tape t (wins t))[m]? = some c) (lt : c.spot < p) : m < live t := by
  obtain ⟨m',c',le,hc',_,rfl⟩ := h
  exact ((sorted_index (tape_sorted t (wins t)) hc hc').1.mp lt).trans_le le

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

/-- **Past a meeting, the whole warp had come there.** -/
theorem mates (lt : m < live t) (hc : (tape t (wins t))[m]? = some c) (meets : c.meets) (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32) :
    Come live wins s c.spot := by
  have row := List.getElem?_eq_getElem (lt.trans_le (T.reach.le t))
  obtain ⟨o,ins,msg⟩ := (T.at_ lt.le hc).fires (H.valid row) meets
  obtain ⟨i,r',_,_,le,row',msg'⟩ := H.lane lt row msg cta warp
  obtain ⟨c',hc',here,valid⟩ := T.valid le row'
  obtain ⟨meets',word,_⟩ := here.offers valid msg'
  rw [(H.meeting lt row msg).1,Warp.env_meet] at word
  have count : ((v.run s).st i).meets = C.clock t m := (Loc.meet.inj word).2.2.symm
  have inside {t : Thread ℓ} {m : Nat} {c : Slot} (hc : (tape t (wins t))[m]? = some c) := (List.getElem?_eq_some_iff.mp hc).1.le
  rw [H.clock lt.le (inside hc) (T.prior lt.le),H.actual] at count
  have mine : C.clock s i = tally (tape s (wins s)) i := H.clock le (inside hc') (T.prior le)
  obtain ⟨d,hd,spot,_⟩ := same_beats (win' := wins s) H.reckoned H.host cta.symm warp.symm _ _ (tally_at hc meets)
  have hd' := tally_at hc' meets'
  rw [← mine,show C.clock s i = _ from count,hd] at hd'
  obtain rfl := Option.some.inj hd'
  refine ⟨i,d,le,hc',?_,spot.symm⟩
  cases e : d.op <;> simp [Slot.meets,e] at meets' ⊢

/-- **Past a wait for the laps before the `n`-th, each of them was paid**, by a thread that had come to its place. -/
theorem told (P : (ledger T).Projects C.H) {w : Word} (real : w.Real ℓ) (asks : Asks ℓ w n t q) (come : Come live wins t p)
    (made : Made t (wins t) q) (before : q < p) (less : k < n) {f : Seat} (hf : f ∈ due w) :
    ∃ t' p' x, Pays ℓ w k f t' p' x ∧ Come live wins t' p' := by
  obtain ⟨c,mem,op,rfl⟩ := made
  obtain ⟨m,hc⟩ := List.mem_iff_getElem?.mp mem
  have lt := come.lt hc before
  have row := List.getElem?_eq_getElem (lt.trans_le (T.reach.le t))
  have run := T.took lt.le row hc op
  obtain ⟨⟨o,sc,d,b,call,_⟩,home,_⟩ := asked (x := data ((v.run t).st m)) real asks
  rw [call] at run
  obtain ⟨_,x,shape,_⟩ := Shape.wait (H.host.mbar .own real.off.1 real.off.2) run
  obtain ⟨e,he⟩ := H.event lt (k := 1) (j := 0) (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  obtain ⟨bound,all⟩ := (P.matched C.admitted).acquired (show (ledger T).Ask w n e from ⟨real,t,c.spot,asks,m,c,lt.le,hc,op,rfl,he⟩)
  obtain ⟨_,⟨_,_,_,t',p',x,pay,m',c',le,hc',op',spot,_⟩,_⟩ := all k (by omega) f hf
  exact ⟨t',p',x,pay,m',c',le,hc',op',spot⟩

end Halt
end Lachesis.Fp4
