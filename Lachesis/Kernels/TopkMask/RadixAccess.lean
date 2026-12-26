import Kernels.TopkMask.RadixRecords
import Kernels.TopkMask.LaneSite

/-! # Every non-barrier event in a radix pass

The indices are the number of preceding block rendezvous in the pass
and the issuing instruction. Indexing the in-place scan by its
stage distinguishes the reads from the subsequent writes. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches}

inductive Access (t : S.Thread) (i phase d : Nat) : Nat → Nat → Ev (Option Nat × Loc) → Prop where
  | initial {a : Nat} (ha : a < 2) (v : Val) :
      Access t i phase d 0 374 (.acc ⟨Lane.sharedWord t (2048+a*4), .read .weak .ret v⟩)
  | zero (hu : t.2.2.val < 256) :
      Access t i phase d 0 381 (.acc ⟨Lane.sharedWord t (4*t.2.2.val),.write .weak 0⟩)
  | key {j : Nat} (hj : j < Lane.countVisits t) (v : Val) :
      Access t i phase d 1 (VectorPass.tag 396 412 421 (Lane.countVisits t) j)
        (.acc ⟨Lane.sharedWord t (2080 + 4*cursor 1 t.2.2.val j), .read .weak .ret v⟩)
  | unit {j u : Nat} (hj : j < Lane.countVisits t) (hu : u < 256) (v : Val) :
      Access t i phase d 1 (VectorPass.tag 405 420 429 (Lane.countVisits t) j)
        (.acc ⟨Lane.sharedWord t (4*u), .rmw (.strong (.relaxed,.relaxed) .gpu)
          (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)
  | bin (hu : t.2.2.val < 256) (v : Val) :
      Access t i phase d 2 439 (.acc ⟨Lane.sharedWord t (4*t.2.2.val),.read .weak .ret v⟩)
  | publish (hu : t.2.2.val < 256) (n : Nat) (v : Val) :
      Access t i phase d 2 442 (.acc ⟨stateWord t (Scan.offset t ((4*i+d)%3)),
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [n%2^32] 4) (some .ret) v⟩)
  | clear (hc : t.2.1.val % 3 = 0) (hu : t.2.2.val < 256) :
      Access t i phase d 2 452 (.acc ⟨stateWord t (Scan.offset t ((4*i+d+1)%3)),.write .weak 0⟩)
  | release (hu : t.2.2.val = 0) : Access t i phase d 3 456 (.fence (.thread .acqRel .gpu))
  | mark (hu : t.2.2.val = 0) (v : Val) :
      Access t i phase d 3 458 (.acc ⟨stateWord t 3080,.rmw (.strong (.relaxed,.relaxed) .gpu)
        (.atom (.alu (.add 32)) [1] 4) none v⟩)
  | test (hu : t.2.2.val = 0) (v : Val) :
      Access t i phase d 3 462 (.acc ⟨stateWord t 3080,.read (.strong .acquire .gpu)
        (.test (.cmp .lt 32 true (3*(phase+d+2)) true)) v⟩)
  | wait (hu : t.2.2.val = 0) (v : Val) :
      Access t i phase d 3 462 (.acc ⟨stateWord t 3080,.read (.strong .acquire .gpu)
        (.wait (.cmp .lt 32 true (3*(phase+d+2)) true)) v⟩)
  | copy (hu : t.2.2.val < 256) (v : Val) :
      Access t i phase d 5 466 (.acc ⟨stateWord t (Scan.offset t ((4*i+d)%3)),.read .weak .ret v⟩)
  | seed (hu : t.2.2.val < 256) (n : Nat) :
      Access t i phase d 5 467 (.acc ⟨Lane.sharedWord t (1024+4*t.2.2.val),.write .weak (n%2^32)⟩)
  | self {a : Nat} (ha : a < 8) (hu : t.2.2.val < 256) (v : Val) :
      Access t i phase d (6+2*a) (Scan.pc a+3)
        (.acc ⟨Lane.sharedWord t (1024+4*t.2.2.val),.read .weak .ret v⟩)
  | other {a : Nat} (ha : a < 8) (hu : t.2.2.val+2^a < 256) (v : Val) :
      Access t i phase d (6+2*a) (Scan.pc a+5)
        (.acc ⟨Lane.sharedWord t (1024+4*(t.2.2.val+2^a)),.read .weak .ret v⟩)
  | update {a : Nat} (ha : a < 8) (hu : t.2.2.val < 256) (n : Nat) :
      Access t i phase d (7+2*a) (Scan.pc a+9)
        (.acc ⟨Lane.sharedWord t (1024+4*t.2.2.val),.write .weak (n%2^32)⟩)
  | default (hu : t.2.2.val = 0) {a : Nat} (ha : a < 2) (n : Nat) :
      Access t i phase d 22 559
        (.acc ⟨Lane.sharedWord t (2056+a*4),.write .weak (if a = 0 then 0 else n%2^32)⟩)
  | vote (hu : t.2.2.val < 256) (v : Val) :
      Access t i phase d 23 563 (.acc ⟨Lane.sharedWord t (1024+4*t.2.2.val),.read .weak .ret v⟩)
  | next (hu : t.2.2.val+1 < 256) (v : Val) :
      Access t i phase d 23 566 (.acc ⟨Lane.sharedWord t (1024+4*(t.2.2.val+1)),.read .weak .ret v⟩)
  | winner (hu : t.2.2.val < 256) {a : Nat} (ha : a < 2) (n : Nat) :
      Access t i phase d 23 572 (.acc ⟨Lane.sharedWord t (2056+a*4),
        .write .weak ((if a = 0 then t.2.2.val else n)%2^32)⟩)
  | read (hu : t.2.2.val = 0) {a : Nat} (ha : a < 2) (v : Val) :
      Access t i phase d 24 575 (.acc ⟨Lane.sharedWord t (2056+a*4),.read .weak .ret v⟩)
  | result (hu : t.2.2.val = 0) {a : Nat} (ha : a < 2) (n : Nat) :
      Access t i phase d 24 578 (.acc ⟨Lane.sharedWord t (2048+a*4),.write .weak (n%2^32)⟩)

variable {t : S.Thread} {i phase d b pc j k : Nat} {e : Ev (Option Nat × Loc)} {z : Record}

theorem Access.layout (h : Access t i phase d b pc e) :
    (∃ o op, o % 4 = 0 ∧ o+4 ≤ 3104 ∧ e = .acc ⟨stateWord t o,op⟩) ∨
    (∃ o op, e = .acc ⟨Lane.sharedWord t o,op⟩) ∨ ∃ f, e = .fence f := by
  cases h
  all_goals first
    | exact .inr (.inl ⟨_,_,rfl⟩)
    | exact .inr (.inr ⟨_,rfl⟩)
    | refine .inl ⟨_,_,?_,?_,rfl⟩ <;> first | decide | unfold Scan.offset; omega

private def Good (t : S.Thread) (i phase d b : Nat) (xs : Actions) : Prop :=
  ∀ {pc z e}, (pc,z) ∈ xs → e ∈ z.own.flatten → Access t i phase d b pc e

namespace Good

variable {xs ys : Actions}

private theorem nil : Good t i phase d b [] := by intro _ _ _ h; cases h

private theorem cons (h : ∀ e ∈ z.own.flatten, Access t i phase d b pc e)
    (more : Good t i phase d b xs) : Good t i phase d b ((pc,z)::xs) := by
  intro q w e head he
  rcases List.mem_cons.mp head with eq|tail
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h e he
  · exact more tail he

private theorem one (h : Access t i phase d b pc e) (eq : z.own.flatten = [e])
    (more : Good t i phase d b xs) : Good t i phase d b ((pc,z)::xs) := by
  refine cons ?_ more
  intro a ha
  rw [eq,List.mem_singleton] at ha
  exact ha ▸ h

private theorem two {e' : Ev (Option Nat × Loc)}
    (h : Access t i phase d b pc e) (h' : Access t i phase d b pc e')
    (eq : z.own.flatten = [e,e']) (more : Good t i phase d b xs) :
    Good t i phase d b ((pc,z)::xs) := by
  refine cons ?_ more
  intro a ha
  rw [eq,List.mem_cons,List.mem_singleton] at ha
  rcases ha with rfl|rfl <;> assumption

private theorem append (h : Good t i phase d b xs) (g : Good t i phase d b ys) :
    Good t i phase d b (xs ++ ys) := by
  intro q w e head he
  rcases List.mem_append.mp head with a|a
  · exact h a he
  · exact g a he

private theorem local_entry {x : Local.Data} {p : Nat} (hj : j < Lane.countVisits t) :
    Good t i phase d 1 (Local.entry t d p j x) := by
  dsimp only [Local.entry]
  refine one (.key hj (x.read.1.own 0)) rfl ?_
  split
  · exact one (.unit hj (Local.digit_lt d (loaded x.read 0)) x.old) rfl nil
  · exact nil

private theorem leader {x y : Val} {v : Val} :
    Good t i phase d 3 (Signal.actions t 456 462 (3*(phase+d+2)) v x y) := by
  unfold Signal.actions
  split
  · rename_i hu
    exact one (.release hu) rfl (one (.mark hu v) rfl (two (.test hu x) (.wait hu y) rfl nil))
  · exact nil

private theorem offered {rank v w : Nat} (hu : t.2.2.val < 256) :
    Good t i phase d 23 (Election.offered t rank v w) := by
  unfold Election.offered
  split
  · exact two (.winner hu (a := 0) (by decide) 0)
      (.winner hu (a := 1) (by decide) (AluOp.apply (.sub 32) [rank,w])) rfl nil
  · exact nil

private theorem scan (x : PassData) {a : Nat} (ha : a < 8) :
    Good t i phase d (6+2*a) (x.segment t i phase d (6+2*a)) ∧
    Good t i phase d (7+2*a) (x.segment t i phase d (7+2*a)) := by
  have left : x.segment t i phase d (6+2*a) =
      Scan.loads t a (x.scan a).self (x.scan a).other := by interval_cases a <;> rfl
  have right : x.segment t i phase d (7+2*a) =
      Scan.save t a (Scan.value t a (x.scan a).self (x.scan a).other) := by interval_cases a <;> rfl
  rw [left,right]
  constructor
  · dsimp only [Scan.loads]
    split
    · rename_i hu
      refine one (.self ha hu ((x.scan a).self.1.own 0)) rfl ?_
      split
      · rename_i near
        exact one (.other ha near ((x.scan a).other.1.own 0)) rfl nil
      · exact nil
    · exact nil
  · unfold Scan.save
    split
    · rename_i hu
      exact one (.update ha hu (Scan.value t a (x.scan a).self (x.scan a).other)) rfl nil
    · exact nil

private theorem start (x : PassData) (hb : b < 6) :
    Good t i phase d b (x.segment t i phase d b) := by
  interval_cases b
  · rw [PassData.segment,initial]
    refine two (.initial (a := 0) (by decide) (x.pair.1.own 0))
      (.initial (a := 1) (by decide) (x.pair.1.own 1)) rfl ?_
    split
    · rename_i hu
      exact one (.zero hu) rfl nil
    · exact nil
  · rw [PassData.segment,Local.entries]
    intro q w a head he
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp head
    exact local_entry (List.mem_range.mp hu) h he
  · rw [PassData.segment]
    apply append
    · dsimp only [Exchange.sent]
      split
      · rename_i hu
        refine one (.bin hu (x.exchange.bin.1.own 0)) rfl ?_
        split
        · exact one (.publish hu (loaded x.exchange.bin 0) x.exchange.old) rfl nil
        · exact nil
      · exact nil
    · unfold Exchange.cleared
      split
      · rename_i yes
        exact one (.clear yes.1 yes.2) rfl nil
      · exact nil
  · exact leader
  · exact nil
  · rw [PassData.segment,Exchange.seed]
    split
    · rename_i hu
      exact one (.copy hu (x.exchange.source.1.own 0)) rfl
        (one (.seed hu (loaded x.exchange.source 0)) rfl nil)
    · exact nil

private theorem finish (x : PassData) (hb : 22 ≤ b) (ht : b < 25) :
    Good t i phase d b (x.segment t i phase d b) := by
  interval_cases b
  · rw [PassData.segment,Election.defaults]
    split
    · rename_i hu
      exact two (.default hu (a := 0) (by decide) 0) (.default hu (a := 1) (by decide) x.rank) rfl nil
    · exact nil
  · rw [PassData.segment]
    dsimp only [Election.votes]
    split
    · rename_i hu
      refine one (.vote hu (x.election.self.1.own 0)) rfl ?_
      split
      · exact offered hu
      · exact one (.next (by omega) (x.election.other.1.own 0)) rfl (offered hu)
    · exact nil
  · rw [PassData.segment]
    dsimp only [Election.tally]
    split
    · rename_i hu
      let v := loaded x.election.pair 0
      let z := AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v,24-8*d],x.pivot]
      apply two (z := Action.reads (Election.pair t 2056) x.election.pair.1)
        (.read hu (a := 0) (by decide) (x.election.pair.1.own 0))
        (.read hu (a := 1) (by decide) (x.election.pair.1.own 1)) rfl
      exact two (.result hu (a := 0) (by decide) z)
        (.result hu (a := 1) (by decide) (loaded x.election.pair 1)) rfl nil
    · exact nil

end Good

theorem PassData.access (x : PassData) (h : (pc,z) ∈ x.segment t i phase d b)
    (ho : (z.own[k]?).bind (·[j]?) = some e) (hb : b < 25) : Access t i phase d b pc e := by
  suffices Good t i phase d b (x.segment t i phase d b) from this h (Lane.mem_flat ho)
  by_cases start : b < 6
  · exact Good.start x start
  by_cases finish : 22 ≤ b
  · exact Good.finish x finish hb
  have pair := Good.scan (t := t) (i := i) (phase := phase) (d := d) x
    (show (b-6)/2 < 8 by omega)
  rcases (show b = 6+2*((b-6)/2) ∨ b = 7+2*((b-6)/2) by omega) with he|he
  · rw [he]; exact pair.1
  · rw [he]; exact pair.2

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.PassData.access
#print axioms Lachesis.TopkMask.Radix.Access.layout
