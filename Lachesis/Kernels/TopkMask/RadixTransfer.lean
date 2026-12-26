import Kernels.TopkMask.RadixWinner

/-! # From identified read sources to the numerical scan and election

The table is indexed by completed scan stages. Every entry is the
value on a write event, so an unconstrained pick at a load is reduced
to a word exactly where the model does so. -/

namespace Lachesis.TopkMask.Radix
open Front

variable {S : Launches} {t : S.Thread} {I : Ids} {E : Type} {G : Exec I E}
  {i phase d a : Nat}

namespace PassData

def amount (x : PassData) (t : S.Thread) : Nat → Nat
  | 0 => loaded x.exchange.source 0
  | a+1 => Scan.value t a (x.scan a).self (x.scan a).other

theorem seed_get (x : PassData) (i phase d : Nat) (hu : t.2.2.val < 256) :
    (x.segment t i phase d 5)[0]? =
      some (466,Action.reads [stateWord t (Scan.offset t ((4*i+d)%3))] x.exchange.source.1) ∧
    (x.segment t i phase d 5)[1]? =
      some (467,Action.writes .weak [Scan.word t t.2.2.val] [x.amount t 0]) := by
  rw [segment,Exchange.seed,ite_eq_left hu]
  exact ⟨rfl,rfl⟩

theorem read_get (x : PassData) (i phase d : Nat) (ha : a < 8) (hu : t.2.2.val < 256) :
    (x.segment t i phase d (6+2*a))[0]? =
      some (Scan.pc a+3,Action.reads [Scan.word t t.2.2.val] (x.scan a).self.1) ∧
    (t.2.2.val+2^a < 256 → (x.segment t i phase d (6+2*a))[1]? =
      some (Scan.pc a+5,Action.reads [Scan.word t (t.2.2.val+2^a)] (x.scan a).other.1)) := by
  have seg : x.segment t i phase d (6+2*a) =
      Scan.loads t a (x.scan a).self (x.scan a).other := by interval_cases a <;> rfl
  rw [seg]
  dsimp only [Scan.loads]
  rw [ite_eq_left hu]
  exact ⟨rfl,fun h => by rw [ite_eq_left h]; rfl⟩

theorem save_get (x : PassData) (i phase d : Nat) (ha : a < 8) (hu : t.2.2.val < 256) :
    (x.segment t i phase d (7+2*a))[0]? =
      some (Scan.pc a+9,Action.writes .weak [Scan.word t t.2.2.val] [x.amount t (a+1)]) := by
  have seg : x.segment t i phase d (7+2*a) =
      Scan.save t a (x.amount t (a+1)) := by interval_cases a <;> rfl
  rw [seg,Scan.save,ite_eq_left hu]
  rfl

theorem vote_reads (x : PassData) (i phase d : Nat) (hu : t.2.2.val < 256) :
    (x.segment t i phase d 23)[0]? =
      some (563,Action.reads [Scan.word t t.2.2.val] x.election.self.1) ∧
    (t.2.2.val ≠ 255 → (x.segment t i phase d 23)[1]? =
      some (566,Action.reads [Scan.word t (t.2.2.val+1)] x.election.other.1)) := by
  rw [segment]
  dsimp only [Election.votes]
  rw [ite_eq_left hu]
  exact ⟨rfl,fun h => by rw [ite_eq_right h]; rfl⟩

def patch (x : PassData) (d : Nat) := AluOp.apply (.or 32)
  [AluOp.apply (.shl 32) [loaded x.election.pair 0,24-8*d],x.pivot]

theorem leader_get (x : PassData) (i phase d : Nat) (hu : t.2.2.val = 0) :
    (x.segment t i phase d 24)[0]? =
      some (575,Action.reads (Election.pair t 2056) x.election.pair.1) ∧
    (x.segment t i phase d 24)[1]? =
      some (578,Action.writes .weak (Election.pair t 2048) [x.patch d,loaded x.election.pair 1]) := by
  rw [segment]
  dsimp only [Election.tally]
  rw [ite_eq_left hu]
  exact ⟨rfl,rfl⟩

end PassData

variable (thread : Nat → S.Thread) (x : Nat → PassData)

def table (a j : Nat) := (x j).amount (thread j) a % 2^32

theorem scanning (lane : ∀ j < 256, (thread j).2.2.val = j)
    (self : ∀ a < 8, ∀ j < 256, Transfer G (table thread x a j) (loaded ((x j).scan a).self 0))
    (other : ∀ a < 8, ∀ j, j+2^a < 256 →
      Transfer G (table thread x a (j+2^a)) (loaded ((x j).scan a).other 0)) :
    Scanning G (table thread x) := by
  intro a ha j hj
  refine ⟨_,self a ha j hj,?_⟩
  have update : table thread x (a+1) j =
      (if j+2^a < 256 then AluOp.apply (.add 32)
        [loaded ((x j).scan a).other 0,loaded ((x j).scan a).self 0]
       else loaded ((x j).scan a).self 0)%2^32 := by
    simp only [table,PassData.amount,Scan.value,lane j hj,hj,↓reduceIte]
  split
  · rename_i near
    exact ⟨_,other a ha j near,by rw [update,ite_eq_left near]⟩
  · rename_i far
    rw [update,ite_eq_right far]

/-- In the completed pass the only transfer depending on uniqueness
is from the candidate to the leader. The premise for that transfer
already includes every competing store in the action lists. -/
theorem election {s : Nat → Nat → Nat} {p m : Nat}
    (lane : ∀ j < 256, (thread j).2.2.val = j)
    (read : ∀ j < 256, (x j).VoteReads G s m j)
    (pivot : Transfer G p (x 0).pivot)
    (winner : ∀ j < 256,
      (572,(x j).offer (thread j)) ∈ (x j).segment (thread j) i phase d 23 →
      (∀ k < 256, ∀ z, (572,z) ∈ (x k).segment (thread k) i phase d 23 → k = j) →
      Transfer G j (loaded (x 0).election.pair 0) ∧
      Transfer G (AluOp.apply (.sub 32) [(x j).rank,(x j).neighbor j])
        (loaded (x 0).election.pair 1)) :
    Election G s d p m ((x 0).patch d % 2^32) (loaded (x 0).election.pair 1 % 2^32) := by
  refine ⟨fun j => (x j).rank,fun j => loaded (x j).election.self 0,
    fun j => (x j).neighbor j,?_,?_⟩
  · intro j hj
    obtain ⟨hr,hs,hn⟩ := read j hj
    refine ⟨hr,hs,?_⟩
    by_cases last : j = 255
    · simp [PassData.neighbor,last]
    · simp [PassData.neighbor,last,hn last]
  · intro j win only
    change j < 256 ∧ fired (x j).rank (loaded (x j).election.self 0) ((x j).neighbor j) at win
    obtain ⟨digit,rest⟩ := winner j win.1 (List.mem_of_getElem? ((x j).vote_get i phase d
      (t := thread j) (by rw [lane j win.1]; exact win.1) (by rw [lane j win.1]; exact win.2)))
      (by
        intro k hk z hz
        have f := ((x k).vote_only hz).2.1
        rw [lane k hk] at f
        exact only k ⟨hk,f⟩)
    exact ⟨_,_,_,digit,rest,pivot,rfl,rfl⟩

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.scanning
#print axioms Lachesis.TopkMask.Radix.election
