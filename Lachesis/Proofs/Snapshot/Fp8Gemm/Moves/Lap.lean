import Proofs.Snapshot.Shared.Project.Segments
import Proofs.Snapshot.Shared.Project.Finish
import Proofs.Snapshot.Shared.Project.Edge

/-! # The fills of one visit, laid out along a lane

A visit repeats a fill some number of times. A `Lap` names where each fill starts and which stretch of it does the
fill's work, and lists the warp meetings on the way. Two numberings of a lane's fills that follow the same order and
share one line run once in each fill are the same numbering. -/
namespace Lachesis.Project
open Flow

/-- The lines that lead to line `a` are `u` and `w`. -/
def doors (code : List Line) (a u w : Nat) : Bool :=
  code.zipIdx.all fun (l,p) => p == u || p == w || edges (fun q => q != a) code.length p l.1 l.2

theorem Trace.door {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} (x : Trace e rs) {a u w j : Nat}
    (ok : doors e.code a u w) (live : j+1 ≤ rs.length) (pc : (x.st (j+1)).pc = a) : (x.st j).pc = u ∨ (x.st j).pc = w := by
  have step := x.step (List.getElem?_eq_getElem live)
  obtain ⟨g,o,site,_⟩ := step.frame
  have line := List.all_eq_true.mp ok ((g,o),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [Bool.or_eq_true,beq_iff_eq] at line
  rcases line with (l|l)|l
  · exact .inl l
  · exact .inr l
  have := step.edge site l
  simp [pc] at this

/-- Fill `m` of a visit from record `a` up to `z` starts at `P m` and works from `S m` to `E m`. -/
structure Lap {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (x : Trace e rs) (a z K : Nat)
    (lo first last back : Nat) (hit : Nat → Prop) (letter : Nat → List Nat) (tail : List Nat)
    (pass : Nat → Segment → Prop) (P S E : Nat → Nat) : Prop where
  enter : x.Passage a (P 0) lo first
  whole : x.Passage a (P K) lo last
  start : x.Score a (P 0) []
  row : ∀ m < K, P m ≤ S m ∧ S m ≤ E m ∧ E m < P (m+1) ∧ pass m ⟨S m,E m⟩ ∧ x.Score (P m) (P (m+1)) (letter m)
  within : ∀ m < K, ∀ k, P m ≤ k → k < P (m+1) → k ≤ rs.length →
    first ≤ (x.st k).pc ∧ (x.st k).pc < last ∧ (hit (x.st k).pc → S m ≤ k ∧ k ≤ E m)
  exit : P K ≤ rs.length → P K < z ∧ x.Score (P K) z tail ∧ ∀ k, P K ≤ k → k < z → k ≤ rs.length →
    last ≤ (x.st k).pc ∧ (x.st k).pc ≤ back

namespace Lap
set_option linter.unusedSectionVars false
variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {a z K i j k m n lo first last back : Nat}
  {hit : Nat → Prop} {letter : Nat → List Nat} {tail : List Nat} {pass : Nat → Segment → Prop} {P S E : Nat → Nat}
  (y : Lap x a z K lo first last back hit letter tail pass P S E)
include y

theorem grows (lt : m < K) : P m < P (m+1) := by
  obtain ⟨a,b,c,_⟩ := y.row m lt
  omega

theorem mono (le : m ≤ n) (hn : n ≤ K) : P m ≤ P n := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n le ih => exact (ih (by omega)).trans (y.grows hn).le

theorem locate (from' : P 0 ≤ k) (upto : k < P K) : ∃ m < K, P m ≤ k ∧ k < P (m+1) := by
  classical
  have h : ∃ m, k < P m := ⟨K,upto⟩
  have hit := Nat.find_spec h
  have least := Nat.find_min' h upto
  cases eq : Nat.find h with
  | zero => rw [eq] at hit; omega
  | succ m => exact ⟨m,by omega,not_lt.mp (Nat.find_min h (show m < Nat.find h by omega)),by rwa [eq] at hit⟩

theorem find (range : ∀ p, hit p → first ≤ p ∧ p < last) (from' : a ≤ k) (upto : k < z) (live : k ≤ rs.length)
    (on : hit (x.st k).pc) : ∃ m < K, P m ≤ k ∧ k < P (m+1) := by
  have := range _ on
  refine y.locate ?_ ?_
  · by_contra! lt
    have := (y.enter.inside from' lt live).2
    omega
  by_contra! ge
  have := ((y.exit (ge.trans live)).2.2 k ge upto live).1
  omega

/-- The visit's fills, numbered from `off`. -/
theorem segments (off : Nat) (low : ∀ p, hit p → first ≤ p) :
    Segments rs.length a (P K) off (off+K) (fun k => hit (x.st k).pc)
      (fun n s => ∃ m < K, n = off+m ∧ pass m s ∧ s = ⟨S m,E m⟩) (fun n => ⟨S (n-off),E (n-off)⟩) := by
  have base := y.enter.le
  refine ⟨?_,?_,?_⟩
  · intro n lo' hi'
    obtain ⟨b,c,d,p,_⟩ := y.row (n-off) (by omega)
    have := y.mono (Nat.zero_le (n-off)) (by omega)
    have := y.mono (show n-off+1 ≤ K by omega) le_rfl
    exact ⟨by dsimp only; omega,c,fun _ => by dsimp only; omega,n-off,by omega,by omega,p,rfl⟩
  · intro m n lm lt hn _
    obtain ⟨b,c,d,_⟩ := y.row (m-off) (by omega)
    obtain ⟨b',_⟩ := y.row (n-off) (by omega)
    have := y.mono (show m-off+1 ≤ n-off by omega) (by omega)
    dsimp only
    omega
  intro k lo' hi' live on
  have inside : P 0 ≤ k := by
    by_contra! lt
    have := (y.enter.inside lo' lt live).2
    have := low _ on
    omega
  obtain ⟨m,lt,l,r⟩ := y.locate inside hi'
  obtain ⟨_,_,at_⟩ := y.within m lt k l r live
  exact ⟨off+m,by omega,by omega,by simpa [Segment.contains] using at_ on⟩

end Lap

namespace Segments
variable {len i j N k m n : Nat} {hit : Nat → Prop} {spec spec' : Nat → Segment → Prop} {f g : Nat → Segment}

/-- `key` marks one record of each numbered segment. -/
structure Keyed (len N : Nat) (key : Nat → Prop) (f : Nat → Segment) : Prop where
  some : ∀ n < N, (f n).last ≤ len → ∃ k, (f n).contains k ∧ key k
  one : ∀ n < N, ∀ k k', k ≤ len → k' ≤ len → (f n).contains k → (f n).contains k' → key k → key k' → k = k'

private theorem below (F : Segments len i j 0 N hit spec f) (G : Segments len i j 0 N hit spec' g) {key : Nat → Prop}
    (on : ∀ k, key k → hit k) (one : Keyed len N key f) (some : Keyed len N key g) :
    ∀ k m n, m < N → n < N → k ≤ len → k < j → key k → (f m).contains k → (g n).contains k → n ≤ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m n hm hn live top now inF inG
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have before := G.order n (n+1) (Nat.zero_le _) (Nat.lt_succ_self n) hn (inG.1.trans live)
    have lt := before.trans_le inG.1
    obtain ⟨k',inG',now'⟩ := some.some n (by omega) (lt.le.trans live)
    have small : k' < k := inG'.2.trans_lt lt
    have start := (G.row n (Nat.zero_le _) (by omega)).1.trans inG'.1
    obtain ⟨m',_,hm',inF'⟩ := F.find k' start (by omega) (by omega) (on _ now')
    have le := ih k' small m' n hm' (by omega) (by omega) (by omega) now' inF' inG'
    rcases lt_trichotomy m' m with lt'|rfl|gt
    · omega
    · have := one.one m' hm' k' k (by omega) live inF' inF now' now
      omega
    have := F.order m m' (Nat.zero_le _) gt hm' (inF'.1.trans (by omega))
    have := inF.2; have := inF'.1; omega

/-- Two numberings with the same keys agree at every record that follows its segment's key. -/
theorem agree (F : Segments len i j 0 N hit spec f) (G : Segments len i j 0 N hit spec' g) {key : Nat → Prop}
    (on : ∀ k, key k → hit k) (kf : Keyed len N key f) (kg : Keyed len N key g)
    (live : k ≤ len) (top : k < j) (hn : n < N) (now : hit k) (inG : (g n).contains k)
    (after : ∀ m < N, ∀ s, s = f m ∨ s = g m → s.contains k → ∃ k' ≤ k, s.contains k' ∧ key k') :
    (f n).contains k := by
  have start := (G.row n (Nat.zero_le _) hn).1.trans inG.1
  obtain ⟨m,_,hm,inF⟩ := F.find k start top live now
  obtain ⟨a,la,fa,ka⟩ := after m hm _ (.inl rfl) inF
  obtain ⟨b,lb,gb,kb⟩ := after n hn _ (.inr rfl) inG
  have sa := (F.row m (Nat.zero_le _) hm).1.trans fa.1
  have sb := (G.row n (Nat.zero_le _) hn).1.trans gb.1
  obtain ⟨n',_,hn',ga⟩ := G.find a sa (by omega) (by omega) (on _ ka)
  obtain ⟨m',_,hm',fb⟩ := F.find b sb (by omega) (by omega) (on _ kb)
  have one : n' ≤ m := below F G on kf kg a m n' hm hn' (by omega) (by omega) ka fa ga
  have two : m ≤ n' := below G F on kg kf a n' m hn' hm (by omega) (by omega) ka ga fa
  have one' : n ≤ m' := below F G on kf kg b m' n hm' hn (by omega) (by omega) kb fb gb
  have two' : m' ≤ n := below G F on kg kf b n m' hn hm' (by omega) (by omega) kb gb fb
  obtain rfl : n' = m := by omega
  obtain rfl : m' = n := by omega
  have : n' = m' := by
    rcases lt_trichotomy n' m' with lt|eq|gt
    · have := F.order n' m' (Nat.zero_le _) lt hn (fb.1.trans (by omega))
      have := fb.1; have := inF.2; omega
    · exact eq
    have := G.order m' n' (Nat.zero_le _) gt hm (ga.1.trans (by omega))
    have := ga.1; have := inG.2; omega
  exact this ▸ inF

end Segments
end Lachesis.Project
