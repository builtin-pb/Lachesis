import Kernels.TopkMask.RadixSearch
import Proofs.Kit.LemLast
import Proofs.Kit.StepFacts

/-! # Shared words from the global loads to the pivot

Each vector component is a separate event. The array indices name the
numbers written at the shared stores, before any use by a reader.
The scan has a rendezvous on each side of its in-place stores. The
winner takes a different route through a pair of temporary words. -/

namespace Lachesis.TopkMask.Radix
open Exec Front

variable {I : Ids} {E : Type} {G : Exec I E} {x y : Nat}

/-- One weak store followed by a weak load of the same word. The
intervening barriers supply the two causal-order conditions. -/
def Transfer (G : Exec I E) (x y : Nat) : Prop :=
  x < 2^32 ∧ ∃ w r t q i ls u p j ks v,
    G.ev w = .own t q i (.acc ⟨ls, .write .weak x⟩) ∧
    G.ev r = .own u p j (.acc ⟨ks, .read .weak .ret v⟩) ∧ Loaded 4 v y ∧
    G.fp w = G.fp r ∧ (G.fp r).length = 4 ∧
    (∀ l ∈ G.fp r, (G.space l).bits = 8) ∧ G.Cause w r ∧
    ∀ a, G.Writes a → G.Overlap a r → ¬G.IsInit a → a ≠ w → a ≠ r →
      G.Cause a w ∨ G.Cause r a

theorem Transfer.eq (pass : Transfer G x y) (h : G.Admitted) : y = x := by
  obtain ⟨bound, w, r, t, q, i, ls, u, p, j, ks, v, hw, hr, reg, fp, len, bits, order, rest⟩ := pass
  have wv : G.wv w = .num x := by rw [wv, acc?, hw]; rfl
  have rv : G.rv r = v := by rw [rv, acc?, hr]; rfl
  have last : G.rv r = G.wv w :=
    LemLast.rv_last h (by rw [Reads, acc?, hr]; rfl)
      (by simp [IsInit, hr]) (by rw [Writes, acc?, hw]; rfl) fp
      (by simp [IsInit, hw]) (by rintro rfl; rw [hw] at hr; cases hr) order rest
      (.inr ⟨x, 8, wv, bits, by rw [len]; exact bound⟩)
  rw [rv, wv] at last
  rw [last] at reg
  change y = x % 2^32 at reg
  exact reg.trans (Nat.mod_eq_of_lt bound)

/-- Each pair of barriers in K584–687 protects a set of reads, then
their stores. A lane at the upper boundary bypasses the second load
and writes the old value unchanged. -/
def Scanning (G : Exec I E) (s : Nat → Nat → Nat) : Prop :=
  ∀ a < 8, ∀ t < 256, ∃ self, Transfer G (s a t) self ∧
    if t + 2^a < 256 then ∃ other, Transfer G (s a (t + 2^a)) other ∧
      s (a+1) t = AluOp.apply (.add 32) [other, self] % 2^32
    else s (a+1) t = self % 2^32

theorem Scanning.scan {s : Nat → Nat → Nat} (reads : Scanning G s) (h : G.Admitted) :
    Scan s := by
  intro a ha t ht
  obtain ⟨self, fromSelf, rest⟩ := reads a ha t ht
  obtain rfl := fromSelf.eq h
  split
  · rename_i near
    rw [ite_eq_left near] at rest
    obtain ⟨other, fromOther, st⟩ := rest
    rw [fromOther.eq h] at st
    exact st.trans (Nat.mod_mod _ _)
  · rename_i far
    rw [ite_eq_right far] at rest
    exact rest.trans (Nat.mod_eq_of_lt fromSelf.1)

private theorem neighbor_eq {s : Nat → Nat → Nat} {t other : Nat} (h : G.Admitted)
    (hr : if t = 255 then other = 0 else Transfer G (s 8 (t+1)) other) :
    other = right s t := by
  unfold right
  split at hr
  · rename_i last
    exact hr.trans (ite_eq_left last).symm
  · rename_i last
    exact (hr.eq h).trans (ite_eq_right last).symm

/-- A single lane reaching K703 can be identified even in a prefix
where other lanes have not reached K695. The uniqueness part of
Prefix.pass then applies to any two issued stores. -/
theorem candidate_iff {s : Nat → Nat → Nat} {t m rank self other : Nat}
    (h : G.Admitted) (ht : t < 256)
    (hm : Transfer G m rank) (hs : Transfer G (s 8 t) self)
    (hr : if t = 255 then other = 0 else Transfer G (s 8 (t+1)) other) :
    fired rank self other ↔ store s m t := by
  rw [store, and_iff_right ht, hm.eq h, hs.eq h, neighbor_eq h hr]

private def guardStore (rank self other : Nat → Nat) (t : Nat) : Prop :=
  t < 256 ∧ fired (rank t) (self t) (other t)

/-- The actual reads supplying the condition at K703. Once only one
lane can store at K705, its two words replace the defaults from K690.
The initial pair and the final pair here are the values *stored* at
K414 or K712. K720 only needs the first word. -/
def Election (G : Exec I E) (s : Nat → Nat → Nat) (d p m p' m' : Nat) : Prop :=
  ∃ rank self other : Nat → Nat,
    (∀ t < 256, Transfer G m (rank t) ∧ Transfer G (s 8 t) (self t) ∧
      (if t = 255 then other t = 0 else Transfer G (s 8 (t+1)) (other t))) ∧
    ∀ t, guardStore rank self other t → (∀ u, guardStore rank self other u → u = t) →
      ∃ digit residual pivot,
        Transfer G t digit ∧
        Transfer G (AluOp.apply (.sub 32) [rank t, other t]) residual ∧
        Transfer G p pivot ∧
        p' = AluOp.apply (.or 32) [AluOp.apply (.shl 32) [digit, 24-8*d], pivot] % 2^32 ∧
        m' = residual % 2^32

theorem Election.update {s : Nat → Nat → Nat} {d p m p' m' t : Nat}
    (choice : Election G s d p m p' m') (h : G.Admitted)
    (win : store s m t) (only : ∀ u, store s m u → u = t) :
    p' = AluOp.apply (.or 32) [AluOp.apply (.shl 32) [t, 24-8*d], p] ∧
    m' = AluOp.apply (.sub 32) [m, right s t] := by
  obtain ⟨rank, self, other, loads, pick⟩ := choice
  have same (a : Nat) : guardStore rank self other a ↔ store s m a := by
    by_cases ha : a < 256
    · obtain ⟨hm, hs, hr⟩ := loads a ha
      exact (and_iff_right ha).trans (candidate_iff h ha hm hs hr)
    · simp [guardStore, store, ha]
  obtain ⟨digit, residual, pivot, td, tr, tp, hp, hm⟩ :=
    pick t ((same t).mpr win) (fun u hu => only u ((same u).mp hu))
  obtain ⟨rankLoad, _, neighbor⟩ := loads t win.1
  rw [td.eq h, tp.eq h] at hp
  rw [tr.eq h, Nat.mod_eq_of_lt tr.1, rankLoad.eq h, neighbor_eq h neighbor] at hm
  exact ⟨hp.trans (Nat.mod_mod _ _), hm⟩

/-- K580–581 start each scan, and K720 broadcasts the last stored
prefix to all 1024 lanes in each block. Only the global loads need
counting, and only on the valid prefixes reached by the induction. -/
theorem threshold {g : Launched} {state j n : Nat} {row : Nat → Nat}
    (h : G.Admitted) (call : Call state j g)
    (hx : ∀ i < vocab g.ℓ, row i < 2^32) (hn : 1 ≤ n ∧ n ≤ vocab g.ℓ)
    (p m pivot : Nat → Nat → Nat) (s : Nat → Nat → Nat → Nat → Nat)
    (initial : ∀ c < 3, p 0 c = 0 ∧ m 0 c = n)
    (bins : ∀ d < 4, ∀ v k, Prefix (vocab g.ℓ) row n d v k →
      (∀ c < 3, p d c = v ∧ m d c = k) →
      ∀ c < 3, ∀ t < 256, ∃ r z, G.rv r = .num (window (vocab g.ℓ) row d v t 1) ∧
        Loaded 4 (G.rv r) z ∧ s d c 0 t = z % 2^32)
    (reads : ∀ d < 4, ∀ c < 3, Scanning G (s d c))
    (choice : ∀ d < 4, ∀ c < 3, Election G (s d c) d (p d c) (m d c) (p (d+1) c) (m (d+1) c))
    (last : ∀ c < 3, ∀ t < 1024, Transfer G (p 4 c) (pivot c t)) :
    (∀ d < 4, ∀ c < 3, ∃! t, store (s d c) (m d c) t) ∧
    ∃ v, Kth (vocab g.ℓ) row n v ∧ ∀ c < 3, ∀ t < 1024,
      AluOp.apply (.xor 32) [AluOp.apply .selp
        [2^32 - 1, 2^31, AluOp.apply (.setp .gt 32 true) [pivot c t, 2^32 - 1]], pivot c t] = v := by
  have seed (d : Nat) (hd : d < 4) (v k : Nat) (inv : Prefix (vocab g.ℓ) row n d v k)
      (all : ∀ c < 3, p d c = v ∧ m d c = k) (c : Nat) (hc : c < 3) (t : Nat) (ht : t < 256) :
      s d c 0 t = window (vocab g.ℓ) row d v t 1 := by
    obtain ⟨r, z, hr, load, save⟩ := bins d hd v k inv all c hc t ht
    rw [hr] at load
    change z = window (vocab g.ℓ) row d v t 1 % 2^32 at load
    rw [save, load, Nat.mod_mod, Nat.mod_eq_of_lt (window_le.trans_lt (call.width.2.2.trans_lt (by decide)))]
  obtain ⟨wins, v, kth, same⟩ := search call hx hn p m s initial seed
    (fun d hd c hc => (reads d hd c hc).scan h)
    (fun d hd c hc _ => (choice d hd c hc).update h)
  refine ⟨wins, v, kth, fun c hc t ht => ?_⟩
  rw [(last c hc t ht).eq h, same c hc]

end Lachesis.TopkMask.Radix

#print axioms Lachesis.TopkMask.Radix.threshold
