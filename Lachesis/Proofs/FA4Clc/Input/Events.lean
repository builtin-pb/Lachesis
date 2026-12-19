import Proofs.FA4Clc.Input.Access
import Proofs.FA4Clc.Input.Labels
import Proofs.FA4.Staging.Data

/-!
# Shared operands of the two products

A tensor load can write both a copy and a zero fill. Each such
write belongs to one box. Both operands of QK and the right
operand of PV read the corresponding pairs of boxes.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow
open FA4 (Profile Thread Point)
open FA4.Staging (Payload InRange)
open FA4.Matrix (mmaIssue)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ}
  {b : Batch w} {p : Point} {j e : E} {l : Loc} {u n v : Nat} {op : AsyncOp}

section

variable (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)

structure Fill (t : Thread ℓ) (b : Batch w) (u : Nat) (j e : E) : Prop where
  home : t.1 = w.home
  loader : t.2.val/32 = 14
  winner : f.wins t
  box : u < 2
  payload : Payload f G t (b.load u) .bulkMb j e
  inside : InRange G e t.1 (b.base+16384*u) 16384
  writes : G.Writes e
  no_read : ¬G.Reads e
  value : (∃ n, G.wv e = .num n) ∨ ∃ r, FA4.Staging.Input d G r ∧ G.wv e = G.rv r

structure Consume (t : Thread ℓ) (b : Batch w) (x : Block w) (o : Bool) (k : Nat) (j e : E) : Prop where
  home : t.1 = w.home
  engine : t.2.val/32 = 12
  winner : f.wins t
  part : k < 8
  used : b.used x o
  payload : Payload f G t (x.mul o k) (mmaIssue (x.product o k)) j e
  inside : InRange G e t.1 b.base 32768
  ev : ∃ fp v, G.ev e = .unit j ⟨fp,.read .weak (.feed .src) v⟩

inductive Touch (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (w : Work ℓ) (e : E) : Prop where
  | fill {t : Thread ℓ} {b : Batch w} {u : Nat} {j : E} (h : Fill d f G t b u j e)
  | consume {t : Thread ℓ} {b : Batch w} {x : Block w} {o : Bool} {k : Nat} {j : E} (h : Consume f G t b x o k j e)

end

theorem Fill.range (h : Fill d f G t b u j e) : InRange G e t.1 b.base 32768 := by
  intro l hl
  obtain ⟨n,hs,he,hn⟩ := h.inside _ hl
  have := h.box
  exact ⟨n, by omega, by omega, hn⟩

theorem Consume.read {x : Block w} {o : Bool} {k : Nat} (h : Consume f G t b x o k j e) : ¬G.Writes e := by
  obtain ⟨_,_,he⟩ := h.ev
  simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes]

/-- An MMA's operand read is no map read. -/
theorem Consume.proxy_ne {x : Block w} {o : Bool} {k : Nat} (h : Consume f G t b x o k j e) :
    G.proxy e ≠ .tensormap := by
  obtain ⟨_,_,he⟩ := h.ev
  exact Exec.proxy_ne_tensormap (by simp [Exec.operand?,Exec.acc?,he,Lachesis.Op.operand?])

theorem Touch.window (h : Touch d f G w e) (hl : G.In e l) :
    ∃ n, 68608 ≤ n ∧ n < 232448 ∧ l = FA4.shared w.home n := by
  cases h with
  | @fill _ b _ _ h =>
    obtain ⟨n,lo,hi,he⟩ := h.range _ hl
    have := b.bounds
    exact ⟨n,by omega,by omega,by rw [← h.home]; exact he⟩
  | @consume _ b _ _ _ _ h =>
    obtain ⟨n,lo,hi,he⟩ := h.inside _ hl
    have := b.bounds
    exact ⟨n,by omega,by omega,by rw [← h.home]; exact he⟩

theorem Touch.data (h : Touch d f G w e) : G.Data e := by
  cases h with
  | fill h => exact h.payload.data
  | consume h => exact h.payload.data

theorem Touch.writes_num (h : Touch d f G w e) (hw : G.Writes e)
    (hv : ∀ r, FA4.Staging.Input d G r → ∃ n, G.rv r = .num n) : ∃ n, G.wv e = .num n := by
  cases h with
  | fill h =>
    rcases h.value with hn | ⟨r,hr,hv'⟩
    · exact hn
    · rw [hv']; exact hv _ hr
  | consume h => exact (h.read hw).elim

private theorem origin (H : Execution w f tape G) (h : Payload f G t p op j e) :
    G.originCta e = t.1.val := by
  obtain ⟨_,_,_,_,hi⟩ := h.point
  obtain ⟨_,he⟩ := Exec.unitOf_some h.issue.1
  have ho : G.originCta e = G.ctaOf j := by simp [Exec.originCta,he]
  exact ho.trans (H.matrix.events.own_cta hi)

theorem Touch.origin (H : Execution w f tape G) (h : Touch d f G w e) (hl : G.In e l) :
    G.originCta e = G.home l := by
  obtain ⟨_,_,_,_,_,_,_,_,hhome,_⟩ := H.matrix.events
  rw [hhome]
  cases h with
  | fill h =>
    obtain ⟨_,_,_,rfl⟩ := h.range _ hl
    exact Input.origin H h.payload
  | consume h =>
    obtain ⟨_,_,_,rfl⟩ := h.inside _ hl
    exact Input.origin H h.payload

theorem place (H : Execution w f tape G) (h : Payload f G t p op j e)
    (hr : InRange G e t.1 v n) (hop : op.asyncProxy = true) (nomap : G.proxy e ≠ .tensormap) :
    G.ctaOf e = t.1.val ∧ G.proxy e = .async := by
  obtain ⟨_,_,_,_,hi⟩ := h.point
  obtain ⟨hj,hop'⟩ := h.issue
  obtain ⟨a,he⟩ := Exec.unitOf_some hj
  have ho := (Exec.obj_unit he).symm.trans h.data.1
  simp only [InRange,Exec.In,Exec.fp,he] at hr
  obtain ⟨_,_,_,_,_,hcta,_,hsp,hhome,_⟩ := H.matrix.events
  constructor
  · simp only [Exec.ctaOf,Exec.thOf,he,hi,hcta,hhome]
    cases hf : a.fp.find? (G.space · = .shared) with
    | none => rfl
    | some l =>
      obtain ⟨_,_,_,rfl⟩ := hr _ (List.mem_of_find?_eq_some hf)
      rfl
  · have hf : a.fp.all (G.space · != .tmem) = true := by
      apply List.all_eq_true.mpr
      intro l hl
      obtain ⟨_,_,_,rfl⟩ := hr _ hl
      rw [hsp]
      rfl
    simp only [Exec.proxy,he] at nomap ⊢
    split_ifs at nomap ⊢ with hm hc
    all_goals first | rfl | exact absurd rfl nomap | simp [ho,hop',hop,hf] at hc

end Lachesis.FA4Clc.Proof.Input
