import Proofs.FA4Clc.Output.Records

/-!
# The two kinds of access to an output byte

The correction store has a word index within a four-word vector.
The source read belongs to the asynchronous group of the elected
output lane. A clipped copy can have an empty source footprint.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Point Profile Thread shared)
open FA4.Protocol (At)
open FA4.Staging (word vectorBase oBase InRange Payload)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {g r i k u : Nat} {z : Bool} {e j : E} {l : Loc}

section

variable (w : Work ℓ) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)

structure Write (t : Thread ℓ) (i g r k : Nat) (z : Bool) (e : E) : Prop where
  home : t.1 = w.home
  tile : i ≤ w.stream.extra
  lane : t.2.val/128 = 2
  half : g < 2
  vector : r < 16
  component : k < 4
  record : ∃ n v, n < (runs t).length ∧ f.pos t n = tail w i (vectorPC g r z) ∧
    G.ev e = .own t (t,n) 0 (.acc ⟨word t.1 (vectorBase t.2 g r) k,.write .weak v⟩)

structure Drain (t : Thread ℓ) (i g u : Nat) (j e : E) : Prop where
  home : t.1 = w.home
  tile : i ≤ w.stream.extra
  warp : t.2.val/32 = 13
  half : g < 2
  box : u < 2
  payload : Payload f G t (tail w i (storePC g u)) .bulkGroup j e
  inside : InRange G e t.1 (oBase g) 32768
  ev : ∃ fp v, G.ev e = .unit j ⟨fp,.read .weak (.feed .src) v⟩

inductive Touch (w : Work ℓ) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) : Prop where
  | write {t : Thread ℓ} {i g r k : Nat} {z : Bool} (h : Write w f G t i g r k z e)
  | drain {t : Thread ℓ} {i g u : Nat} {j : E} (h : Drain w f G t i g u j e)

end

theorem Write.point (h : Write w f G t i g r k z e) :
    At f G t (tail w i (vectorPC g r z)) 0 e := by
  obtain ⟨n,_,lt,eq,ev⟩ := h.record
  exact ⟨n,_,lt,eq,ev⟩

theorem Write.ev (h : Write w f G t i g r k z e) :
    ∃ n v, G.ev e = .own t (t,n) 0 (.acc ⟨word t.1 (vectorBase t.2 g r) k,.write .weak v⟩) := by
  obtain ⟨n,v,_,_,ev⟩ := h.record
  exact ⟨n,v,ev⟩

theorem Write.byte (h : Write w f G t i g r k z e) (hl : G.In e l) :
    ∃ n < 4, l = FA4.shared t.1 (vectorBase t.2 g r + k*4 + n) := by
  obtain ⟨_,_,he⟩ := h.ev
  simpa [Exec.In,Exec.fp,Ev.fp,he,word,eq_comm] using hl

theorem Write.range (h : Write w f G t i g r k z e) : InRange G e t.1 (oBase g) 32768 := by
  intro l hl
  obtain ⟨n,hn,rfl⟩ := h.byte hl
  have := h.component
  have := vectorBase.bounds t.2 h.vector g
  exact ⟨vectorBase t.2 g r + k*4 + n,by omega,by omega,rfl⟩

theorem Write.access (h : Write w f G t i g r k z e) : G.Writes e ∧ ¬G.Reads e := by
  obtain ⟨_,_,ev⟩ := h.ev
  simp [Exec.Reads,Exec.Writes,Exec.acc?,ev,Op.reads,Op.writes]

theorem Drain.read (h : Drain w f G t i g u j e) : ¬G.Writes e := by
  obtain ⟨_,_,ev⟩ := h.ev
  simp [Exec.Writes,Exec.acc?,ev,Op.writes]

theorem Touch.data (h : Touch w f G e) : G.Data e := by
  cases h with
  | write h =>
    obtain ⟨_,_,ev⟩ := h.ev
    exact .write ev
  | drain h => exact h.payload.data

theorem Touch.local (h : Touch w f G e) (hl : G.In e l) :
    ∃ b, 3072 ≤ b ∧ b < 68608 ∧ l = FA4.shared w.home b := by
  cases h with
  | write h =>
    obtain ⟨n,lo,hi,eq⟩ := h.range _ hl
    have := h.half
    unfold oBase at lo hi
    exact ⟨n,by omega,by omega,by rw [← h.home]; exact eq⟩
  | drain h =>
    obtain ⟨n,lo,hi,eq⟩ := h.inside _ hl
    have := h.half
    unfold oBase at lo hi
    exact ⟨n,by omega,by omega,by rw [← h.home]; exact eq⟩

theorem Touch.num (h : Touch w f G e) (hw : G.Writes e) : ∃ n, G.wv e = .num n := by
  cases h with
  | drain h => exact (h.read hw).elim
  | write h =>
    obtain ⟨_,_,ev⟩ := h.ev
    simp [Exec.wv,Exec.acc?,ev]

variable (H : Context w f tape G)
include H

theorem Touch.origin (h : Touch w f G e) (hl : G.In e l) : G.originCta e = G.home l := by
  obtain ⟨_,_,_,rfl⟩ := h.local hl
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.run.events
  rw [home]
  cases h with
  | write h =>
    obtain ⟨_,_,ev⟩ := h.ev
    rw [← h.home]
    rw [Exec.originCta,ev]
    exact H.run.events.own_cta ev
  | drain h =>
    obtain ⟨_,_,ev⟩ := h.ev
    obtain ⟨_,_,_,_,hi⟩ := h.payload.point
    rw [← h.home]
    rw [Exec.originCta,ev]
    exact H.run.events.own_cta hi

theorem Drain.async (h : Drain w f G t i g u j e) : G.proxy e = .async := by
  obtain ⟨fp,v,ev⟩ := h.ev
  have inside := h.inside
  simp only [InRange,Exec.In,Exec.fp,ev] at inside
  have hf : fp.all (G.space · != .tmem) = true := by
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨_,_,_,rfl⟩ := inside _ hl
    rw [H.run.events.space]
    rfl
  simp [Exec.proxy,ev,Op.obj,Op.operand?,h.payload.issue.2,AsyncOp.asyncProxy,AsyncOp.bulk,hf]

end Lachesis.FA4Clc.Proof.Output
