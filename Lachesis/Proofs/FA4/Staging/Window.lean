import Proofs.FA4.Staging.Touch

/-!
# Byte ranges and proxies of the accesses
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e x j : E} {l : Loc} {c i g u k r : Nat} {b : Batch ℓ}

theorem InRange.meet {c' v s v' s' : Nat} (he : InRange G e c v s) (hx : InRange G x c' v' s')
    (hl : G.In e l) (hl' : G.In x l) :
    c = c' ∧ ∃ n, v ≤ n ∧ n < v+s ∧ v' ≤ n ∧ n < v'+s' := by
  obtain ⟨n,hv,hs,hn⟩ := he _ hl
  obtain ⟨m,hv',hs',hm⟩ := hx _ hl'
  have h := hn.symm.trans hm
  simp only [shared, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-,⟨rfl,-⟩,rfl⟩ := h
  exact ⟨rfl,n,hv,hs,hv',hs'⟩

theorem Batch.bounds (b : Batch ℓ) : 68608 ≤ b.base ∧ b.base + 32768 ≤ 232448 := by
  obtain ⟨i,z,(_|_),hv⟩ := b <;>
    simp only [base,Source.base,Source.valid, Matrix.qBase, Matrix.kvBase] at hv ⊢ <;> omega

theorem Fill.range (h : Fill d f G t b u j e) : InRange G e t.1 b.base 32768 := by
  intro l hl
  obtain ⟨n,hs,he,hn⟩ := h.inside _ hl
  have := h.box
  exact ⟨n, by omega, by omega, hn⟩

theorem Write.byte (h : Write f G t i g r k e) (hl : G.In e l) :
    ∃ n < 4, l = shared t.1 (vectorBase t.2 g r + k*4 + n) := by
  obtain ⟨_,_,he⟩ := h.ev
  simpa [Exec.In,Exec.fp,Ev.fp,he,word,eq_comm] using hl

theorem Write.range (h : Write f G t i g r k e) : InRange G e t.1 (oBase g) 32768 := by
  intro l hl
  obtain ⟨n,hn,rfl⟩ := h.byte hl
  have := h.component
  have := vectorBase.bounds t.2 h.vector g
  exact ⟨vectorBase t.2 g r + k*4 + n, by omega, by omega, rfl⟩

theorem Drain.read (h : Drain f G t i g u j e) : ¬G.Writes e := by
  obtain ⟨_,_,he⟩ := h.ev
  simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes]

theorem Consume.read {a : Matrix.Part} (h : Consume f G t b a k j e) : ¬G.Writes e := by
  obtain ⟨_,_,he⟩ := h.ev
  simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes]

/-- An MMA's operand read is no map read. -/
theorem Consume.proxy_ne {a : Matrix.Part} (h : Consume f G t b a k j e) : G.proxy e ≠ .tensormap := by
  obtain ⟨_,_,he⟩ := h.ev
  exact Exec.proxy_ne_tensormap (by simp [Exec.operand?,Exec.acc?,he,Lachesis.Op.operand?])

theorem Touch.window (h : Touch d f G e) (hl : G.In e l) :
    ∃ c n, 3072 ≤ n ∧ n < 232448 ∧ l = shared c n := by
  cases h with
  | @fill _ b _ _ h =>
    obtain ⟨n,lo,hi,he⟩ := h.range _ hl
    have := b.bounds
    exact ⟨_,n,by omega,by omega,he⟩
  | @consume _ b _ _ _ h =>
    obtain ⟨n,lo,hi,he⟩ := h.inside _ hl
    have := b.bounds
    exact ⟨_,n,by omega,by omega,he⟩
  | write h =>
    obtain ⟨n,lo,hi,he⟩ := h.range _ hl
    have := h.half
    unfold oBase at lo hi
    exact ⟨_,n,by omega,by omega,he⟩
  | drain h =>
    obtain ⟨n,lo,hi,he⟩ := h.inside _ hl
    have := h.half
    unfold oBase at lo hi
    exact ⟨_,n,by omega,by omega,he⟩

theorem Write.access (h : Write f G t i g r k e) : G.Writes e ∧ ¬G.Reads e := by
  obtain ⟨_,_,he⟩ := h.ev
  simp [Exec.Reads,Exec.Writes,Exec.acc?,he,Lachesis.Op.reads,Lachesis.Op.writes]

theorem Touch.writes_num (h : Touch d f G e) (hw : G.Writes e)
    (hv : ∀ r, Input d G r → ∃ n, G.rv r = .num n) : ∃ n, G.wv e = .num n := by
  cases h with
  | fill h =>
    rcases h.value with hn | ⟨r,hr,hv'⟩
    · exact hn
    · rw [hv']; exact hv _ hr
  | consume h => exact (h.read hw).elim
  | drain h => exact (h.read hw).elim
  | write h =>
    obtain ⟨_,_,he⟩ := h.ev
    simp [Exec.wv,Exec.acc?,he]

theorem Payload.place {op : AsyncOp} {v n : Nat} (h : Payload f G t p op j e)
    (H : Execution d f G) (hr : InRange G e t.1 v n) (hop : op.asyncProxy = true) (nomap : G.proxy e ≠ .tensormap) :
    G.ctaOf e = t.1.val ∧ G.proxy e = .async := by
  obtain ⟨_,_,_,_,hi⟩ := h.point
  obtain ⟨hj,hop'⟩ := h.issue
  obtain ⟨a,he⟩ := Exec.unitOf_some hj
  have ho := (Exec.obj_unit he).symm.trans h.data.1
  simp only [InRange,Exec.In,Exec.fp,he] at hr
  obtain ⟨_,_,_,_,_,hcta,_,hsp,hhome,_⟩ := H.events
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

end Lachesis.FA4.Staging
