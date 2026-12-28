import Kernels.SpeculativeTree.FineStallClock

/-! # One CTA cannot strand another warp at a block barrier -/

namespace Lachesis.SpeculativeTree.Stall
open Front
variable {S : Launches} {n k : Nat} {calls : Nat → Batch} {σ : Stall S n calls} {t : S.Thread}

theorem local_progress (round : σ.Round k) (ht : t.1.val = k) {b} (hw : σ.Waiting t b)
    (N : Nat → Nat) (f : Nat → Nat → Bool)
    (together : ∀ v w i, i < N v → ticks (f v) i < ticks (f w) (N w))
    (done : ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val →
      ∃ m, σ.Position u m (N (u.2.2.val/32)) (f (u.2.2.val/32))) : False := by
  classical
  let P (p : Nat) := ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
    ∃ m < N (u.2.2.val/32), σ.Position u m (N (u.2.2.val/32)) (f (u.2.2.val/32)) ∧
      ticks (f (u.2.2.val/32)) m = p
  have ex : ∃ p, P p := by
    obtain ⟨i,y⟩ := done t rfl rfl
    exact ⟨_,t,rfl,rfl,i,(y.now.resolve_left (fun h => σ.waiting hw h.2)).1,y,rfl⟩
  let p := Nat.find ex
  obtain ⟨u,hk,hb,m,hm,y,eq⟩ := show P p from Nat.find_spec ex
  let W (j : Nat) := ∃ v : S.Thread, v.1 = t.1 ∧ v.2.1.val = t.2.1.val ∧
    j < N (v.2.2.val/32) ∧ ticks (f (v.2.2.val/32)) j = p ∧ σ.WarpWait v j
  have no : ¬∃ j, W j := by
    intro w
    let j := Nat.find w
    obtain ⟨v,hk',hb',lt,hp,wait⟩ := show W j from Nat.find_spec w
    apply wait.blocked round (by rw [hk',ht])
    intro a ka ba wa
    have ha := ka.trans hk'
    have hb := ba.trans hb'
    obtain ⟨i,r⟩ := done a ha hb
    have hlt : j < N (a.2.2.val/32) := by rw [wa];exact lt
    apply r.offered j _ hlt
    by_contra! smaller
    have hi := smaller.trans hlt
    have le : p ≤ ticks (f (a.2.2.val/32)) i := Nat.find_min' ex ⟨a,ha,hb,i,hi,r,rfl⟩
    have same : ticks (f (a.2.2.val/32)) j = p := by rw [wa,hp]
    rcases r.now with ⟨eq,_⟩|⟨_,wait|⟨bar,_⟩⟩
    · exact hi.ne eq
    · exact Nat.find_min w smaller ⟨a,ha,hb,hi,le_antisymm
        ((ticks_mono _ smaller.le).trans same.le) le,wait⟩
    exact ((ticks_step bar smaller).trans_le (same.le.trans le)).false
  have stage {a : S.Thread} {i} (ka : a.1 = t.1) (ba : a.2.1.val = t.2.1.val)
      (lt : i < N (a.2.2.val/32)) (r : σ.Position a i (N (a.2.2.val/32)) (f (a.2.2.val/32)))
      (same : ticks (f (a.2.2.val/32)) i = p) : σ.CtaWait a p := by
    rcases r.now with ⟨eq,_⟩|⟨_,wait|⟨_,wait⟩⟩
    · exact (lt.ne eq).elim
    · exact (no ⟨i,a,ka,ba,lt,same,wait⟩).elim
    exact same ▸ wait
  apply (stage hk hb hm y eq).blocked round (by rw [hk,ht])
  intro a ka ba
  have ha := ka.trans hk
  have hb := ba.trans hb
  obtain ⟨i,r⟩ := done a ha hb
  rcases r.now with ⟨rfl,_⟩|⟨lt,_⟩
  · exact r.arrived p (eq ▸ together _ _ m hm)
  have le : p ≤ ticks (f (a.2.2.val/32)) i := Nat.find_min' ex ⟨a,ha,hb,i,lt,r,rfl⟩
  rcases le.eq_or_lt with e|lt'
  · exact (stage ha hb lt r e.symm).arrived
  exact r.arrived p lt'

end Lachesis.SpeculativeTree.Stall
