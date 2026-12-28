import Kernels.SpeculativeTree.Stall

/-! # A refused meeting cannot have started at a stall

A refusal has just two stages, the offer and a failure. No blocking access or grid wait can intervene. If the offer was done, the failure would have had to be done too. -/

namespace Lachesis.SpeculativeTree
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

def History.Ready (H : History S programs n calls) : Prop :=
  (∀ t, H.Present t) ∨ ∀ (t : S.Thread) i l x ins,
    (H.runs t)[i]? = some (refused l x ins) → ¬∃ e, H.X.ev e = .own t (t,i) 0 (.meet l x ins)

namespace Stall
variable (σ : Stall S n calls) {t : S.Thread}

private theorem prior_refusal {i l x ins m f}
    (record : (σ.runs t)[i]? = some (refused l x ins))
    (hm : σ.X.ev m = .own t (t,i) 0 (.meet l x ins))
    (hf : σ.X.ev f = .own t (t,i) 1 .fail)
    {b} (before : b = f ∨ σ.X.po b f) :
    σ.X.po b m ∨ b = f ∨ σ.X.ev b = .own t (t,i) 0 (.meet l x ins) := by
  rcases before with eq | ⟨u,q,r,k,k',y,z,hb,hf',ord⟩
  · exact .inr (.inl eq)
  rw [hf] at hf'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Event.own.inj hf'
  rcases ord with lt | ⟨rfl,lt⟩
  · exact .inl ⟨_,_,_,_,_,_,_,hb,hm,.inl lt⟩
  obtain rfl : k = 0 := by omega
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,eq,_,at_⟩ := Prog.own_name hn hb
  obtain rfl : n = i := (Prod.mk.inj eq).2.symm
  rw [ownAt,record] at at_
  cases j <;> simp [refused] at at_
  subst y
  exact .inr (.inr hb)

theorem accepts : σ.H.Ready := by
  right
  rintro t i l x ins record ⟨m,hm⟩
  have em := σ.hp.own_iff.mp hm
  have meet : σ.X.IsThread m.val := ⟨_,_,_,_,em⟩
  have held := σ.hang.2.1.1.1 _ meet m.property
  have incta : σ.R (σ.X.clu (σ.X.cta t)) := by simpa [cluOf,ctaOf_own em] using held
  have hr : (σ.runs t)[i]? = some (refused l x ins) := record
  obtain ⟨f,hf⟩ := σ.hx.own_event (t := t) (i := i) (k := 1) (j := 0) (x := .fail)
    (by rw [ownAt,hr]; rfl)
  have thread : σ.X.IsThread f := ⟨_,_,_,_,hf⟩
  have miss : ¬σ.D f := fun d => σ.clean ⟨⟨f,d⟩,_,_,_,σ.hp.own_iff.mpr hf⟩
  rcases (σ.hang.2.1.2 f thread).mp miss with ⟨_,b,hw,lt⟩|⟨u,hu,back⟩
  · have block := hw.2.1
    rcases σ.prior_refusal hr em hf lt with h|rfl|eb
    · exact hw.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ m.property h)
    · simp [blocks,acc?,hf] at block
    · simp [blocks,acc?,eb] at block
  · obtain rfl : t = u := by simpa [thOf,hf] using hu
    obtain ⟨held,w,v,wait,pending,lt⟩ := back.resolve_right fun h => h.1 incta
    rcases σ.prior_refusal hr em hf lt with h|rfl|ew
    · exact (σ.hang.2.1.2 m.val meet).mpr
        (.inr ⟨_,by simp [thOf,em],.inl ⟨held,w,v,wait,pending,.inr h⟩⟩) m.property
    · simp [WaitsFor,IsStart,hf] at wait
    · simp [WaitsFor,IsStart,ew] at wait

end Stall
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Stall.accepts
