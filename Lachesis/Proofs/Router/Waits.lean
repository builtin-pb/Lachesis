import Proofs.Router.Barrier
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Idle

/-!
# A stalled execution of the router always has an answer

Every warp has seven rendezvous up to and including the warp part of
`bar.sync`. Only warp zero continues beyond the CTA barrier. At the first
unanswered warp wait all its lanes must already have arrived. For a wait
after the CTA barrier this uses the same argument for the CTA wait, whose
256 arrivals are available once the first seven warp waits are ruled out.
The argument takes place on the done part of the execution, so it does
not assume the entire stalled execution is admitted.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type}

def rounds (tid : Nat) : Nat := if tid/32 = 0 then 36 else 7

section

variable (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
  (D : E → Prop) (t : Fin ℓ.nctas × Fin ℓ.nthreads)

/-- Arrivals available after completing the first `n` warp rendezvous and,
for `n ≥ 7`, issuing the CTA arrival. -/
def Reached (n : Nat) : Prop :=
  (∀ m, m < n → Warp.Early G D t (.meet t.1 (t.2.val/32) m)) ∧
    (7 ≤ n → ∃ a, D a ∧ G.Arrives (.bar t.1 0) 0 256 1 t a)

def WarpStop (m : Nat) : Prop :=
  ∃ b r k sm v, G.WaitsAt D b ∧
    G.ev b = .own t r k (.acc ⟨[.meet t.1 (t.2.val/32) m],.read sm (.wait (.reached 32)) v⟩) ∧
    m < rounds t.2.val ∧ (∀ i ≤ m, Warp.Early G D t (.meet t.1 (t.2.val/32) i)) ∧
    (7 ≤ m → ∃ a, D a ∧ G.Arrives (.bar t.1 0) 0 256 1 t a)

def BarStop : Prop :=
  ∃ a b, G.WaitsAt D b ∧ G.Arrives (.bar t.1 0) 0 256 1 t a ∧
    G.WaitsOn (.bar t.1 0) (G.rv a).phase t b ∧ G.po a b ∧ Reached G D t 7

/-- The three possibilities for a lane at a proposed stall. -/
def AtStop : Prop :=
  ((∀ e, G.thOf e = some t → D e) ∧ Reached G D t (rounds t.2.val)) ∨
    (∃ m, WarpStop G D t m) ∨ BarStop G D t

end

variable {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}

theorem no_stall (hc : barrierCheck d) (hb : ℓ.block = (256,1,1))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (hh : G.HangAt D) (h : ∀ t, AtStop G D t) : False := by
  have no_bar (hno : ∀ m < 7, ∀ t, ¬WarpStop G D t m) (t) : ¬BarStop G D t := by
    rintro ⟨a,b,hw,ha,hb',hp,-⟩
    refine hh.no_answer hw ?_
    intro H hH haH
    obtain ⟨w,hi⟩ := he.initial (.bar t.1 0)
    refine Exec.BarWord.answer hh (fun _ _ _ => he.upTo.po_trans) hH haH (bar_word hc hb hr he t.1)
      ⟨_,_,hi⟩ (by simp [Exec.In,Exec.fp,hi]) hw ha hb' hp ?_
    intro u hu
    obtain ⟨_,_,_,_,_,hcta,-⟩ := id he
    have heq : u.1.val = t.1.val := by rw [hcta] at hu; exact hu
    rw [← heq]
    suffices ∃ a', D a' ∧ G.Arrives (.bar u.1 0) 0 256 1 u a' from
      let ⟨a',hd,harr⟩ := this
      ⟨a',harr,rfl,hd⟩
    rcases h u with ⟨-,hu⟩ | ⟨m,hs⟩ | ⟨-,-,-,-,-,-,hu⟩
    · exact hu.2 (by unfold rounds; split <;> decide)
    · by_cases hm : m < 7
      · exact (hno _ hm _ hs).elim
      obtain ⟨_,_,_,_,_,-,-,-,-,hu⟩ := hs
      exact hu (Nat.le_of_not_gt hm)
    · exact hu.2 le_rfl
  have no_warp : ∀ m t, ¬WarpStop G D t m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    rintro t ⟨b,r,k,sm,v,hw,hev,hm,-,-⟩
    refine hh.no_answer hw ?_
    intro H hH haH
    refine Warp.answer (by simp [KLaunch.nthreads,hb]) hr he hh hH haH hev ?_ (.inl rfl)
    intro u hu hwarp
    rw [← hu,← hwarp]
    rcases h u with ⟨-,hs⟩ | ⟨j,hs⟩ | hs
    · exact hs.1 m (by simpa only [rounds,hwarp] using hm)
    · by_cases hj : j < m
      · exact (ih _ hj _ hs).elim
      obtain ⟨_,_,_,_,_,-,-,-,hu,-⟩ := hs
      exact hu m (Nat.le_of_not_gt hj)
    · by_cases hj : m < 7
      · obtain ⟨-,-,-,-,-,-,hu⟩ := hs
        exact hu.1 m hj
      exact (no_bar (fun i hi => ih i (by omega)) _ hs).elim
  obtain ⟨e,⟨t,r,k,x,hev⟩,hne⟩ := hh.2.2.2.1
  rcases h t with ⟨hd,-⟩ | ⟨m,hs⟩ | hs
  · exact hne (hd _ (by simp [Exec.thOf,hev]))
  · exact no_warp _ _ hs
  · exact no_bar (fun m _ => no_warp m) _ hs

#print axioms no_stall

end Lachesis.Router
