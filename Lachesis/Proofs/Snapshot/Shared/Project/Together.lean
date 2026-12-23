import Proofs.Snapshot.Shared.Project.Arrival

/-!
# Crossing a stretch of warp meetings

If a lagging lane can only be stopped at a warp meeting, choose a
laggard at the smallest meeting ordinal. Every peer has already paid
for that meeting, including the other lanes stuck there. All that
matters about peers past the stretch is that their ordinals are larger.
-/
namespace Lachesis.Project.Stall
open Front Warp

variable {ℓ : KLaunch} {d : KDecoded} (c : Stall (ℓ.prog d))
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat}

def Joining (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) : Prop :=
  let l := Loc.meet t.1 (t.2.val/32) (c.clock t i)
  Early c.X c.D t l ∧ ∃ b k sm v, c.X.WaitsAt c.D b ∧
    c.X.ev b = .own t (t,i) k (.acc ⟨[l],.read sm (.wait (.reached 32)) v⟩)

theorem cross {A : Type}
    (hw : ℓ.nthreads % 32 = 0)
    (plain : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body)
    (lane : A → Fin ℓ.nctas × Fin ℓ.nthreads)
    (cover : ∀ a (t : Fin ℓ.nctas × Fin ℓ.nthreads), t.1 = (lane a).1 → t.2.val/32 = (lane a).2.val/32 → ∃ b, lane b = t)
    (stop : A → Nat) (cuts : ∀ a, c.Cursor (lane a) (stop a)) {done : A → Prop}
    (short : ∀ a, ¬ done a → c.Joining (lane a) (stop a))
    (after : ∀ a b, ¬done a → done b → (lane b).1 = (lane a).1 →
      (lane b).2.val/32 = (lane a).2.val/32 →
      c.clock (lane a) (stop a) < c.clock (lane b) (stop b)) :
    ∀ a, done a := by
  classical
  let step := fun a => c.clock (lane a) (stop a)
  intro start
  by_contra missing
  have bad : ∃ i, ∃ a, ¬done a ∧ step a = i := ⟨_,start,missing,rfl⟩
  obtain ⟨a,ha,number⟩ := Nat.find_spec bad
  obtain ⟨_,b,k,sm,v,pause,blocked⟩ := short a ha
  apply Exec.AnswersLast.not_blocked _ (c.denied b pause)
  apply Warp.answer hw c.run c.events c.stuck c.restricted c.admitted blocked _ (.inl rfl)
  intro t ht hw
  obtain ⟨x,rfl⟩ := cover a t ht hw
  rw [← ht,← hw]
  by_cases hx : done x
  · exact (cuts x).arrived plain (after a x ha hx ht hw)
  have lo : step a ≤ step x := number.trans_le (Nat.find_min' bad ⟨x,hx,rfl⟩)
  rcases lo.eq_or_lt with eq|lt
  · change c.clock _ _ = c.clock _ _ at eq
    rw [eq]
    exact (short x hx).1
  exact (cuts x).arrived plain lt

end Lachesis.Project.Stall
