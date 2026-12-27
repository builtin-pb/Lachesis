import Kernels.DeepSeekRouter.Sync.Script

/-! # CTA phase numbers from full-warp meeting ordinals

No second meeting can occur between consecutive numbered slots.
Count just slots continuing to a CTA barrier. -/

namespace Lachesis.Router.Meet
open Front Exec Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {test : Record → Prop} {P : H.Prefix t test}
    {i j m n pc x : Nat} {u : Told} {act : Nat → Tail}

def barriers (act : Nat → Tail) : Nat → Nat
  | 0 => 0
  | m + 1 => barriers act m + if act m = .cta then 1 else 0

theorem meeting_bar {pc : Nat} {v : Told}
    (r : P.recd i = Dispatch.barrier (S:=S) t m pc v) :
    MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
  rw [r]; exact ⟨0,0,rfl⟩

theorem barrier_at (hi : i < P.cut) :
    H.barAt t i ↔ ∃ m pc v, P.recd i = Dispatch.barrier (S:=S) t m pc v := by
  unfold History.barAt
  rw [P.agree _ hi]
  constructor
  · rintro ⟨pc,m,u,eq⟩
    exact ⟨m,pc,u,Option.some.inj eq⟩
  · rintro ⟨m,pc,u,eq⟩
    exact ⟨pc,m,u,congrArg some eq⟩

private theorem gap (h : i ≤ j) (none : ∀ k, i ≤ k → k < j → ¬H.barAt t k) :
    H.barIndex t j = H.barIndex t i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j lo ih =>
    rw [History.barIndex,ite_eq_right (none j lo (by omega)),Nat.add_zero]
    exact ih (fun k hk lt => none k hk (by omega))

private theorem Visit.low (v : Visit P i m pc x u) (hi : i < P.cut)
    (k : Nat) (hk : k < i) (at_ : H.barAt t k) :
      (P.state k).meets < m := by
    obtain ⟨_,_,_,r⟩ := (barrier_at (P:=P) (hk.trans hi)).mp at_
    exact (strict (P:=P) (meeting_bar r) (fun j _ lt => v.prior j lt) hk).trans_eq v.valid.ordinal

theorem Visit.ordinal (v : Visit P i m pc x u) (hi : i < P.cut)
    (all : ∀ n < m, Mark P n (act n)) : H.barIndex t i = barriers act m := by
  induction m generalizing i pc x u with
  | zero =>
    rw [gap (Nat.zero_le i) (fun k _ h b => (Nat.not_lt_zero _ (v.low hi k h b)))]
    rfl
  | succ m ih =>
    obtain ⟨j,q,y,w,slot,tail⟩ := all m (by omega)
    have lt := slot.earlier v (by omega)
    have rest := ih slot (lt.trans hi) (fun n le => all n (by omega))
    have empty : H.barIndex t i = H.barIndex t (j+1) := by
      apply gap lt
      intro k hk hki hb
      have smaller := v.low hi k hki hb
      have larger := strict (P:=P) slot.valid.offered.choose_spec
        (fun a _ h => v.prior a (by omega)) (show j < k by omega)
      rw [slot.valid.ordinal] at larger
      omega
    have step : H.barAt t j ↔ act m = .cta := by
      rw [barrier_at (P:=P) (lt.trans hi)]
      constructor
      · rintro ⟨_,_,_,h⟩; exact Tail.is_barrier tail h
      intro h
      rw [h] at tail
      obtain ⟨pc,v,e⟩ := tail
      exact ⟨m,pc,v,e⟩
    rw [empty,History.barIndex,rest,barriers]
    simp [step]

end Lachesis.Router.Meet
