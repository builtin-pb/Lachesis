import Kernels.DeepSeekRouter.Passage
import Kernels.DeepSeekRouter.Resident
import Kernels.DeepSeekRouter.Answer

/-! # Where the first blocked instruction can be

An unfinished warp rendezvous may be at the cut itself. In this case
its arrival and wait are still known, even though its returned operand
is not. All other waits which can strand the first busy grid are
strictly inside the prefix. -/

namespace Lachesis.Router.Stall
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} (σ : Stall g S A B)
  {t : S.Thread} {b : σ.E} {i k n : Nat} {x : Ev Location} {allow : Record → Prop}

private theorem siblings (ρ : σ.Round n) (ht : t.1.val = n)
    (hb : σ.X.ev b = .own t (t,i) k x) (wait : σ.X.WaitsAt σ.D b) :
    σ.H.Seen t i k := by
  intro j z hw hz
  obtain ⟨a,ha⟩ := σ.hx.own_event hz
  suffices σ.D a from ⟨⟨a,this⟩,σ.hp.own_iff.mpr ha⟩
  by_contra bad
  obtain ⟨_,w,hw',rfl|po⟩ := ((σ.hang.2.1.2 a ⟨_,_,_,_,ha⟩).mp bad).resolve_right
    (σ.free ρ.prior ht (by simp [thOf,ha]))
  · have block := hw'.2.1
    unfold Witnessed at hw
    split at hw <;> simp_all only [blocks,acc?,Op.mapR,Op.blocks,Option.any_some,Option.any_none,
      Bool.false_eq_true]
  · obtain ⟨_,_,_,_,_,_,_,h,ha',p⟩ := po
    cases ha.symm.trans ha'
    exact hw'.1 (wait.2.2 w ⟨_,_,_,_,_,_,_,h,hb,p⟩)

theorem wait_position (ρ : σ.Round n) (ht : t.1.val = n) (P : σ.H.Prefix t allow)
    (clear : P.Clear) (pending : σ.X.WaitsAt σ.D b) (hb : σ.X.ev b = .own t (t,i) k x) :
    (i < P.cut ∧ AllReduce.Record.Has (P.recd i) k x) ∨
    (i = P.cut ∧ k = 1 ∧ ∃ sem v, x = .acc ⟨[(S.prog.env t).meet full (P.state P.cut).meets],
      .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩) := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨m,j,eq,_,hx⟩ := Prog.own_name hn hb
  obtain rfl : i = m := (Prod.mk.inj eq).2
  change ownAt σ.H.runs t i k j = some x at hx
  rcases lt_or_ge i P.cut with early|le
  · exact .inl ⟨early,j,by simpa [ownAt,P.agree _ early] using hx⟩
  have seen : σ.H.Seen t P.cut 0 := by
    by_cases lt : P.cut < i ∨ P.cut = i ∧ 0 < k
    · exact fun _ _ _ h => σ.before_wait pending hb lt h
    obtain rfl : i = P.cut := by omega
    obtain rfl : k = 0 := by omega
    exact σ.siblings ρ ht hb pending
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp (id hx)
  have hr := List.getElem?_eq_getElem (le.trans_lt (List.getElem?_eq_some_iff.mp hi).1)
  have blocked := clear _ hr seen
  obtain ⟨o,ins,_,reply⟩ := blocked.stand
  have after : ¬ (P.cut < i ∨ P.cut = i ∧ 1 < k) :=
    fun h => blocked.missing (fun _ hz => σ.before_wait pending hb h hz)
  obtain rfl : i = P.cut := by omega
  rw [ownAt,hr,Option.bind_some] at hx
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have block := pending.2.1
    obtain ⟨_,_,hv⟩ := reply.arrive
    rw [hv] at hx
    rcases j with _|_|j <;> simp at hx
    all_goals subst x; simp [blocks,acc?,hb,Op.blocks] at block
  · obtain ⟨_,_,hv⟩ := reply.wait
    rw [hv] at hx
    cases j <;> simp at hx
    exact .inr ⟨rfl,rfl,_,_,hx.symm⟩

end Lachesis.Router.Stall
#print axioms Lachesis.Router.Stall.wait_position
