import Kernels.DeepSeekRouter.Sync.Level
import Kernels.DeepSeekRouter.Replay
import Kernels.DeepSeekRouter.Sync.BarAnswer
import Kernels.DeepSeekRouter.Sync.RoundAnswer

/-! # Arrivals up to a given waiting rank

An even rank requires all warp arrivals through its slot. Advancing
one more step adds that slot's block or cluster arrival, if any. -/

namespace Lachesis.Router
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {test : Record → Prop}
    {i j k m n pc x : Nat} {v : Told}

namespace History
variable {P : H.Prefix t test}

def Heard (H : History g S A B) (t : S.Thread) (m : Nat) : Prop :=
  ∃ a q k s v, H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

structure SentTail (H : History g S A B) (t : S.Thread) (m : Nat) : Prop where
  block : tailAt t m = .cta → ∃ i pc v,
    (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v) ∧ H.Posted t i 2 ∧
      H.barIndex t i = barriers (tailAt t) m
  release : ∀ d, tailAt t m = .arrive d → ∃ i pc v,
    (H.runs t)[i]? = some (Cluster.arrive (S:=S) t m pc d v) ∧ H.Posted t i 2

def Reached (H : History g S A B) (t : S.Thread) (r : Nat) : Prop :=
  ∀ m < limit t, (2*level t m ≤ r → H.Heard t m) ∧
    (2*level t m + 1 ≤ r → H.SentTail t m)

theorem Reached.lower {r s : Nat} (h : H.Reached t r) (le : s ≤ r) : H.Reached t s :=
  fun m hm => ⟨fun x => (h m hm).1 (x.trans le),fun x => (h m hm).2 (x.trans le)⟩

theorem posted_meeting (slot : Visit P i m pc x v) (hi : i < P.cut)
    (post : H.Posted t i 0) : H.Heard t m := by
  obtain ⟨a,ev⟩ := post (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
    .rmw .weak .rendezvousArrive none (v.own 0)⟩)
    (by rw [ownAt,P.agree _ hi,Option.bind_some,slot.shape.stages.1]; rfl)
  exact ⟨a,_,_,_,_,ev⟩

theorem posted_tail (slot : Visit P i m pc x v)
    (tail : (tailAt t m).record (S:=S) t m (P.recd i)) (hi : i < P.cut)
    (post : H.Posted t i 2) (all : ∀ n < m, Mark P n (tailAt t n)) :
    H.SentTail t m where
  block := by
    intro eq
    rw [eq] at tail
    obtain ⟨_,_,h⟩ := tail
    exact ⟨i,_,_,(P.agree _ hi).trans (congrArg some h),post,slot.ordinal hi all⟩
  release := by
    intro d eq
    rw [eq] at tail
    obtain ⟨_,_,h⟩ := tail
    exact ⟨i,_,_,(P.agree _ hi).trans (congrArg some h),post⟩

end History

theorem History.Prefix.exit_bounds {P : H.Prefix t test}
    (clear : P.Clear) {q k e} (he : H.X.ev e = .own t q k .exit) :
    H.Present t ∧ Exited (S.prog.env t) (P.state P.cut) ∧
    ∃ n, P.cut = n+1 ∧ P.recd n = ⟨[[.exit]],[]⟩ := by
  obtain ⟨n,_,hr,len,_,_⟩ := H.exit_pos he
  obtain ⟨all,ex⟩ := H.exit_last he
  have whole := P.whole clear all
  obtain ⟨y,tail⟩ := P.suffix
  have issued := P.tail_from tail (Nat.zero_le P.cut)
  rw [P.start,List.drop_zero] at issued
  rw [show (H.runs t).drop P.cut = [] by rw [whole,List.drop_length]] at tail
  obtain rfl : y = P.state P.cut := tail
  exact ⟨all,ex issued,n,whole.trans len,Option.some.inj ((P.agree n (by omega)).symm.trans hr)⟩

namespace Stall
variable (σ : Stall g S A B) {P : σ.H.Prefix t test}

theorem finished_reached (fin : σ.Finished t) (p : Agenda P) (r : Nat) :
    σ.H.Reached t r := by
  obtain ⟨_,_,_,he⟩ := fin
  obtain ⟨all,ex,i,eq,hr⟩ := History.Prefix.exit_bounds p.clear he
  have marks := p.complete ex i eq hr
  intro m hm
  obtain ⟨j,q,a,w,v,tail⟩ := marks _ hm
  have lt : j < P.cut := by
    rcases lt_trichotomy j P.cut with lt | rfl | gt
    · exact lt
    · exact (v.valid.live ex).elim
    exact (v.prior _ gt ex).elim
  exact ⟨fun _ => History.posted_meeting v lt (fun h => all h),
    fun _ => History.posted_tail v tail lt (fun h => all h) (fun _ h => marks _ (h.trans hm))⟩

end Stall
end Lachesis.Router
