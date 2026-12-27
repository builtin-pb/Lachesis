import Kernels.AllReduce.Observed
import Kernels.DeepSeekRouter.Producer.Length
import Kernels.DeepSeekRouter.Words

/-! # Producer memory operations, by destination

The two halfwords of a packed entry are distinct stores. The extra
zeroing by a one-row grid occupies the second half of scratch. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B} {kℓ : KLaunch}
    {t : S.Thread} {i k n j : Nat} {d : Trace g kℓ t} {r : Record}
    {a : Access Location Empty .thread}

inductive Emission (d : Trace g kℓ t) : Nat → Arr → Nat → Nat → Nat → Prop where
  | clear (h : slot t < 512) : Emission d 70 .scratch (4*slot t) 4 0
  | extra (rows : Router.rows kℓ = 1) (h : slot t < 256) :
      Emission d 78 .scratch (4*(slot t+256)) 4 0
  | lo (h : group t = 0) (hl : lane t < 8) :
      Emission d (packAt (d.detail h).groups (Trace.start g kℓ t)+12)
        .packed (4*out t) 2 ((d.detail h).weight%65536)
  | hi (h : group t = 0) (hl : lane t < 8) :
      Emission d (packAt (d.detail h).groups (Trace.start g kℓ t)+13)
        .packed (4*out t+2) 2 ((d.detail h).expert%65536)
  | weight (h : group t = 0) (hl : lane t < 8) :
      Emission d (weightsAt (d.detail h).groups (Trace.start g kℓ t)+16)
        .weight (2*out t) 2 ((d.detail h).weight%65536)

inductive Publish (d : Trace g kℓ t) : Nat → Nat → Nat → Prop where
  | raw : Publish d (tanhAt g kℓ t+6) (tid t) d.phase.scores.v
  | score : Publish d (tanhAt g kℓ t+13) (256+tid t) d.phase.scores.score
  | sum (h : isLeader t) : Publish d (electionAt g kℓ t+17) (512+group t) d.phase.sum

inductive Use (d : Trace g kℓ t) : Nat → Access Location Empty .thread → Space → Prop where
  | field (i o n v) : Use d i ⟨paramBytes (S:=S) t.1 (arg g) o n,.read .weak .ret v⟩ .param
  | input (i x o n v) (hx : x = Arr.bias ∨ x = Arr.logits)
      (bound : o+n ≤ x.bytes g kℓ) :
      Use d i ⟨arrayBytes (S:=S) kℓ t x o n,.read .weak .ret v⟩ .global
  | emit {i x o n v} (dest : Emission d i x o n v) :
      Use d i ⟨arrayBytes (S:=S) kℓ t x o n,.write .weak v⟩ .global
  | post {i n v} (pub : Publish d i n v) :
      Use d i ⟨sharedWord (S:=S) t n,.write .weak v⟩ .shared
  | take (i n v) (after : d.meetAt 6 < i) :
      Use d i ⟨sharedWord (S:=S) t n,.read .weak .ret v⟩ .shared
  | save (z : group t = 0) (n : Nat) (hn : n < 8) :
      Use d (savedAt (d.detail z).groups (Trace.start g kℓ t) n)
        ⟨localWord (S:=S) t n,.write .weak (stored (d.detail z) n)⟩ .local
  | restore (z : group t = 0) (hl : lane t < 8) :
      Use d (probeReadAt (d.detail z).groups (Trace.start g kℓ t))
        ⟨localWord (S:=S) t (lane t),.read .weak .ret (.num (d.detail z).expert)⟩ .local

theorem meet_object (m : Nat) (hh : AllReduce.Record.Has (d.meetRecord m) k (.acc a)) :
    a.op.obj = true := by
  obtain ⟨st,hs,hx⟩ := hh.mem
  unfold Trace.meetRecord at hs
  split at hs <;> simp [Dispatch.ballot,Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
  case' isTrue => rcases hs with rfl|rfl|rfl|rfl
  case' isFalse => rcases hs with rfl|rfl
  all_goals
    simp at hx
    subst a
    rfl

private theorem single {a b : Access Location Empty .thread}
    (hit : AllReduce.Record.Has ⟨[[.acc b]],[]⟩ k (.acc a)) : k = 0 ∧ a = b := by
  obtain ⟨j,hj⟩ := hit
  cases k <;> cases j <;> simp_all

set_option maxHeartbeats 1200000 in
theorem Trace.Actual.use {d : Trace g A.ℓ t} (he : d.Actual i r) (H : History g S A B) (ht : t.1.val = 0)
    (hh : AllReduce.Record.Has r k (.acc a)) (no : a.op.obj = false) :
    k = 0 ∧ ∃ sp, Use d i a sp := by
  obtain ⟨hr,hu⟩ := limits H ht
  cases he with
  | meet m _ => exact (Bool.false_ne_true (no.symm.trans (meet_object m hh))).elim
  | signal | exit | wait =>
    obtain ⟨st,hs,hx⟩ := hh.mem
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hx
  | pair =>
    obtain ⟨j,hj⟩ := hh
    cases k with
    | succ => cases hj
    | zero =>
      refine ⟨rfl,.param,?_⟩
      obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hj
      obtain rfl := Option.some.inj hs.symm
      have mem := List.mem_of_getElem? hx
      simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at mem
      rcases mem with rfl|rfl <;> exact .field _ _ _ _
  | sigmoid h hl =>
    obtain ⟨rfl,rfl⟩ := single hh
    have b := d.after_barrier h hl
    exact ⟨rfl,_,.take _ _ _ (b.1.trans b.2.1)⟩
  | member h _ _ _ hi _ =>
    obtain ⟨rfl,rfl⟩ := single hh
    have eq := d.last_group h
    refine ⟨rfl,_,.take _ _ _ ?_⟩
    rw [d.meetAt_bar]
    unfold groupsAt start at eq; split_ifs at eq <;> omega
  | _ =>
    obtain ⟨rfl,rfl⟩ := single hh
    first
      | exact ⟨rfl,_,.field _ _ _ _⟩
      | exact ⟨rfl,_,.input _ .bias _ _ _ (.inl rfl) (by simp [Arr.bytes,Arr.width,Arr.length]; omega)⟩
      | exact ⟨rfl,_,.input _ .logits _ _ _ (.inr rfl) (by
          change g.width * slot t + g.width ≤ g.width * (256 * rows A.ℓ)
          rw [← Nat.mul_succ]
          apply Nat.mul_le_mul_left
          unfold slot; omega)⟩
      | exact ⟨rfl,_,.post .raw⟩
      | exact ⟨rfl,_,.post .score⟩
      | exact ⟨rfl,_,.post (.sum (by assumption))⟩
      | exact ⟨rfl,_,.emit (.clear (by assumption))⟩
      | exact ⟨rfl,_,.emit (.extra (by assumption) (by assumption))⟩
      | exact ⟨rfl,_,.emit (.lo (by assumption) (by assumption))⟩
      | exact ⟨rfl,_,.emit (.hi (by assumption) (by assumption))⟩
      | exact ⟨rfl,_,.emit (.weight (by assumption) (by assumption))⟩
      | exact ⟨rfl,_,.save _ _ (by assumption)⟩
      | exact ⟨rfl,_,.restore _ (by assumption)⟩
      | exact ⟨rfl,_,.take _ _ _ (by rw [d.meetAt_bar]; unfold start; omega)⟩

end Lachesis.Router.Producer
