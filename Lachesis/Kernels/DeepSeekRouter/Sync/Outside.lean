import Kernels.DeepSeekRouter.Sync.Single
import Kernels.DeepSeekRouter.Sync.Valid
import Kernels.DeepSeekRouter.Sync.Lifetime
import Kernels.DeepSeekRouter.Sync.Reached
import Kernels.DeepSeekRouter.Observe
import Kernels.DeepSeekRouter.Payload

/-! # Every peer read occurs within the owner's lifetime

Among performed events only a histogram read can be remote. It lies
between the reader's first cluster wait and its second release. The
owner exits after its own second wait. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i k p m : Nat} {l : Location} {a b : H.E}
    {c : Region} {op : Op Empty .thread} (D : Watch H)

private theorem local_word
    (ht : t.1.val = 1)
    (ev : H.X.ev a = .own t (t,i) k (.acc ⟨c.word (rank t) p,op⟩))
    (hit : H.X.In a l) : H.X.originCta a = H.X.home l := by
  rw [In,Region.fp ev] at hit
  obtain ⟨_,_,rfl⟩ := Region.mem.mp hit
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [originCta,ev,ctaOf_own ev,H.cta_location,home,ht]
  rfl

private theorem includes_slot {P : Start H t} {j x pc : Nat} {v : Told}
    (live : Exited (S.prog.env t) (P.state P.cut)) (s : Visit P j m pc x v) : j < P.cut := by
  rcases lt_trichotomy j P.cut with lt|rfl|gt
  · exact lt
  · exact (s.valid.live live).elim
  exact (s.prior _ gt live).elim

include D in
private theorem final_wait (ht : t.1.val = 1) (ex : H.X.ev a = .own t (t,i) k .exit) :
    ∃ j : Nat, ∃ n pc v, (H.runs t)[j]? = some (wait (S:=S) t n pc 1 v) := by
  obtain ⟨_,dead,h,eq,rec⟩ := History.Prefix.exit_bounds (D.clear t ht) ex
  have plan := Agenda.cluster (D.view t ht) ht (D.clear t ht)
  have hm : counterMeet t + 1 < limit t := by simp [limit,ht]
  obtain ⟨j,pc,x,v,slot,tail⟩ := plan.complete dead h eq rec _ hm
  have act : tailAt t (counterMeet t + 1) = .wait 1 := by
    have := counter_ge t
    rw [tailAt,ite_eq_right (by omega),action,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left rfl]
  rw [act] at tail
  obtain ⟨q,u,hr⟩ := tail
  exact ⟨_,_,_,_,((D.path t).agree j (includes_slot dead slot)).trans (congrArg some hr)⟩

variable (exits : ∀ t : S.Thread, t.1.val = 1 → ∃ i k e, H.X.ev e = .own t (t,i) k .exit)
include D exits

private theorem peer_lifetime {value : Val} (ht : t.1.val = 1) (hr : m < 8) (live : 8*m < rows A.ℓ)
    (ev : H.X.ev a = .own t
      (t,peerAt A.ℓ (readAt t A.ℓ (D.view t ht).d) m + 22 + min m 1) 0
      (.acc ⟨Region.hist.word m (tid t),.read .weak .ret value⟩))
    (hit : H.X.In a l) : H.X.InLifetime (H.X.home l) a := by
  rw [In,Region.fp ev] at hit
  obtain ⟨_,_,rfl⟩ := Region.mem.mp hit
  obtain ⟨u,⟨hu,home,_⟩,_⟩ := H.thread (j:=1) (c:=m) (n:=0) (by decide) hr (by decide)
  obtain ⟨_,_,b,eb⟩ := exits u hu
  obtain ⟨j,n,pc,v,hw⟩ := D.final_wait hu eb
  obtain ⟨_,_,_,_,_,_,_,_,atHome,_⟩ := H.graph
  rw [atHome]
  change H.X.InLifetime (1,m) a
  rw [← hu,← home]
  let V := D.view t ht
  obtain ⟨_,_,_,ex⟩ := exits t ht
  have end_ := (History.Prefix.exit_bounds (D.clear t ht) ex).2.1
  have wr := ((D.path t).agree _ (includes_slot end_ V.collect)).trans (congrArg some V.record_wait)
  have release : (D.path t).recd (releaseAt t A.ℓ V.d) =
      arrive (S:=S) t 4 1000 1 V.s.release :=
    (V.early.record (by simp [Survey.earlyEvents,Sheet.events])).2.2
  have ar := ((D.path t).agree _ (includes_slot end_ V.release)).trans (congrArg some release)
  refine H.round_lifetime ev ht hu wr ?_ ar ?_ hw eb (by rw [tcgen05,ev])
  · change V.d.arrived t A.ℓ + 1 < peerAt A.ℓ (readAt t A.ℓ V.d) m + 22 + min m 1
    have start := (timeline t A.ℓ V.d).1
    have := (peer_bounds A.ℓ (readAt t A.ℓ V.d) m).1
    omega
  · change peerAt A.ℓ (readAt t A.ℓ V.d) m + 22 + min m 1 < releaseAt t A.ℓ V.d
    unfold releaseAt
    have := read_before hr live (readAt t A.ℓ V.d)
    omega

theorem no_outside : ¬H.X.OutsideLifetime := by
  rintro ⟨a,l,remote|cancel,bad⟩
  · have ni := remote.not_init
    obtain ⟨op,hit,space,away⟩ := remote
    have use : H.X.space l ≠ .res := by rcases space with h|h <;> rw [h] <;> simp
    obtain ⟨t,i,k,x,ev,no,_⟩ := H.payload ni op hit (.inl use)
    by_cases producer : t.1.val = 0
    · exact away (H.producer_local producer ev hit space)
    have ht : t.1.val = 1 := by have := (H.coords t).1; omega
    obtain ⟨rfl,mem⟩ := D.memory ht ev no hit
    rcases space with space|space <;> rw [space] at mem
    · cases mem with
      | peer _ hr live => exact bad (D.peer_lifetime exits ht hr live ev hit)
      | _ => exact away (local_word ht ev hit)
    · cases mem
  · exact H.no_cancel_in cancel

theorem not_faulty (good : ¬H.X.Wrong) : ¬H.X.Faulty := by
  rintro (wrong|outside|leak)
  · exact good wrong
  · exact D.no_outside exits outside
  · exact H.valid.2.1 leak

end Lachesis.Router.Cluster.Watch
#print axioms Lachesis.Router.Cluster.Watch.not_faulty
