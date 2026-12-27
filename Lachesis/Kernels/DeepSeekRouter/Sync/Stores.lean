import Kernels.DeepSeekRouter.Sync.Gates
import Kernels.DeepSeekRouter.Sync.Broadcast
import Kernels.DeepSeekRouter.Contributors

/-! # The writer of a scan or offset word

For a scan word the writer is the last lane of the indexed warp.
For an offset it is the indexed thread itself. A performed read
requires an arrival of that writer even in a restricted execution. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j n c p : Nat} {a b : H.E} {r : Region}
    {l : Location} {v : Val} (D : Watch H)

theorem total_store (hl : l ∈ Region.scan.word c p) (wr : H.X.Writes a)
    (ni : ¬H.X.IsInit a) (hit : H.X.In a l) :
    ∃ t : S.Thread, ∃ ht : t.1.val = 1, rank t = c ∧ warp t = p ∧ lastLane t ∧
      H.X.ev a = .own t (t,totalAt t A.ℓ (D.view t ht).d+6) 0
        (.acc ⟨Region.scan.word (rank t) (warp t),.write .weak ((D.view t ht).s.scanned A.ℓ % 2^32)⟩) := by
  obtain ⟨t,ht,i,x,ev,h⟩ := D.on_word ni (.inr wr) hit hl
  cases h with
  | total last =>
    rw [In,Region.fp ev] at hit
    obtain ⟨_,ea,eb⟩ := Region.disjoint hit hl
    exact ⟨t,ht,ea,eb,last,ev⟩
  | zero | inc | offset =>
    rw [In,Region.fp ev] at hit
    cases (Region.disjoint hit hl).1
  | _ => simp [Writes,acc?,ev,Op.writes] at wr

theorem cursor_store (hl : l ∈ Region.offsets.word c p) (wr : H.X.Writes a)
    (ni : ¬H.X.IsInit a) (hit : H.X.In a l) :
    ∃ t : S.Thread, ∃ ht : t.1.val = 1, rank t = c ∧ tid t = p ∧
      H.X.ev a = .own t (t,(D.view t ht).finish.j+7) 0
        (.acc ⟨Region.offsets.word (rank t) (tid t),.write .weak ((D.view t ht).s.offset t A.ℓ % 2^32)⟩) := by
  obtain ⟨t,ht,i,x,ev,h⟩ := D.on_word ni (.inr wr) hit hl
  cases h with
  | offset =>
    rw [In,Region.fp ev] at hit
    obtain ⟨_,ea,eb⟩ := Region.disjoint hit hl
    exact ⟨t,ht,ea,eb,ev⟩
  | zero | inc | total =>
    rw [In,Region.fp ev] at hit
    cases (Region.disjoint hit hl).1
  | _ => simp [Writes,acc?,ev,Op.writes] at wr

include D in
theorem preceding (ht : t.1.val = 1) (hu : u.1.val = 1) (same : rank u = rank t)
    (read : H.X.ev b = .own t (t,i) 0 (.acc ⟨r.word (rank t) p,.read .weak .ret v⟩))
    (after : n < H.barIndex t i)
    (prior : ∀ j < (D.path u).cut, H.barAt u j → H.barIndex u j = n →
      ∃ q < j, ∃ z, (D.path u).recd q = ⟨[[.acc ⟨r.word (rank u) p,.write .weak z⟩]],[]⟩) :
    ∃ a, H.X.Writes a ∧ ¬H.X.IsInit a ∧ H.X.fp a = r.word (rank t) p ∧ H.X.Cause a b := by
  obtain ⟨e,arr,ord,path⟩ := H.prior_arrival read (t:=u) (Fin.ext (hu.trans ht.symm)) same after
    (by rw [tcgen05,read])
  obtain ⟨j,_,gate,tag,_,he⟩ := H.bar_arrival t arr
  have hj : j < (D.path u).cut := by
    by_contra! le
    cases ((D.path u).behind (D.clear u hu) D.frame he le).2.1
  obtain ⟨q,lt,z,rec⟩ := prior j hj gate (tag.symm.trans ord)
  obtain ⟨a,ha⟩ := H.earlier he (n:=0) (j:=0)
    (z:=.acc ⟨r.word (rank u) p,.write .weak z⟩) (.inl lt)
    (by rw [ownAt,(D.path u).agree _ (lt.trans hj),rec]; rfl)
  refine ⟨a,by rw [Writes,acc?,ha]; rfl,not_init_own ha,by rw [Region.fp ha,same],?_⟩
  have before := CausalPo.ordinary (H.po ha he (.inl lt)) (by rw [tcgen05,ha]) (by rw [tcgen05,he])
  refine H.ok.base_cause (before.base.trans path) (by rw [proxy,ha]) (by rw [proxy,read]) ?_
  rw [address,address,ha,read]; rfl

end Lachesis.Router.Cluster.Watch
