import Kernels.DeepSeekRouter.Selection.Order
import Kernels.DeepSeekRouter.Exclusive

/-! # From the producer stores to the actual halves of the packed route

The two halves may have distinct source events. Each byte of a given
half must have the same source by producer uniqueness and the grid and
cluster orders. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Producer.Tracks H} {E : Producer.Election P} {expert weight : Nat → Nat}
    {t : S.Thread} {i b y : Nat} {v : Val} {e : H.E} (D : Watch H)

private theorem half_value (ht : t.1.val=1)
    (active : slot t < 8*rows A.ℓ) (half : b=0 ∨ b=2)
    (early : i < (D.view t ht).d.arrived t A.ℓ)
    (he : H.X.ev e = .own t (t,i) 0
      (.acc ⟨arrayBytes (S:=S) A.ℓ t .packed (4*slot t+b) 2,.read .weak .ret v⟩))
    (post : E.Wrote .packed (4*slot t+b) 2 y) (small : y < 65536) :
    v = .num y := by
  obtain ⟨u,hu,j,z,dst,hz⟩ := post
  have bound := dst.bound H hu
  have read : H.X.Reads e := by simp [Reads,acc?,he,Op.reads]
  have wr : H.X.Writes z := by simp [Writes,acc?,hz,Op.writes]
  have rfp := H.array_fp bound he
  have wfp := H.array_fp bound hz
  have val : H.X.rv e = v := by simp [rv,acc?,he,Op.rv?]
  rw [← val]
  refine from_words H.ok read rfp (fun _ h => H.global_bits h) ?_ ?_
  · simp only [spanBytes,List.length_map,List.length_range];exact small
  intro f l rf
  obtain ⟨write,_,hit,reader⟩ := H.ok.wf.rf_wf _ _ _ rf
  have here : l ∈ spanBytes A.ℓ .packed (4*slot t+b) 2 := by rw [← rfp];exact reader
  have sp := Producer.global_of_mem H here
  have ni : ¬ H.X.IsInit f := by
    intro init
    refine H.ok.no_read_init rf init wr (by rw [In,wfp];exact here) ?_ ?_
      (D.cross hu ht hz he rfl reader sp)
    · rintro ⟨_,_,eq⟩;rw [hz] at eq;cases eq
    · rintro rfl;rw [hz] at he;cases he
  obtain ⟨q,m,k,a,hf,no,_⟩ := H.payload ni (.inr write) hit (.inl (by rw [sp];decide))
  by_cases hq : q.1.val = 0
  · obtain rfl := Producer.Election.one_writer D.frame hu hq dst hz hf no write here hit
    exact ⟨wfp,by rw [wv,acc?,hz];rfl⟩
  have smallGrid := (H.coords q).1
  exact (H.ok.not_cause_rf rf
    (D.packed_order ht (by omega) active half early he hf no write ⟨l,reader,hit⟩)).elim

private theorem packed (pub : D.Published) (ht : t.1.val=1) (active : slot t < 8*rows A.ℓ)
    {h : Half} (half : b=0 ∨ b=2)
    (mem : (i,packedRead t A.ℓ b h.read) ∈ (D.view t ht).d.actions t A.ℓ)
    (post : E.Wrote .packed (4*slot t+b) 2 y) (small : y < 65536) :
    h.bits = y := by
  let V := D.view t ht
  obtain ⟨_,lt,rec⟩ := V.path.path.record (V.toPublisher.head_mem mem)
  obtain ⟨e,ev⟩ := (pub t ht).earlier lt (k:=0) (j:=0)
    (x:=.acc ⟨arrayBytes (S:=S) A.ℓ t .packed (4*slot t+b) 2,.read .weak .ret h.read⟩)
    (by rw [ownAt,(D.path t).agree _ (lt.trans (pub t ht).lt),rec];rfl)
  have val := D.half_value ht active half lt ev post small
  rw [Half.bits,Half.raw,val]
  change y % 65536 % 65536 = y
  rw [Nat.mod_mod,Nat.mod_eq_of_lt small]

theorem received (del : E.Delivered expert weight) (pub : D.Published)
    (t : S.Thread) (ht : t.1.val=1) (active : slot t < 8*rows A.ℓ) :
    (D.view t ht).d.high.bits = expert (slot t) ∧
    (D.view t ht).d.low.bits = weight (slot t) := by
  have small : expert (slot t) < 65536 := by
    have ids := del.ids (slot t/8) (by omega)
    have eq : 8*(slot t/8)+slot t%8 = slot t := by omega
    rcases ids with good|pad
    · have h := good (slot t%8) (by omega);rw [eq] at h;omega
    have h := pad (slot t%8) (by omega);rw [eq] at h;omega
  obtain ⟨size,lo,hi,_⟩ := del.records _ active
  constructor
  · exact D.packed pub ht active (i:=62) (b:=2) (.inr rfl)
      (by simp [Contribution.actions,active,Contribution.adds,reads]) hi small
  · exact D.packed pub ht active (i:=61) (b:=0) (.inl rfl)
      (by simp [Contribution.actions,active,Contribution.adds,reads]) lo size

#print axioms received
end Lachesis.Router.Cluster.Watch
