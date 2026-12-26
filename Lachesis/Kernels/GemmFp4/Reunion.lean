import Proofs.Kit.Warp.Valid
import Proofs.Kit.Path
import Kernels.GemmFp4.RoundWord

/-!
# Recover every contributor from a returned count

Use only the arrivals seen by this wait. Inject them into the
participants. Equality of cardinalities recovers each participant's
event, including the ones strictly earlier than the reads-from source.
-/
namespace Lachesis.Exec.Counted
open Warp

variable {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} [I.Lone l]
  {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val} {q : E}

theorem reunion (c : G.Counted l) (adm : G.Admitted)
    (finite : {a | G.Arrival l a}.Finite) (peers : Finset I.Th)
    (size : peers.card ≤ n)
    (lane : ∀ a, G.Arrival l a → ∃ u ∈ peers, G.thOf a = some u)
    (unique : ∀ a, G.Arrival l a → ∀ b, G.Arrival l b → G.thOf a = G.thOf b → a = b)
    (wait : G.ev q = .own t r k (.acc ⟨[l],.read s (.wait (.reached n)) v⟩))
    (u : I.Th) (mem : u ∈ peers) :
    ∃ a, G.Arrival l a ∧ G.thOf a = some u ∧ (G.MorallyStrong a q → G.Obs a q) := by
  classical
  let A := finite.toFinset
  have all (x) : x ∈ A ↔ G.Arrival l x := by simp [A]
  obtain ⟨z,hz,rf,num⟩ := c.source adm all ((Finset.card_pos.mpr ⟨u,mem⟩).trans_le size) wait
  let B := insert z (A.filter (G.co · z))
  have sub : B ⊆ A := Finset.insert_subset hz (Finset.filter_subset ..)
  have enough : peers.card ≤ B.card := by
    unfold B
    rw [Finset.card_insert_of_notMem
      (by simp [adm.wf.co_irrefl z] : z ∉ A.filter (G.co · z))]
    exact size.trans num
  have contained : B.image G.thOf ⊆ peers.image some := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,th⟩ := lane b ((all b).mp (sub hb))
    exact Finset.mem_image.mpr ⟨y,hy,th.symm⟩
  have inj : Set.InjOn G.thOf (B : Set E) :=
    fun x h y g => unique x ((all x).mp (sub h)) y ((all y).mp (sub g))
  have onto := Finset.eq_of_subset_of_card_le contained
    (Finset.card_image_le.trans (enough.trans (Finset.card_image_of_injOn inj).symm.le))
  obtain ⟨a,ha,thread⟩ := Finset.mem_image.mp
    (onto.symm ▸ Finset.mem_image_of_mem some mem : some u ∈ B.image G.thOf)
  have le : a = z ∨ G.co a z := by
    rcases Finset.mem_insert.mp ha with eq | hb
    · exact .inl eq
    have := (Finset.mem_filter.mp hb).2
    exact .inr this
  refine ⟨a,(all a).mp (sub ha),thread,fun moral => .inr ⟨?_,moral⟩⟩
  have current : G.AtomicWith z q := by
    obtain ⟨_,_,_,_,_,ev⟩ := (all z).mp hz
    exact AtomicWith.of_obj ev wait rfl rfl
  rcases le with rfl | lt
  · exact .single ⟨.of_lone rf fun _ => c.one (adm.wf.rf_wf _ _ _ rf).2.2.2,current⟩
  have count : G.CountedFp [l] A := CountedFp.of_word adm
    (fun a hw hl => (c.writes hw hl).imp_right (all a).mpr) (by
      intro b hb
      obtain ⟨_,_,_,_,_,ev⟩ := (all b).mp hb
      exact ⟨_,_,_,_,_,_,ev,rfl,fun v => by cases v <;> simp [Upd.eval]⟩)
  exact .tail (count.chain adm a (sub ha) z hz lt) ⟨.of_lone rf fun _ => c.one (adm.wf.rf_wf _ _ _ rf).2.2.2,current⟩

end Lachesis.Exec.Counted

/-! # A restricted initialization fence released by a cluster arrival -/

namespace Lachesis.GemmFp4
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p m i j : Nat}

namespace Cluster
open Exec
variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {s : Fin ℓ.nctas × Fin ℓ.nthreads} {a b f seed : E} {v z : Val} {o : Wr}

theorem carried (he : (ℓ.prog d).ExecutesUpTo runs G) (same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1)
    (ea : G.ev a = .own s (s,i) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v⟩))
    (eb : G.ev b = .own t (t,j) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog d).env t).cluSize)) z⟩))
    (seen : G.Obs a b)
    (init : G.IsMbarInit seed) (fence : G.ev f = .own s (s,p) 0 (.fence (.restricted .mbarInit)))
    (first : G.po seed f) (second : G.po f a) : G.BaseCause seed b := by
  have group : G.cluOf f = G.cluOf b := by
    have ⟨_,_,_,_,_,_,clu,_⟩ := he
    rw [cluOf,cluOf,he.own_cta fence,he.own_cta eb,clu]
    exact same
  have strong : G.MorallyStrong f b := by
    refine ⟨.inr ⟨?_,?_⟩,by rw [proxy,proxy,fence,eb],?_⟩
    · simp [ScopeIncludes,scope?,fence,group]
    · simp [ScopeIncludes,scope?,acc?,eb,Op.scope?,group]
    simp [IsMemOp,Exec.Reads,Writes,acc?,fence]
  have release : G.RelPattern f a := by
    refine ⟨by rw [rel,fence]; rfl,.inr ⟨?_,.inl ⟨second,.inl ?_⟩⟩⟩
    · rw [Exec.strong,scope?,acc?,ea]; rfl
    simp [Writes,acc?,fence]
  have acquire : G.AcqPattern b b :=
    ⟨Exec.heads_own eb rfl (by simp [Op.query]),by simp [acq,acc?,eb,Op.acq],.inl rfl⟩
  have ordinary : G.tcgen05 seed = false := by obtain ⟨_,_,_,_,_,hz⟩ := init; rw [tcgen05,hz]
  exact (CausalPo.ordinary first ordinary (by rw [tcgen05,fence])).base.reach.trans (.single (.inr (.inl
    ⟨⟨.inr ⟨a,b,release,seen,acquire⟩,strong,by rintro rfl; rw [fence] at eb; cases eb⟩,
      by rw [Restricts,fence]; exact ⟨init,first⟩,restricts_all (not_restrictedFence_acc eb) seed⟩)))

end Cluster
end Lachesis.GemmFp4
