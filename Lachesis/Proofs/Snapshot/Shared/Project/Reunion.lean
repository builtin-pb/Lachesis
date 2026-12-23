import Proofs.Snapshot.Shared.Project.Counter

/-!
# Recover every contributor from a returned count

Use only the arrivals seen by this wait. Inject them into the
participants. Equality of cardinalities recovers each participant's
event, including the ones strictly earlier than the reads-from source.
-/
namespace Lachesis.Exec.Counted
open Warp

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc}
  {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val} {q : E}

theorem reunion (c : G.Counted l) (adm : G.Admitted)
    (finite : {a | G.Arrival l a}.Finite) (peers : Finset I.Th)
    (size : peers.card ≤ n)
    (lane : ∀ a, G.Arrival l a → ∃ u ∈ peers, G.thOf a = some u)
    (unique : ∀ a, G.Arrival l a → ∀ b, G.Arrival l b → G.thOf a = G.thOf b → a = b)
    (wait : G.ev q = .own t r k (.acc ⟨[l],.read s (.wait (.reached n)) v⟩))
    (u : I.Th) (mem : u ∈ peers) :
    ∃ a, G.Arrival l a ∧ G.thOf a = some u ∧ G.Before a q ∧ (G.MorallyStrong a q → G.Obs a q) := by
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
  refine ⟨a,(all a).mp (sub ha),thread,?_,fun moral => .inr ⟨?_,moral⟩⟩
  · have last : G.Before z q :=
      .single (.inr (.inr ⟨_,rf⟩))
    rcases le with rfl | lt
    · exact last
    exact (arrive_before adm c all a (sub ha) z hz lt).trans last
  have current : G.AtomicWith z q := by
    obtain ⟨_,_,_,_,_,ev⟩ := (all z).mp hz
    exact AtomicWith.of_obj ev wait rfl rfl
  rcases le with rfl | lt
  · exact .single ⟨⟨_,rf⟩,current⟩
  have count : G.CountedFp [l] A := CountedFp.of_word adm
    (fun a hw hl => (c.writes hw hl).imp_right (all a).mpr) (by
      intro b hb
      obtain ⟨_,_,_,_,_,ev⟩ := (all b).mp hb
      exact ⟨_,_,_,_,_,_,ev,rfl,fun v => by cases v <;> simp [Upd.eval]⟩)
  exact .tail (count.chain adm a (sub ha) z hz lt) ⟨⟨_,rf⟩,current⟩

end Lachesis.Exec.Counted
