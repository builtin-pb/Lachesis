import Kernels.FA4Backward.Main.PortHit

/-! # A physical word for the plan

The word is already protected at the first test in an incomplete
execution. The actual mbarrier.init is its initial version. -/

namespace Lachesis.Backward.Main.plan
open Front Setup Exec Port

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {c p : Nat} {e z : H.E}

theorem aligned (left : H.X.fp e = sharedBytes c p 8)
    (right : H.X.fp z = sharedBytes c p 8) : H.X.SameFp e z := by
  intro l
  rw [In,In,left,right]

theorem seeded
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hp : p ∈ Init.offsets) (fresh : Init.Seeded D H pos c p z) :
    (plan D H pos).Word H.X (.mb c p) z := by
  have hl := List.mem_of_getElem? (sharedBytes_get (c:=c) (p:=p) (by decide : 0 < 8))
  have hz := hl
  rw [← fresh.fp] at hz
  have reader {b} (rd : H.X.Reads b) (hf : H.X.SameFp b z) (ni : ¬H.X.IsInit b) :
      H.X.obj b ∧ H.X.Cause z b := by
    rcases touch emb hp hl ni ((hf _).2 hz) with init|⟨t,j,r⟩
    · exact ((initial_facts init).2.2.1 rd).elim
    obtain ⟨y,old,bc⟩ := visible emb rounds hp r
    exact ⟨r.obj,fresh.eq old ▸ bc⟩
  obtain ⟨ni,wr,nr,_⟩ := initial_facts fresh
  refine ⟨⟨_,hz⟩,wr,nr,fresh.value,?_,?_,?_,?_,?_⟩
  · rintro b _ writes ⟨l,atB,atZ⟩
    by_cases ini : H.X.IsInit b
    · exact .inl ⟨ini,ni⟩
    rw [In,fresh.fp] at atZ
    rcases touch emb hp atZ ini atB with other|⟨t,j,r⟩
    · exact .inr (.inl (other.eq fresh))
    exact .inr (.inr (r.update writes))
  · exact fun _ _ rd _ same ni => .inr (reader rd same ni).2
  · rintro a ⟨i,k,ha⟩
    exact aligned (arr_bytes ha) fresh.fp
  · rintro q ⟨i,hq⟩
    exact aligned (wait_bytes hq) fresh.fp
  rintro a ⟨i,k,ha⟩ b _ rd _ hf nb
  have ha' := (update ha).modifies (Ring.Mode.upd_obj ..)
  exact .inr ⟨ha'.obj,(reader rd hf nb).1,fun l =>
    (aligned (arr_bytes ha) fresh.fp l).trans (hf l).symm⟩

theorem from_event
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hp : p ∈ Init.offsets) (ni : ¬H.X.IsInit e) (rd : H.X.Reads e)
    (fp : H.X.fp e = sharedBytes c p 8) :
    ∃ z, (plan D H pos).Word H.X (.mb c p) z ∧ H.X.SameFp e z := by
  have hl := List.mem_of_getElem? (sharedBytes_get (c:=c) (p:=p) (by decide : 0 < 8))
  rcases touch emb hp hl ni (by rw [In,fp]; exact hl) with init|⟨t,j,r⟩
  · exact ((initial_facts init).2.2.1 rd).elim
  obtain ⟨z,fresh,_⟩ := visible emb rounds hp r
  exact ⟨z,seeded emb rounds hp fresh,aligned fp fresh.fp⟩

private theorem installed (h : (plan D H pos).Active (.mb c p)) : p ∈ Init.offsets := by
  suffices p ∈ Load.offsets ∨ p ∈ Pulse.offsets by
    simp [Init.offsets,Load.offsets,Pulse.offsets] at this ⊢
    omega
  rcases h with ⟨_,⟨_,_,a|a|a⟩|⟨_,a|a|a⟩⟩
  all_goals
    first
    | obtain ⟨_,_,eq,hp⟩ := a.words
      obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
      first | exact .inl hp | exact .inr hp
    | obtain ⟨_,_,eq⟩ := a.words; cases eq

theorem word
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (w : Word) (hit : (plan D H pos).Active w) :
    ∃ z, (plan D H pos).Word H.X w z := by
  cases w with
  | bar c b => exact Named.word (fun ⦃t⦄ h => emb t h) rfl named_arr named_wait hit
  | mb c p =>
    have hp := installed hit
    rcases hit with ⟨a,⟨i,k,ha⟩|⟨j,hq⟩⟩
    · have facts := (update ha).modifies (Ring.Mode.upd_obj ..)
      obtain ⟨z,word,_⟩ := from_event emb rounds hp facts.ni facts.reads (arr_bytes ha)
      exact ⟨z,word⟩
    rcases test hq with ⟨_,acq⟩|⟨yes,_⟩
    · have facts := acq.facts H.ok
      obtain ⟨z,word,_⟩ := from_event emb rounds hp facts.ni facts.reads (wait_bytes hq)
      exact ⟨z,word⟩
    rw [unnamed] at yes
    contradiction

end Lachesis.Backward.Main.plan
#print axioms Lachesis.Backward.Main.plan.word
