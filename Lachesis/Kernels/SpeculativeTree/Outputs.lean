import Kernels.SpeculativeTree.StoreSeen

/-! # The stores in both directions, with the caller's byte mapping -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk CoarseStage
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E} {a : Tensor} {i j v : Nat}

theorem Stored.writes (st : H.Stored e t j a i v)
    (hi : i < (calls (t.1.val/3)).length a) :
    Writes H.X (calls (t.1.val/3)) (t.1.val/3)
      ⟨t.1.val%3,t.2.1.val,t.2.2.val,a,i,v⟩ e := by
  refine ⟨st.writer,⟨_,_,_,_,st⟩,?_,t,st.thread,?_,rfl,rfl,?_⟩
  · unfold Stored at st; simp [wv,acc?,st]
  · exact (Nat.div_add_mod _ 3).symm
  · exact H.array_fp (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi) st

variable (H)
include H in
theorem final_lane {s b : Nat} (hs : s < n) (hb : b < (calls s).size) :
    ∃ t : S.Thread, t.1.val = 3*s+2 ∧ t.2.1.val = b ∧ t.2.2.val = 0 := by
  let κ : Fin S.launches.length := ⟨3*s+2,by rw [H.stream.1]; omega⟩
  have g : κ.val%3 = 2 := by dsimp [κ]; omega
  have hb' : b < S.launches[κ].ℓ.nctas := by
    change _ < PTX.vol _
    rw [(H.final_shape g).1,show κ.val/3 = s by dsimp [κ]; omega]
    simpa [PTX.vol] using hb
  have hu : 0 < S.launches[κ].ℓ.nthreads := by
    change _ < PTX.vol _
    rw [(H.final_shape g).2.1]
    decide
  exact ⟨⟨κ,⟨_,hb'⟩,⟨_,hu⟩⟩,rfl,rfl,rfl⟩

set_option maxHeartbeats 550000 in
theorem outputs (ready : H.Ready) (P : Fine.Plans H) (ok : P.Aligned)
    (exit : S.prog.Complete H.runs → ∀ t, ∃ q k e, H.X.ev e = .own t q k .exit) :
    Outputs H.X n calls (S.prog.Complete H.runs) := by
  constructor
  · intro e hw ni hg
    obtain ⟨t,_,_,_,_,he,w⟩ := H.noninit_write hw ni
    obtain ⟨j,a,i,v,st,hi,_,_,b,hb,mem⟩ := H.store_seen ready P ok he w hg
    exact ⟨_,H.stream.index t.1.isLt,b,hb,_,mem,st.writes hi⟩
  intro done s hs b hb w mem
  obtain ⟨t,g,cta,lead⟩ := H.final_lane hs hb
  have ht : t.1.val%3 = 2 := by omega
  have eq : t.1.val/3 = s := by omega
  have hx := H.inputs t.1
  rw [eq] at hx
  rcases (mem_stores hx.chunks.2.2.2).mp mem with ⟨a,i,v,h,rfl⟩|⟨c,hc,d,hd,rfl⟩|rfl
  · obtain ⟨u,g,req⟩ := H.walk_lane hs hb
    have hu : u.1.val%3 = 0 := by omega
    have same : u.1.val/3 = s := by omega
    obtain ⟨_,_,_,he⟩ := exit done u
    obtain ⟨e,j,st⟩ := H.walk_issued hu he (by rwa [req,same]) (a:=a) (i:=i) (v:=v)
      (by rwa [req,same])
    have out := st.writes (by rw [same]; exact (walk_word hx hb h).1)
    have bound := ((H.thread_lt u).1 hu).2
    unfold request at req
    rw [same,hu,show u.2.1.val = b/32 by omega,show u.2.2.val = b%32 by omega] at out
    exact ⟨_,out⟩
  · obtain ⟨u,g,cta,lead⟩ := H.chunk_lane hs hb hc
    have hu : u.1.val%3 = 1 := by omega
    have same : u.1.val/3 = s := by omega
    obtain ⟨_,_,_,he⟩ := exit done u
    obtain ⟨e,st⟩ := Chunk.issued_global (Chunk.ready H.transfers ready _) hu lead he d hd
    have out := st.writes (H.chunk_bound hu hd).2
    obtain ⟨oi,ov⟩ := plane_value cta hc d
    rw [same,hu,oi,ov,cta,lead] at out
    exact ⟨_,out⟩
  · obtain ⟨_,_,_,he⟩ := exit done t
    obtain ⟨e,st⟩ := Fine.issued_global P ok ht lead he
    have out := st.writes (by rw [eq,cta]; exact Batch.row_lt hb (Batch.pathFacts hx hb).stop)
    rw [eq,ht,cta,lead] at out
    exact ⟨_,out⟩

end Lachesis.SpeculativeTree.History
