import Kernels.DeepSeekRouter.Sync.PublishWords

/-! # Safety and returned values for the two CTA publications -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    (D : Watch H) {l : Location} {c p : Nat}

include D

theorem scan_safe (hl : l ∈ Region.scan.word c p) : ¬H.X.RaceAt l :=
  (D.scan_word c p).safe hl

theorem offsets_safe (hl : l ∈ Region.offsets.word c p) : ¬H.X.RaceAt l :=
  (D.offsets_word c p).safe hl

theorem vector_value {t : S.Thread} {i c w : Nat} {a : H.E} {v : Val} (_ht : t.1.val = 1)
    (ev : H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.scan.word c w,.read .weak .ret v⟩)) :
    ∃ u : S.Thread, ∃ hu : u.1.val = 1, rank u = c ∧ warp u = w ∧ lastLane u ∧
      v = .num ((D.view u hu).s.scanned A.ℓ % 2^32) ∧
      ∃ b, H.X.ev b = .own u (u,totalAt u A.ℓ (D.view u hu).d+7) 0
        (.acc ⟨Region.scan.word (rank u) (warp u),.write .weak ((D.view u hu).s.scanned A.ℓ % 2^32)⟩) := by
  obtain ⟨b,wr,ni,fp,ca⟩ := (D.scan_word c w).source ev
  have hl : Region.scan.byte c (4*w+0) ∈ Region.scan.word c w := Region.mem.mpr ⟨0,by decide,rfl⟩
  obtain ⟨u,hu,eqC,eqW,last,store⟩ := D.total_store hl wr ni (by rwa [In,fp])
  subst c w
  exact ⟨u,hu,rfl,rfl,last,(D.scan_word _ _).value ev store (Nat.mod_lt _ (by decide)) ca,b,store⟩

theorem lookup_value {t : S.Thread} {i c p : Nat} {a : H.E} {v : Val} (_ht : t.1.val = 1)
    (ev : H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.offsets.word c p,.read .weak .ret v⟩)) :
    ∃ u : S.Thread, ∃ hu : u.1.val = 1, rank u = c ∧ tid u = p ∧
      v = .num ((D.view u hu).s.offset u A.ℓ % 2^32) ∧
      ∃ b, H.X.ev b = .own u (u,(D.view u hu).finish.j+8) 0
        (.acc ⟨Region.offsets.word (rank u) (tid u),.write .weak ((D.view u hu).s.offset u A.ℓ % 2^32)⟩) := by
  obtain ⟨b,wr,ni,fp,ca⟩ := (D.offsets_word c p).source ev
  have hl : Region.offsets.byte c (4*p+0) ∈ Region.offsets.word c p := Region.mem.mpr ⟨0,by decide,rfl⟩
  obtain ⟨u,hu,eqC,eqP,store⟩ := D.cursor_store hl wr ni (by rwa [In,fp])
  subst c p
  exact ⟨u,hu,rfl,rfl,(D.offsets_word _ _).value ev store (Nat.mod_lt _ (by decide)) ca,b,store⟩

end Lachesis.Router.Cluster.Watch
#print axioms Lachesis.Router.Cluster.Watch.scan_safe
#print axioms Lachesis.Router.Cluster.Watch.offsets_safe
#print axioms Lachesis.Router.Cluster.Watch.vector_value
#print axioms Lachesis.Router.Cluster.Watch.lookup_value
