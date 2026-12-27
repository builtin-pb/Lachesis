import Kernels.AllReduce.Meet.Local

/-! # Instructions which can touch the warp, barrier and subtotal words -/

namespace Lachesis.AllReduce.Meet
open Front Lachesis.AllReduce.Norm

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {P : H.Prefix t} {i j r n x u : Nat} {rc : Record}

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem loads {κ v f a b h₀}
    (h : (i,rc) ∈ loadActs (S:=S) κ C j r x u h₀ v f a b) : other rc := by
  simp only [loadActs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> rfl

private theorem rows {κ v f R w h₀ k}
    (h : (i,rc) ∈ rowActs (S:=S) κ C j r x u h₀ v f R ∨
      (i,rc) ∈ outActs (S:=S) κ C j r x u k w R) : other rc := by
  simp only [rowActs,outActs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h|h|h)|(h|h|h|h|h) <;> cases h <;> rfl

private theorem done {κ d s q z v}
    (h : (i,rc) ∈ Norm.tail (S:=S) κ j n x u d s q z v) : other rc := by
  unfold Norm.tail at h
  split at h
  · simp only [List.mem_cons,List.mem_append,collect,write,List.not_mem_nil,or_false] at h
    rcases h with h|((h|h|h|h)|(h|h|h))|h <;> cases h <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h <;> cases h <;> rfl

def Slide (t : S.Thread) (rc : Record) : Prop :=
  ∃ m b x y, 0 < m ∧ m < 12 ∧ m ≠ 6 ∧ rc = exchange (S:=S) t m b x y

private theorem slides {k m a b R v} (hm : m = 1 ∨ m = 7)
    (h : (i,rc) ∈ shuffle (S:=S) t k m a b R v) : Slide (S:=S) t rc := by
  simp only [shuffle,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> cases h <;>
    exact ⟨_,_,_,_,by omega,by omega,by omega,rfl⟩

variable (N : Plan P j r n x u)

inductive Place (N : Plan P j r n x u) (i : Nat) (rc : Record) : Prop where
  | plain (h : other rc)
  | poll (h : (i,rc) ∈ N.tests)
  | count (hi : i = entry t.1.val + 48) (eq : rc = barrier (S:=S) t 0 N.count)
  | store (hi : i = N.saveAt+61+15+5) (hu : t.2.2.val%32 = 0)
      (eq : rc = subtotal (S:=S) t (N.W 294))
  | sync (hi : i = atSync t.2.2.val (N.saveAt+61+15)) (eq : rc = barrier (S:=S) t 6 N.sync)
  | fetch (hi : i = atSync t.2.2.val (N.saveAt+61+15)+8) (hu : t.2.2.val%32 < 28)
      (eq : rc = fetched (S:=S) t N.partials)
  | slide (h : Slide (S:=S) t rc)

private theorem warp_place
    (h : (i,rc) ∈ Norm.warp (S:=S) t (N.saveAt+61) N.W N.sh N.sh' N.sync N.partials) :
    Place N i rc := by
  simp only [Norm.warp,List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · cases List.mem_singleton.mp h
    exact .plain rfl
  · exact .slide (slides (.inl rfl) h)
  · unfold sharing at h
    split at h
    · obtain ⟨hi,eq⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact .store hi (by assumption) eq
    · contradiction
  · obtain ⟨hi,eq⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .sync hi eq
  · unfold reading at h
    split at h
    · obtain ⟨hi,eq⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact .fetch hi (by assumption) eq
    · contradiction
  · exact .slide (slides (.inr rfl) h)

theorem classify (lane : t.2.2.val = u)
    (hi : i < afterGrid (gridAt u N.saveAt) x u) : Place N i (P.recd i) := by
  subst u
  rcases ((N.front.join N.back).path.at_step (Nat.zero_le _) hi).2 with eq|mem
  · rw [eq]; exact .plain rfl
  simp only [List.mem_append] at mem
  rcases mem with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  · exact .plain (entry_other h)
  · exact .plain (loads h)
  · rcases List.mem_append.mp h with b|b
    · obtain ⟨hi,eq⟩ := Prod.mk.inj (List.mem_singleton.mp b)
      exact .count hi eq
    split at b
    · rw [(Prod.mk.inj (List.mem_singleton.mp b)).2]
      exact .plain rfl
    · contradiction
  · exact .poll h
  · simp only [save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h <;> rw [(Prod.mk.inj h).2] <;> exact .plain rfl
  · exact .plain (rows (k:=0) (w:=N.w) (.inl h))
  · exact warp_place _ h
  · exact .plain (rows (h₀:=0) (v:=N.f) (f:=N.g) (.inr h))
  · exact .plain (done h)

end Lachesis.AllReduce.Meet
