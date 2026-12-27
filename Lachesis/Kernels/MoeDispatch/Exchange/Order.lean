import Kernels.MoeDispatch.Exchange.Source
import Kernels.MoeDispatch.Launch.Order

/-! # What a later exchange on a rank needs from all earlier ones

Dispatch always precedes combine by an ordinary start. From combine to
the next dispatch the call boundary supplies that same ordering.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {i j s r : Nat}

theorem earlier {k l : Nat} (hr : r < 8) (lt : i < j)
    (x : k = grid i r) (y : l = grid j r) :
    k < l ∧ k%8 = l%8 ∧ (k/48 < l/48 ∨ k/8%6 ≤ 2 ∧ l/8%6 ≠ 1) := by
  unfold grid launch at x y
  have round (n : Nat) : n/8/6 = n/48 := Nat.div_div_eq_div_mul n 8 6
  have := round k
  have := round l
  have parts : k/48 = i/2 ∧ l/48 = j/2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with ip|ip <;> rcases Nat.mod_two_eq_zero_or_one j with jp|jp <;> omega

namespace Flags
variable (F : Flags H) {a b : H.E}

theorem prior {t : S.Thread} (hs : s < 8) (hr : r < 8) (lt : i < j)
    (ht : t.1.val = grid j r) (hb : H.X.thOf b = some t) : ∃ e, F.poll i s r e := by
  have bound := H.contract.bound t.1
  refine F.finished ?_ hs hr ?_
  · unfold grid launch at ht
    omega
  intro u hu
  obtain ⟨le,rank,prev⟩ := earlier hr lt hu ht
  exact H.stream_exit hb le rank prev

theorem seen (hr : r < 8) (ha : F.poll i s r a) (hb : F.poll j s r b) (lt : i < j) :
    H.X.ProxyPreserved a b := by
  obtain ⟨t,_,_,_,ht,x⟩ := F.polls ha
  obtain ⟨u,_,_,_,hu,y⟩ := F.polls hb
  obtain ⟨le,rank,prev⟩ := earlier hr lt ht hu
  exact H.stream_proxy (u := t) (t := u) (by simp [thOf,x]) (by simp [thOf,y]) le rank prev
    (by simp [Plain,tcgen05,issueOf,y]) (by simp [proxy,y])

theorem passed (hr : r < 8) (ha : F.poll i s r a) (hb : F.sent j r s b) (lt : i < j) :
    H.X.Before a b := by
  obtain ⟨t,_,_,_,ht,x⟩ := F.polls ha
  obtain ⟨u,_,_,hu,y⟩ := F.posts hb
  obtain ⟨le,rank,prev⟩ := earlier hr lt ht hu
  exact H.stream_before (u := t) (t := u) (by simp [thOf,x]) (by simp [thOf,y]) le rank prev
    (.inl (F.post hb).1)

theorem co (hs : s < 8) (hr : r < 8) (ha : F.sent i s r a) (hb : F.sent j s r b)
    (lt : i < j) (par : i%2 = j%2) : H.X.co a b := by
  obtain ⟨t,_,_,ht,x⟩ := F.posts ha
  obtain ⟨u,_,_,hu,y⟩ := F.posts hb
  obtain ⟨le,rank,prev⟩ := earlier hs lt ht hu
  refine H.ok.co_of_cause (F.post ha).1 (F.post hb).1 ?_ ?_ ?_
  · refine ⟨byte r (offset C.capacity j s),?_⟩
    rw [In,In,F.post_fp hr ha,F.post_fp hr hb,same par]
    exact ⟨AllReduce.globalBytes.mem.mpr ⟨0,by decide,rfl⟩,
      AllReduce.globalBytes.mem.mpr ⟨0,by decide,rfl⟩⟩
  · rintro rfl
    have : t = u := by
      have eq : H.X.thOf a = some t := by simp [thOf,x]
      simpa [thOf,y] using eq.symm
    subst t
    exact (lt_irrefl _) le
  · exact H.stream_cause (u := t) (t := u) (by simp [thOf,x]) (by simp [thOf,y]) le rank prev
      (by simp [Plain,tcgen05,issueOf,y]) (by simp [proxy,y])

end Flags
end Lachesis.Dispatch.Exchange
