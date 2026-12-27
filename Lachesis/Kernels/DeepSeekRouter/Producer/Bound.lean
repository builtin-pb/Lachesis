import Kernels.DeepSeekRouter.Producer.Selection

/-! # Bounds at the store of one expert

A private store follows both waits of its corresponding reduction pair.
All lanes' low and high offers in this pair therefore matter. Nothing
about any later meeting, nor the response of any memory read, enters
the bound. -/

namespace Lachesis.Router.Producer.Key

variable {q : Fin 32} {xs : List Nat} {pad : Nat} {r : Offers × Offers}

/-- A group lane keeps a single key or its reset key, even across
an arbitrary sequence of replies. -/
theorem group_head (s : Nat) (hs : 8 ≤ q.val → s = 4286578688) (rs : List (Offers × Offers)) :
    let tag := AluOp.apply (.xor 32) [q.val,65535]
    Group q ((rs.foldl (fun ks r => shift (winner r) (reset tag) ks)
      [pack (score s) tag]).headD 0) := by
  intro tag
  have init := Group.pack (q:=q) hs
  suffices ∀ z, Group q z →
      Group q ((rs.foldl (fun ks r => shift (winner r) (reset tag) ks) [z]).headD 0)
      from this _ init
  induction rs with
  | nil => exact fun _ h => h
  | cons r rs ih =>
    intro z hz
    rw [List.foldl_cons,shift_one]
    exact ih _ ((Group.reset q).selp hz)

/-- An expert queue with a bounded ID in every slot, including reset.
Its scores can be any bit patterns. -/
structure Bounded (xs : List Nat) : Prop where
  live : xs ≠ []
  all : ∀ k ∈ xs, Good 287 k

theorem Bounded.head (h : Bounded xs) : Good 287 (xs.headD 0) := by
  apply h.all
  cases xs with
  | nil => exact (h.live rfl).elim
  | cons => exact List.mem_cons_self

theorem Bounded.step (h : Bounded xs) (hp : Good 287 pad) (m : Nat) :
    Bounded (shift m pad xs) := by
  unfold shift
  split
  · exact h
  refine ⟨by simp, fun k hk => ?_⟩
  rcases List.mem_append.mp hk with e|e
  · exact h.all _ (List.mem_of_mem_tail e)
  · rwa [List.mem_singleton.mp e]

theorem Bounded.after (h : Bounded xs) (hp : Good 287 pad) (rs : List (Offers × Offers)) :
    Good 287 ((rs.foldl (fun ks r => shift (winner r) pad ks) xs).headD 0) := by
  induction rs generalizing xs with
  | nil => exact h.head
  | cons r rs ih => exact ih (h.step hp _)

theorem Bounded.sort {a b c d : Nat}
    (ha : Good 287 a) (hb : Good 287 b) (hc : Good 287 c) (hd : Good 287 d) :
    Bounded (order4 a b c d) := by
  refine ⟨by simp [order4], fun k hk => ?_⟩
  have hh := (order4_spec ha.1 hb.1 hc.1 hd.1).1 _ |>.mp hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl <;> assumption

theorem group_id_le (h : ∀ q, ∃ k, Group q k ∧ Offered r.1 r.2 q k) :
    index (winner r) ≤ 8 := by
  obtain ⟨lo,hi⟩ := group_range h
  rw [index_winner,not_index hi]; omega

theorem stored_id_lt (h : ∀ q, ∃ k, Good 287 k ∧ Offered r.1 r.2 q k) :
    index (winner r) < 288 := by
  obtain ⟨lo,hi⟩ := expert_range h
  rw [index_winner,not_index hi]; omega

end Lachesis.Router.Producer.Key
