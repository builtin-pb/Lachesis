import Kernels.DeepSeekRouter.Producer.Ranking

/-!
# Exactly when a padding index can escape

A real group whose score key is at least the key of negative infinity
outranks every padding lane, even after it is reset. Otherwise every
real sum is a negative NaN. Lane eight wins and its reset makes no
change. The four identical padding groups then give lane zero four
copies of the key of expert 256, also unchanged by a reset.
-/

namespace Lachesis.Router.Producer.Key

variable {s t : Nat → Nat} {gs : List Nat} {rs : List (Offers × Offers)}

private theorem lane_index (q : Fin 32) : AluOp.apply (.xor 32) [q.val,65535] = index q.val := by
  rw [xor_index (by omega),index,not_index (by omega)]

/-- A maximum that leaves all queues unchanged wins every round. -/
private theorem Rounds.repeated {pad : Fin 32 → Nat} {xs : Fin 32 → List Nat} {m : Nat}
    (h : Rounds pad xs rs) (fit : ∀ q, (xs q).headD 0 < 2^64)
    (here : ∃ q, (xs q).headD 0 = m) (maximal : ∀ q, (xs q).headD 0 ≤ m)
    (fixed : ∀ q, shift m (pad q) (xs q) = xs q) :
    indices rs = List.replicate rs.length (index m) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨ho,h⟩ := h
    obtain ⟨⟨q,hq⟩,hle⟩ := selected_pack (P := fun q x => x = (xs q).headD 0)
      (fun q _ he => he.symm ▸ fit q) (fun q => ⟨_,rfl,ho q⟩)
    obtain ⟨p,hp⟩ := here
    change winner r = (xs q).headD 0 at hq
    have he : winner r = m := le_antisymm (by rw [hq]; exact maximal q)
      (hp ▸ hle p _ (ho p))
    rw [he,show (fun q => shift m (pad q) (xs q)) = xs from funext fixed] at h
    change index (winner r) :: indices rs = _
    rw [he,ih h,List.length_cons,List.replicate_succ]

private theorem padded (h : GroupRounds t rs) (hw : ∀ g < 8, t g < 2^32)
    (hn : ∀ g < 8, 0xff800000 < t g) : indices rs = List.replicate 4 8 := by
  obtain ⟨hl,h⟩ := h
  let f (q : Fin 32) := if q.val < 8 then t q.val else 0xff800000
  simp only [lane_index] at h
  change Rounds (fun q => reset (index q.val)) (fun q => [encode (f q) q.val]) rs at h
  have bound (q : Fin 32) (hq : q.val < 8) : score (f q) < score 0xff800000 := by
    rw [show f q = t q.val by simp [f,hq], score_eq (hw _ hq),score_neg_inf]
    have := hn q.val hq
    split <;> omega
  suffices indices rs = List.replicate rs.length (index (encode 0xff800000 8)) by
    rwa [hl,index_encode _ (by decide)] at this
  apply h.repeated (m := encode 0xff800000 8) (fun _ => encode_lt _ _) ⟨8,rfl⟩
  · intro q
    change encode (f q) q.val ≤ _
    by_cases hq : q.val < 8
    · exact ((encode_lt_iff (by omega) (by decide)).mpr (.inl (bound q hq))).le
    rw [show f q = 0xff800000 by simp [f,hq]]
    exact le_of_not_gt (by rw [encode_lt_iff (by decide) (by omega)]; omega)
  intro q
  rw [shift_eq (encode_lt _ _) (encode_lt _ _)]
  split
  next he =>
    have hq := encode_inj (by decide) (by omega) he
    rw [reset_index,show f q = 0xff800000 by simp [f,← hq]]
    rfl
  · rfl

private theorem real (h : GroupRounds t rs) (hw : ∀ g < 8, t g < 2^32)
    {j : Nat} (hj : j < 8) (hn : t j ≤ 0xff800000) : ∀ g ∈ indices rs, g < 8 := by
  let p (q : Fin 32) (x : Nat) := Group q x ∧ (q.val = j → 8388607 ≤ x / 2^32)
  have hp (q : Fin 32) : p q (reset (AluOp.apply (.xor 32) [q.val,65535])) := by
    refine ⟨Group.reset q,fun _ => ?_⟩
    rw [reset_eq]; omega
  have hvalid := h.2.preserves hp (by
    intro q
    refine ⟨by simp,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    refine ⟨Group.pack (fun hq => ite_eq_right (Nat.not_lt.mpr hq)),?_⟩
    intro he
    rw [he,ite_eq_left hj,pack_eq]
    have := score_lt (t j)
    have hb := score_eq (hw _ hj)
    split at hb <;> omega)
  intro g hg
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw'
  obtain ⟨⟨q,x,⟨⟨_,hx,hpad⟩,_⟩,hi,lo⟩,le⟩ :=
    selected (P := p) (fun _ _ h => h.1.1) (hvalid r hr)
  obtain ⟨y,⟨⟨_,hy,_⟩,hscore⟩,hy'⟩ := hvalid r hr ⟨j,by omega⟩
  have := le _ _ hy'
  have := hscore rfl
  change y % 2^32 = 65535-j at hy
  rw [index_winner,not_index (by omega)]
  by_contra bad
  have := hpad (by omega)
  omega

private theorem self_order {x : Nat} (hx : x < 2^64) :
    order4 x x x x = [x,x,x,x] := by
  simp only [order4,min_eq hx hx,max_eq hx hx,min_self,max_self]

private theorem all_padding (h : ExpertRounds s (List.replicate 4 8) rs) :
    indices rs = List.replicate 8 256 := by
  obtain ⟨hl,a,b,c,d,he,h⟩ := h
  change [8,8,8,8] = _ at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := by simpa only [List.cons.injEq,and_true] using he
  simp only [self_order (encode_lt _ _),candidate,show ¬ 8 < 8 by decide,↓reduceIte] at h
  suffices indices rs = List.replicate rs.length (index (encode 0xff800000 256)) by
    rwa [hl,index_encode _ (by decide)] at this
  apply h.repeated (m := encode 0xff800000 256) (fun _ => encode_lt _ _) ⟨0,rfl⟩
  · intro q
    change encode 0xff800000 (32*8 + q.val) ≤ _
    exact le_of_not_gt (by rw [encode_lt_iff (by decide) (by omega)]; omega)
  intro q
  rw [reset_index,shift]
  split <;> rfl


/-- For arbitrary score words, either every ID is a routed expert,
or every group sum is a negative NaN and every ID is exactly 256. -/
theorem padding {groups experts : List (Offers × Offers)}
    (hg : GroupRounds t groups) (he : ExpertRounds s (indices groups) experts)
    (hw : ∀ g < 8, t g < 2^32) :
    ((∃ g < 8, t g ≤ 0xff800000) ∧ (∀ i ∈ indices groups, i < 8) ∧
      ∀ i ∈ indices experts, i < 256) ∨
    ((∀ g < 8, 0xff800000 < t g) ∧ indices groups = List.replicate 4 8 ∧
      indices experts = List.replicate 8 256) := by
  by_cases hb : ∀ g < 8, 0xff800000 < t g
  · have h := padded hg hw hb
    rw [h] at he
    exact .inr ⟨hb,h,all_padding he⟩
  push Not at hb
  obtain ⟨g,hg',ht⟩ := hb
  have h := real hg hw hg' ht
  refine .inl ⟨⟨g,hg',ht⟩,h,?_⟩
  intro i hi
  have := h _ (he.mem hg.bound i hi)
  omega

#print axioms padding

end Lachesis.Router.Producer.Key
