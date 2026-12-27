import Kernels.MoeDispatch.Contract

/-! # Reading a field of the host parameter

Inserting a field leaves both neighbours intact. For a higher neighbour
we use that the unfilled field was zero, so the addition cannot carry.
This lets us keep the host's order, even for the interleaved tables. -/

namespace Lachesis.Dispatch.Calls
open Front

private theorem higher {a b n x v : Nat} (h : a+n ≤ b)
    (empty : x.field a n = 0) (lt : v < 256^n) :
    (x + v * 256^a) / 256^b = x / 256^b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity)]
  unfold Nat.field at empty
  have eq := Nat.div_add_mod' (x / 256^a) (256^n)
  rw [empty, Nat.add_zero] at eq
  rw [← eq, Nat.add_comm (_ * _) v, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt lt, Nat.zero_add, Nat.mul_div_cancel _ (by positivity)]

private theorem lower {a b n x v : Nat} (h : b+n ≤ a) :
    (x + v * 256^a).field b n = x.field b n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Nat.field
  rw [pow_add, pow_add, Nat.mul_comm (256^b), ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_right_comm _ (256^b), Nat.add_mul_div_right _ _ (by positivity),
    Nat.mul_right_comm v (256^n), Nat.add_mul_mod_self_right]

theorem pack_field {fields : List (Nat × Nat)} {width : Nat → Nat} {o n v : Nat}
    (nd : (fields.map Prod.fst).Nodup) (lim : ∀ p ∈ fields, p.2 < 256 ^ width p.1)
    (sep : ∀ i ∈ fields.map Prod.fst, ∀ j ∈ fields.map Prod.fst, i < j → i + width i ≤ j)
    (hw : width o = n) (hm : (o,v) ∈ fields) : (pack fields).field o n = v := by
  subst n
  have decode (xs : List (Nat × Nat)) (sub : xs ⊆ fields) (no : (xs.map Prod.fst).Nodup)
      (a : Nat) (ha : a ∈ fields.map Prod.fst) :
      (pack xs).field a (width a) = (xs.lookup a).getD 0 := by
    induction xs generalizing a with
    | nil => simp [pack, Nat.field]
    | cons p xs ih =>
      obtain ⟨b,w⟩ := p
      have hb : (b,w) ∈ fields := sub (by simp)
      have bk : b ∈ fields.map Prod.fst := List.mem_map.mpr ⟨_,hb,rfl⟩
      have lw : w < 256 ^ width b := lim _ hb
      obtain ⟨absent,nd⟩ := List.nodup_cons.mp no
      have prev := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) nd
      have zero : (pack xs).field b (width b) = 0 := by
        rw [prev b bk, List.lookup_eq_none_iff.mpr (by
          intro p h; exact bne_iff_ne.mpr fun he => absent (List.mem_map.mpr ⟨_,h,he.symm⟩))]
        rfl
      have insert : pack ((b,w)::xs) = pack xs + w * 256^b := by
        simp only [pack, List.map_cons, List.sum_cons, Nat.shiftLeft_eq, pow_mul,
          show (2:Nat)^8 = 256 by decide, Nat.add_comm]
      rw [insert]
      rcases Nat.lt_trichotomy a b with lt | rfl | gt
      · rw [lower (sep _ ha _ bk lt), prev a ha]
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr lt.ne]
      · unfold Nat.field at *
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, zero, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt lw]
        simp [List.lookup]
      · unfold Nat.field
        rw [higher (sep _ bk _ ha gt) zero lw]
        rw [← Nat.field, prev a ha]
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr gt.ne']
  rw [decode fields (fun _ h => h) nd o (List.mem_map.mpr ⟨_,hm,rfl⟩)]
  have get : fields.lookup o = some v := by
    clear decode sep lim
    induction fields with
    | nil => contradiction
    | cons p xs ih =>
      obtain ⟨b,w⟩ := p
      obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hm with eq | hrest
      · cases eq; simp [List.lookup]
      · have ne : o ≠ b := by
          rintro rfl
          exact absent (List.mem_map.mpr ⟨_,hrest,rfl⟩)
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using ih nd hrest
  rw [get]
  rfl

end Lachesis.Dispatch.Calls
#print axioms Lachesis.Dispatch.Calls.pack_field
