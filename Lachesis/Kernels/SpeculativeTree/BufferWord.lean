import Proofs.Kit.Input

/-! # The host sees the low four bytes of a word -/

namespace Lachesis.SpeculativeTree
open Front

private theorem digits (x n : Nat) :
    ((List.range n).map fun j => x / 256^j % 256 * 256^j).sum = x % 256^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have eq := Nat.mod_add_div (x%(256^n*256)) (256^n)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self] at eq
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      ih,pow_succ,Nat.mul_comm (x / 256^n % 256)]
    exact eq

theorem word_of_holds {k : KLaunch} {d : KDecoded} (ha : k.Admits d)
    {p w : Nat} (h : k.Holds p 4 w) : w % 256^4 = k.word p := by
  obtain ⟨a,ma,lo,hi,read⟩ := h
  obtain ⟨i,mi⟩ := List.mem_iff_getElem?.mp ma
  obtain ⟨b,hb⟩ : ∃ b, k.allocs.find?
      (fun a => decide (a.base ≤ p ∧ p+4 ≤ a.base+a.size)) = some b :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a,ma,decide_eq_true ⟨lo,hi⟩⟩)
  obtain ⟨j,mj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hb)
  obtain rfl : a = b := by
    have ht := List.find?_some hb
    simp only [decide_eq_true_eq] at ht
    by_cases e : i = j
    · subst j; exact Option.some.inj (mi.symm.trans mj)
    · rcases ha.apart _ _ _ _ mi mj e with g|g <;> omega
  rw [KLaunch.word,hb,Option.map_some,Option.getD_some]
  trans ((List.range 4).map fun j => w / 256^j % 256 * 256^j).sum
  · exact (digits w 4).symm
  · refine congrArg List.sum (List.map_congr_left ?_)
    intro j hj
    rw [read _ (List.mem_range.mp hj),Option.getD_some]

theorem written_word {k : KLaunch} {d : KDecoded} (ha : k.Admits d)
    {p n q : Nat} (hw : k.Written p n) (lo : p ≤ q) (hi : q+4 ≤ p+n) :
    k.Holds q 4 (k.word q) ∧ k.word q < 256^4 := by
  obtain ⟨w,h⟩ := KLaunch.Written.holds hw lo hi
  rw [← word_of_holds ha h]
  obtain ⟨A,hA,l,u,read⟩ := h
  refine ⟨⟨A,hA,l,u,fun j hj => ?_⟩,Nat.mod_lt _ (by decide)⟩
  have power : 256^4 = 256^j * 256^(4-j) :=
    (congrArg (fun k => 256^k) (Nat.add_sub_of_le hj.le).symm).trans (pow_add _ _ _)
  rw [read _ hj,power,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

end Lachesis.SpeculativeTree
