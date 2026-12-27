import Kernels.SparseAttention.GuideSteps
import Proofs.Kit.Input

/-! # A four-byte subword of an input load

As in GatedDelta.HostBytes, select the unique host allocation before
interpreting its bytes. A pair of words can be read together. -/

namespace Lachesis.SparseAttention.History
open Front CLC

variable {k : KLaunch} {d : KDecoded} {a w n off v c : Nat}

private theorem join (x b n : Nat) : x % (b*n) = x%b + b*(x/b%n) := by
  have eq := Nat.mod_add_div (x%(b*n)) b
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right b n),Nat.mod_mul_right_div_self] at eq
  exact eq.symm

private theorem digits (x n : Nat) :
    ((List.range n).map fun j => x / 256^j % 256 * 256^j).sum = x % 256^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      ih,pow_succ,join,Nat.mul_comm (x / 256^n % 256)]

theorem subword (s : Setup k d) (h : k.Holds a w v) (fit : off+4 ≤ w) :
    k.word (a+off) = v / 256^off % 256^4 := by
  obtain ⟨A,hA,lo,hi,read⟩ := h
  obtain ⟨i,hi'⟩ := List.mem_iff_getElem?.mp hA
  obtain ⟨B,hB⟩ : ∃ B, k.allocs.find?
      (fun A => decide (A.base ≤ a+off ∧ a+off+4 ≤ A.base+A.size)) = some B :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨A,hA,by simp; omega⟩)
  have hBp := List.find?_some hB
  simp only [decide_eq_true_eq] at hBp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hB)
  obtain rfl : A = B := by
    by_cases e : i = j
    · subst j; exact Option.some.inj (hi'.symm.trans hj)
    · rcases s.admits.apart i j A B hi' hj e with g|g <;> omega
  rw [KLaunch.word,hB,Option.map_some,Option.getD_some,← digits]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  rw [List.mem_range] at hj
  rw [show a+off-A.base+j = a-A.base+(off+j) by omega,
    read _ (by omega),Option.getD_some,Nat.div_div_eq_div_mul,pow_add]

theorem one_word (s : Setup k d) (h : k.Holds a 4 v) :
    v % 256^4 = k.word a := by
  simpa using (subword s h (off := 0) (by decide)).symm

theorem two_words (s : Setup k d) (h : k.Holds a 8 v) :
    v % 256^8 = k.word a + 2^32 * k.word (a+4) := by
  have low : k.word a = v % 256^4 := by simpa using subword s h (off := 0) (by decide)
  rw [low,subword s h (off := 4) (by decide)]
  exact join v (256^4) (256^4)

theorem plain_nc (ls : List (List Loc)) (u : Told) :
    Plain c ⟨[ls.zipIdx.map fun (l,j) => .acc ⟨l,.nc (u.own j)⟩],[]⟩ := by
  refine ⟨?_,?_,?_⟩
  · simp
  · rcases ls with _|⟨l,_|ls⟩ <;> rfl
  · simp [StepOut.fails,List.any_map]

end Lachesis.SparseAttention.History
