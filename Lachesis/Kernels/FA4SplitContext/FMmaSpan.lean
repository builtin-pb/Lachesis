import Kernels.FA4SplitContext.FWindow
import Kernels.FA4SplitContext.W15Setup

/-! # A shared f16 matrix operand cannot sample an eight-byte word

The first and ninth bytes in the contiguous direction are on opposite
sides of bit three. A descriptor's swizzle only changes bits four and up.
The argument is independent of the input data and the contents of the
descriptor registers.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def CoversWord (fp : List Location) := ∃ x empty, ∀ l,
  l ∈ fp ↔ l ∈ shared x (W15.offset empty) 8

private theorem mod_xor (a b : Nat) : (a ^^^ (16*b)) % 16 = a % 16 := by
  change (a ^^^ (16*b)) % 2^4 = _
  rw [Nat.xor_mod_two_pow, show 16*b % 2^4 = 0 by omega, Nat.xor_zero]

private theorem low {v : Nat} {d : Desc} (hd : Desc.of v = some d)
    (tr : Bool) (i : Nat) (hi : i < 8) :
    d.address tr 2 (if tr then i else 0) (if tr then 0 else i) % 16 =
      (d.start + 2*i) % 16 := by
  have span : d.swizzle = 0 ∨ 32 ≤ d.swizzle := by
    simp only [Desc.of,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨_,_,h⟩ := hd
    split at h <;> cases h <;> simp
  cases tr <;> simp only [Desc.address,Bool.false_eq_true,↓reduceIte]
  all_goals
    by_cases sw : d.swizzle = 0
    · simp [sw, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi,
        Nat.div_eq_of_lt (show 2*i < 16 by omega)]
    · have lt : i < d.swizzle / 2 := by omega
      simp [sw,mod_xor,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem mapM_at {α β : Type} {as : List α} {bs : List β} {f : α → Option β}
    (h : as.mapM f = some bs) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, f a = some b := by
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨le,idx⟩ := mapM_getElem? h
  have lt : n < bs.length := le.symm ▸ (List.getElem?_eq_some_iff.mp hn).choose
  refine ⟨_,List.getElem_mem lt,?_⟩
  simpa only [hn,Option.bind_some,List.getElem?_eq_getElem lt] using idx n

private theorem width (code : Nat) : MmaKind.f16.width code = 16 := by
  cases code with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem mmaWide (H : History c S p f a) (ht : t.1.val = 1)
    {d m code : Nat} {tr : Bool} {fp : List Location} (large : 4 < m)
    (h : ((Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
      ((List.range 16).filter fun k => k*2 % 16 * 16 < 16 * MmaKind.f16.width code).flatMap fun k =>
      (List.range 2).map fun j => (S.prog.env t).window + dc.address tr 2 r k + j).mapM
        fun n => (S.prog.env t).locate (.sp .shared) 1 n) = some fp) :
    ¬CoversWord fp := by
  rintro ⟨x,empty,he⟩
  obtain ⟨dc,hc,read⟩ := Option.bind_eq_some_iff.mp h
  have point (i : Nat) (hi : i ≤ 4) :
      ∃ j < 8, ((S.prog.env t).window + dc.start + 2*i) % 16 = (1024 + W15.offset empty + j) % 16 := by
    let r := if tr then i else 0
    let k := if tr then 0 else i
    have hr : r < m := by unfold r; split <;> omega
    have hk : k < 16 := by unfold k; split <;> omega
    have yes : decide (k*2 % 16 * 16 < 16 * MmaKind.f16.width code) = true :=
      decide_eq_true (by rw [width]; omega)
    obtain ⟨l,hl,loc⟩ := mapM_at read (List.mem_flatMap.mpr
      ⟨r,List.mem_range.mpr hr,List.mem_flatMap.mpr
        ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,yes⟩,List.mem_map.mpr ⟨0,by decide,rfl⟩⟩⟩)
    obtain ⟨o,eq,rfl⟩ := window H ht (.inl rfl) loc
    obtain ⟨j,hj,hit⟩ := List.mem_map.mp ((he _).mp hl)
    have same : W15.offset empty + j = o := by simp at hit; exact hit.2
    have e : dc.address tr 2 r k % 16 = (dc.start + 2*i) % 16 := low hc tr i (by omega)
    exact ⟨j,List.mem_range.mp hj,by omega⟩
  obtain ⟨i,hi,h1⟩ := point 0 (by decide)
  obtain ⟨j,hj,h2⟩ := point 4 (by decide)
  omega

end Lachesis.FA4SplitContext.Tile
