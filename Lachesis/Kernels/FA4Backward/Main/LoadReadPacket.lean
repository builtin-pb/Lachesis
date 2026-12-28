import Kernels.FA4Backward.Main.LoadReadFeed

/-! # The 256-bit suboperand of a BF16 multiplication

The two bytes of one datum may have different positions inside
a 16 KiB write, inside two separate writes, or inside a zero fill.
The model checks object state at the granularity of the whole
operand, so every raw byte must have a numeric source. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {r q : H.E} {fp : List Place} {v : Val}
    {rows i : Nat} {f : Nat → Nat → Nat}

private theorem bf16_bits {x k w : Nat} (fit : w < 2^16)
    (parts : ∀ y < 2, (Val.num x).part 8 (2*k+y) = some (w.field y 1)) :
    bits x (16*k) 16 = w := by
  have same := mod_of_bytes (x / 256^(2*k)) w 2 fun y hy => by
    have h := parts _ hy
    rw [part_eight] at h
    rw [Nat.div_div_eq_div_mul,← pow_add]
    exact Option.some.inj h
  rw [Nat.mod_eq_of_lt (show w < 256^2 from fit)] at same
  rw [bits,show (2:Nat)^(16*k) = 256^(2*k) by rw [pow_mul,pow_mul]; rfl]
  exact same

theorem packet
    (read : H.X.ev r = .unit q ⟨fp,.read .weak (.feed .src) v⟩)
    (len : fp.length = 32*rows)
    (supplied : ∀ i < rows, ∀ z < 16, ∀ y < 2,
      Supplied H r (2*(16*i+z)+y) ((f i z).field y 1))
    (fit : ∀ i < rows, ∀ z < 16, f i z < 2^16) (hr : i < rows) :
    ∃ a, v.part 256 i = some a ∧ ∀ z < 16, bits a (16*z) 16 = f i z := by
  have rd : H.X.Reads r := by rw [Reads,acc?,read]; rfl
  have rv : H.X.rv r = v := by rw [Exec.rv,acc?,read]; rfl
  have ret := H.ok.wf.rv_wf _ rd
  rw [rv] at ret
  rcases ret with ⟨obj,s,g,src,eq⟩ | ⟨⟨x,rfl,_⟩,agree⟩
  · obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp (H.ok.wf.rf_wf _ _ _ src).2.2.2
    have bound := (List.getElem?_eq_some_iff.mp hd).1
    rw [fp_unit read,List.length_map,len] at bound
    obtain ⟨w,l,p,rf,here,_,_,val⟩ :=
      supplied (d/32) (by omega) (d%32/2) (by omega) (d%2) (by omega)
    rw [show 2*(16*(d/32)+d%32/2)+d%2 = d by omega,hd] at here
    obtain rfl := Option.some.inj here
    rw [eq,H.ok.wf.rf_unique _ _ _ _ src rf] at obj
    cases hw : H.X.wv w <;> simp [hw,Val.obj,Val.part] at obj val
  refine ⟨_,rfl,?_⟩
  intro z hz
  change bits (bits x (256*i) 256) (16*z) 16 = _
  rw [bits,bits,bits_mod _ 256 (16*z) 16 (by omega),Nat.div_div_eq_div_mul,
    ← pow_add,show 256*i + 16*z = 16*(16*i+z) by omega]
  apply bf16_bits (k:=16*i+z) (x:=x) (fit i hr z hz)
  intro y hy
  obtain ⟨w,l,p,rf,here,off,width,val⟩ := supplied i hr z hz y hy
  have got := (agree w l rf).2 _ _ ((f i z).field y 1) here off (by rw [width]; exact val)
  rw [width] at got
  exact got

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.packet
