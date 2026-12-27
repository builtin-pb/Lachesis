import Kernels.GatedDelta.InverseCheck.Apart0
import Kernels.GatedDelta.InverseCheck.Apart1
import Kernels.GatedDelta.InverseCheck.Apart2
import Kernels.GatedDelta.InverseCheck.Apart3

namespace Lachesis.GatedDelta
open Front Flow
namespace Inverse

theorem laid {p n : Nat} (hp : p < 128) (even : n%2 = 0) : ∀ c ∈ block (p/64), ∀ u ∈ c.uses, u.part = .own c.pos → layout.At p n c.pos u := fun c hc u hu own =>
  layout.at_ p c.pos (ok := fun x : Nat => x/32 = p/32 ∧ x < 128) ⟨rfl,hp⟩ (fun q hq => by omega)
    (fun x hx => addrs hx.2 even c (by rwa [show x/64 = p/64 by omega]) u hu own) (shapes hp c hc u hu own)

theorem checked {p : Nat} (hp : p < 128) : checks p = true := by
  have get {a : Nat} (h : ((List.range' a 32).all checks) = true) (h1 : a ≤ p) (h2 : p < a+32) : checks p = true :=
    List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨h1,h2⟩)
  rcases Nat.lt_or_ge p 32 with h | h
  · exact get apart0 (Nat.zero_le _) h
  rcases Nat.lt_or_ge p 64 with h' | h'
  · exact get apart1 h h'
  rcases Nat.lt_or_ge p 96 with h | h
  · exact get apart2 h' h
  · exact get apart3 h hp

end Inverse
end Lachesis.GatedDelta
