import Kernels.SparseAttention.OutputSent

/-! # The normalized word, jointly for the host buffer and Finish -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  {vs : Nat → Nat → Nat → Nat → Nat} {s c r b h : Nat}

/-- The vectors are indexed by sender warp, batch, physical head and
vector within the batch. Each occupies 16 contiguous bytes. -/
def result (vs : Nat → Nat → Nat → Nat → Nat) (h e : Nat) :=
  bits (vs (e/128%2) (2*(e/256)+e/64%2) h (e%64/8)) (16*(e%8)) 16

theorem normalize {acc : Nat → Nat} {live : Bool} {a : Nat}
    (vectors : ∀ j < 4, ∀ v < 8,
      Words (fun z => if live then acc (64*strip b j + (8*v+z)) else 0) a (vs b j h v)) :
    ∀ e < 512, e/128%2 = b →
      ∃ y, G .mul [if live then acc e else 0,a] y ∧ Half y (result vs h e) := by
  intro e he hb
  obtain ⟨hj,index⟩ := owner he
  subst b
  have hword := (vectors _ hj (e%64/8) (by omega)).2 (e%8) (by omega)
  dsimp only at hword
  rw [show 8*(e%64/8)+e%8 = e%64 by omega,index] at hword
  exact hword

theorem results (H : Setup k d) (t : Thread k) (wf : X.WF) (space : X.space = d.V.spaceOf)
    (hr : r < rows k)
    (stores : ∀ w < 2, ∀ j < 4, ∃ u rd cp val,
      X.ev rd = .unit u ⟨Head.out.bank c s (strip w j),.read .weak (.feed .src) val⟩ ∧
      X.ev cp = .unit u ⟨Head.out.host k r (strip w j),.copy rd⟩ ∧
      Observed X rd c s w j (vs w j) ∧
      ∀ l ∈ Head.out.host k r (strip w j), ∀ x,
        X.Writes x → ¬X.IsInit x → X.In x l → x = cp) :
    ∀ h < 64, ∀ e < 512,
      Final k X (Arr.out.addr k + 2*(512*(64*r+h)+e)) 2 (result vs h e) := by
  intro h hh e he
  obtain ⟨hj,_⟩ := owner he
  have hw : e/128%2 < 2 := by omega
  obtain ⟨_,_,_,_,read,copy,obs,only⟩ := stores _ hw _ hj
  exact obs.final H t wf space hr hw hj read copy only hh he ((strip_eq hw).mpr ⟨rfl,rfl⟩)

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.results
