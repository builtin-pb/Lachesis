import Proofs.FA4.Invariance.Stores

/-!
# The reciprocal on the correction tape

Read the sum at segment entry and the PV word at the drain load.
Follow the product of that word and the reciprocal of the sum to
the corresponding component of the staging vector.
-/

namespace Lachesis.FA4.Out.Exact.Drain

open Lachesis.Front
open Lachesis.Flow
open Lachesis.Float (f32)
open Lachesis.FA4.Matrix
open Origin (Refines result)
open Normalize

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs} {φ : Nat → List Nat → Nat}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {c : Nat} {b : Block ℓ c}
  {i dst sum e w : Nat} {addr : Src Reg} {inspect : Cut.Inspection} {rows : List Cut.Row}

theorem drain (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (hp : Cut.Page inspect f x rows) (fixed : FixedApprox φ x)
    (hi : i < (runs u).length) (hpos : f.pos u i = b.afterKey (start b.g))
    (hl : d.body[start b.g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (x.st (i+1)).regs dst = some sum) (he : e < 128)
    (hw : AccWord f G b true 7 (u.2.val%128) e w)
    (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum) :
    let r := φ (start b.g+index d b.g) [sum]
    Float.Holds .rcp true [sum] r ∧ ∃ ev z hi lo,
      Staging.Write f G u b.tile b.g (e/8) (e%8/2) ev ∧ G.wv ev = .num z ∧
        (Softmax.single .mul).gives [w,r] (if e%2 = 0 then lo else hi) ∧
        Softmax.convert.gives [hi,lo] z := by
  intro r
  obtain ⟨seg,atPos⟩ := path H ht hz hp hi hpos
  have pc (k) (hk : k < (code d b.g).length) : (x.st (i+k)).pc = start b.g+k := by
    simp only [Normalize.code,List.length_take] at hk
    obtain ⟨h₁,h₂⟩ := atPos k (by omega)
    rw [Softmax.location hp h₁,h₂]
    rfl
  have src : Refines x i (result (code d b.g) 0) {sum} := by
    rw [sum_source hl]
    exact read_sum hs
  have arg : Refines x i (argument (result (code d b.g) 0)) {sum} := by
    simpa only [test hf hu,ite_eq_right (by decide : (1:Nat) ≠ 0)] using argument_refines src
  have check := (stores H.book.input.decode b.hg).1
  simp only [Drain.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at check
  obtain ⟨hr,hholds⟩ := observe fixed seg pc check.1 arg
  obtain ⟨ev,z,hwrite,hev,_,norm⟩ :=
    Normalize.staged H ht hz seg atPos he (check.2 (e/2) (by omega))
  obtain ⟨r',high,low,hr',hm,hc⟩ := norm w hw
  have hr₀ : r' = r := hr hr'
  rw [hr₀,Nat.mod_eq_of_lt hholds.1] at hm
  exact ⟨hholds,ev,z,high,low,hwrite,hev,hm,hc⟩

#print axioms drain

end Lachesis.FA4.Out.Exact.Drain
