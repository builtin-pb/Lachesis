import Kernels.FA4Backward.GlobalInit
import Kernels.FA4Backward.Main.Delivered
import Kernels.FA4Backward.Main.ComputeValueTable

/-! # Assemble the numerical proof from local observations

Choose one pair of P and dS factors for each compute position.
The spills must use exactly those factors, even if the device has
more than one allowed answer for a transcendental instruction. -/

namespace Lachesis.Backward
open Front Main Main.Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {S : Launches} {H : History S} {D : Setup S}

def Main.Computation (D : Setup S) (H : History S) : Prop :=
  ∃ R : Producer D → Transfer, (∀ p : Producer D, p.Sources H (R p)) ∧
    ∀ T : Table, (∀ p : Producer D,
      let b := Load.batch D p.t
      let e := element D p.t p.i p.g p.j
      p.products (R p) = (T.prob b e.h e.i e.j,T.ds b e.h e.i e.j)) →
      Reduction.Delivered D H T

theorem Main.Computation.gradients (factors : Main.Computation D H)
    (ex : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) :
    ∃ T, Statistics D.c D.A.ℓ H.X T ∧
      ∀ y : Cell, y.Valid D.c → GradientWord D.c D.A.ℓ H.X T y := by
  obtain ⟨R,src,delivery⟩ := factors
  obtain ⟨T,stat,eq⟩ := assemble D ex hc cf (Written.stats D (.inl ex)) R src
  exact ⟨T,stat,Post.gradients ex hc stat ((delivery T eq).partials ex hc)
    (Written.result D (.inl ex))⟩

theorem Accounted.of_main
    (localReads : ∀ {S : Launches} (_ : Setup S) (H : History S),
      S.prog.Executes H.runs H.X → ∀ w l e, H.X.rf w l e → H.X.obj e = false →
        (H.X.ctaOf e).1 = 1 → H.X.space l ≠ .global → H.X.wv w ≠ .leftover)
    (compute : ∀ {S : Launches} (D : Setup S) (H : History S),
      S.prog.Executes H.runs H.X → S.prog.Complete H.runs →
      Confined D.c D.A.ℓ H.X → Main.Computation D H) : Accounted texts := by
  intro ds dec S contract adm runs issued E X ex hx c a m q k v ls inv
  obtain rfl := Except.ok.inj (decoded.symm.trans dec)
  obtain ⟨_,_,_,_,_,_,ls',codes,last,_⟩ := contract
  simp only [ls,List.cons.injEq,and_true] at ls'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ls'
  let D : Setup S := ⟨c,a,m,q,k,v,ls,codes,last,inv,adm⟩
  let H := History.of issued ex hx
  have cf := History.confined D (H:=H) (.inl ex) (localReads D H ex)
  exact ⟨cf,fun hc => (compute D H ex hc cf).gradients ex hc cf⟩

end Lachesis.Backward
#print axioms Lachesis.Backward.Accounted.of_main
