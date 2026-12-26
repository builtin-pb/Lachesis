import Kernels.GemmFp4.SumsReads

/-! # The read values and packed write of one matrix instruction -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Cells
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b p : Nat} {p' : Spot}
  {e f g g' x y w : E} {o : Nat} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

include key in
theorem Did.feed_value (d : Did runs t p' m r) (nx : nm x = .unit t m q p)
    {ls : List Loc} {op : AsyncOperand} {v : Val} (hit : (r.unit[q]?).bind (·[p]?) = some (GemmFp4.feed ls op v)) :
    G.rv x = v := by
  obtain ⟨b,g,X,hb,_,ev,_,eq⟩ := d.unit key nx
  obtain rfl := Option.some.inj (hit.symm.trans hb)
  have what := op_read eq
  rw [rv,acc?,ev]
  dsimp only
  rw [what]
  rfl

include h key in
theorem Did.packed {a sa sb : E} {b : Nat → E} {prev : Option E}
    (d : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2)
    (nw : nm w = .unit t m q (first j k + 2)) (na : nm a = .unit t m q 0)
    (nb : ∀ u < 2, nm (b u) = .unit t m q (1+u))
    (ns : nm sa = .unit t m q (first j k)) (nt : nm sb = .unit t m q (first j k + 1))
    (hp : if 4 * k + j = 0 then prev = none else ∃ e, prev = some e ∧ nm e = .unit t m q 3) :
    Packed (G.rv a) (G.rv (b 0)) (G.rv (b 1)) (G.rv sa) (G.rv sb) (Option.map G.rv prev) (G.wv w) := by
  obtain ⟨xa,x₀,x₁,ya,yb,z,ys,U⟩ := d.parts h at_ hq
  have wz : G.wv w = .num z := by
    obtain ⟨b',g,X,hb,_,ev,_,eq⟩ := d.unit key nw
    obtain rfl := Option.some.inj (U.ends.2.2.symm.trans hb)
    rw [wv,acc?,ev]
    dsimp only
    rw [op_write eq]
  rw [wz,d.feed_value key na (by rw [U.row]; rfl),d.feed_value key (nb 0 (by decide)) (by rw [U.row]; rfl),
    d.feed_value key (nb 1 (by decide)) (by rw [U.row]; rfl),d.feed_value key ns U.ends.1,d.feed_value key nt U.ends.2.1]
  have hp' : Option.map G.rv prev = ys.head? := by
    rcases U.adds with ⟨rfl,e⟩|⟨e,y,rfl⟩
    · unfold first at e
      rw [ite_eq_left (by split at e <;> omega)] at hp
      rw [hp]; rfl
    unfold first at e
    rw [ite_eq_right (by split at e <;> omega)] at hp
    obtain ⟨c,rfl,nc⟩ := hp
    rw [Option.map_some,d.feed_value key nc (by rw [U.row]; rfl)]
    rfl
  rw [hp']
  exact U.made

end Lachesis.GemmFp4
