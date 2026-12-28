import Kernels.FA4SplitContext.MatrixGroupOrder
import Kernels.FA4SplitContext.SoftOrderContract
import Kernels.FA4SplitContext.CorrProductPlan

/-! # From the two packed matrix operations to the scalar row argument -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

open FA4Causal (Dots)
open FA4Causal.V (halfOf)
open Partial (high column)
variable {s : S.Thread} {g : Groups H} {L : Leader H B t} {m e : Nat}

structure RowInputs (H : History c S p f a) (B : Block c) (i : Nat) (g : Groups H) : Prop where
  query : ∀ j < Soft.size B, ∀ d < 12, ∃ q, H.X.rv (g.qk j d).left=.num q ∧
    ∀ k < 16, Lachesis.bits q (16*(16*(i%128)+k)) 16 = input c f.ℓ .q (c.q B.b+i) B.h (16*d+k)
  key : ∀ j < Soft.size B, ∀ d < 12, ∀ m < 64,
    Partial.start (high c B.b B.s) j + m < c.nk B.b →
    ∃ v, H.X.rv (g.qk j d).right=.num v ∧
    ∀ k < 16, Lachesis.bits v (16*(16*m+k)) 16 =
      input c f.ℓ .k (c.k B.b+(Partial.start (high c B.b B.s) j + m)) B.h (16*d+k)
  value : ∀ j < Soft.size B, ∀ d < 4, ∀ e < 128,
    ∃ v, H.X.rv (g.pv j d).right=.num v ∧
    ∀ k < 16, Lachesis.bits v (16*(16*e+k)) 16 =
      column c f.ℓ B.b B.h e (Partial.start (high c B.b B.s) j + (16*d+k))

private theorem use_dot {a b a' b' : Nat → Nat} {c w : Nat} (h : Dots a b c w)
    (ha : ∀ k<16, a k=a' k) (hb : ∀ k<16, b k=b' k) : Dots a' b' c w := by
  intro v hv
  apply h v
  have ea : (List.range 16).map a=(List.range 16).map a' :=
    List.map_congr_left (fun k mem => ha k (List.mem_range.mp mem))
  have eb : (List.range 16).map b=(List.range 16).map b' :=
    List.map_congr_left (fun k mem => hb k (List.mem_range.mp mem))
  refine Eq.trans ?_ hv
  congr 1 <;> apply Subtype.ext
  · exact ea
  exact eb

variable (M : IssuedGroups L (i/128%2) g)
  (O : Soft.Order.Readback H B t.2.1.val (i/128%2) g) (I : RowInputs H B i g)
  (lane : Soft.Link.Lane t.2.1.val (i/128%2) s) (tid : s.2.2.val=i%256)
include M O I lane tid

theorem IssuedGroups.scores (hj : j<Soft.size B) (hm : m<64)
    (valid : Partial.start (high c B.b B.s) j + m < c.nk B.b) :
    Products 12 (input c f.ℓ .q (c.q B.b+i) B.h)
      (input c f.ℓ .k (c.k B.b+(Partial.start (high c B.b B.s) j + m)) B.h)
      0 ((Soft.actual H s B).raw j m) := by
  have row : s.2.2.val%128=i%128 := by omega
  rw [O.score s lane j hj m hm,row]
  let offset := 32*(64*(i%128)+m)
  refine ⟨fun d => if d=0 then 0 else Lachesis.bits (g.qk j (d-1)).packed offset 32,
    rfl,rfl,?_⟩
  intro d hd
  obtain ⟨q,hq,qry⟩ := I.query j hj d hd
  obtain ⟨v,hv,key⟩ := I.key j hj d hd m hm valid
  cases d with
  | zero =>
    have dot := (M.q j hj 0 hd).dots q v 0 hq hv rfl (i%128) (by omega) m hm
    have zero : Lachesis.bits 0 offset 32=0 := by simp [Lachesis.bits]
    change Dots _ _ (Lachesis.bits 0 offset 32) _ at dot
    rw [zero] at dot
    exact use_dot dot qry key
  | succ d =>
    have dot := (M.q j hj (d+1) hd).dots q v (g.qk j d).packed hq hv
      (by simpa using O.running j hj d (by omega)) (i%128) (by omega) m hm
    exact use_dot dot qry key

omit M O I lane tid in
private theorem half_at {N r k : Nat} (hk : k<16) :
    Lachesis.bits N (16*(16*r+k)) 16 = Lachesis.bits (Lachesis.bits N (32*(8*r+k/2)) 32) (16*(k%2)) 16 := by
  unfold Lachesis.bits
  rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add]
  congr 3
  omega

theorem IssuedGroups.values (he : e<128) : B.DotsAt H s i e g := by
  intro j hj d hd acc read
  obtain ⟨v,hv,val⟩ := I.value j hj d hd e he
  obtain ⟨p',hp,prob⟩ := O.probability j hj d hd
  have dot := (M.v j hj d hd).dots p' v acc hp hv
    (by simp only [decide_eq_true_eq]; split_ifs at read ⊢ <;> first | assumption | omega) (i%128) (by omega) e he
  refine use_dot dot ?_ val
  intro k hk
  have row : s.2.2.val%128=i%128 := by omega
  have eq := prob s lane (k/2) (by omega)
  rw [row] at eq
  rw [half_at hk,eq,halfOf,show (16*d+k)/2=8*d+k/2 by omega,show (16*d+k)%2=k%2 by omega]

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.IssuedGroups.scores
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.IssuedGroups.values
